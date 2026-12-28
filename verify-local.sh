#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B -m unittest discover -s scripts -p 'test_*.py'
python3 -B scripts/audit_lean.py
lake build
lake env lean formalization/AuditFoundations.lean > "$tmp/foundations.txt"
diff -u formalization/audits/foundations.txt "$tmp/foundations.txt"
python3 certificates/verify.py

"""Write lean4/axiom_report.txt from AlephIR `export-ir-v2` records.

python3 write_axiom_report.py ir.jsonl lean4_dir
"""

import sys

import find_duplicate_declarations as exported


def main(ir_path, lean_dir):
    records = exported.load(ir_path)
    lines = []
    for module, name in sorted(exported.authored(records, lean_dir)):
        census = records[(module, name)]["axiom_census"]
        axioms = census.get("transitive_axioms", census.get("axioms"))
        if axioms is None:
            raise SystemExit(f"no transitive axiom census for {name}: {sorted(census)}")
        lines.append(f"{module}\t{name}\t{', '.join(sorted(axioms)) or 'no axioms'}")
    print("\n".join(lines))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])

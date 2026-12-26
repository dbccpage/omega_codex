
import os


def check_file(filepath):
    with open(filepath, 'r', encoding='utf-8') as f:
        content = f.read()

    results = {
        "diagnostic": "Diagnostic probe" in content or "Diagnostic Probe" in content,
        "micro_check": "✓ Check" in content or "Micro-Check" in content,
        "exercises": "## Exercises" in content,
        "alignment_map": "## Alignment map" in content or "## Alignment Map" in content
    }
    return results

def main():
    directory = r"c:\Users\a343o\source\repos\anomalon\anomalon\triangles_distinction_to_everything\lesson_001\en"
    files = sorted([f for f in os.listdir(directory) if f.startswith("001.") and f.endswith(".md")])

    print(f"{'File':<40} | {'Diag':<5} | {'Check':<5} | {'Ex':<5} | {'Map':<5}")
    print("-" * 75)

    issues = []

    for filename in files:
        if "master_outline" in filename or "conventions" in filename or "handout" in filename or "social" in filename:
            continue

        filepath = os.path.join(directory, filename)
        res = check_file(filepath)

        # Check if all pass
        all_pass = all(res.values())

        status_line = f"{filename:<40} | {str(res['diagnostic']):<5} | {str(res['micro_check']):<5} | {str(res['exercises']):<5} | {str(res['alignment_map']):<5}"
        print(status_line)

        if not all_pass:
            issues.append(filename)

    print("\nSummary:")
    if issues:
        print(f"Found {len(issues)} files with missing v4 components:")
        for i in issues:
            print(f"- {i}")
    else:
        print("All files appear to have v4 components.")

if __name__ == "__main__":
    main()

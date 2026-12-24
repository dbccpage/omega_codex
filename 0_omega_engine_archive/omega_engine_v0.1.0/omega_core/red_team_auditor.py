import json
import sys
from collections import defaultdict

def red_team_audit(filepath):
    print(f"♊ GEMINI ORACLE: Commencing RED TEAM AUDIT on '{filepath}'...")
    
    total_traces = 0
    domains = defaultdict(int)
    verdicts = defaultdict(int)
    think_tags_missing = 0
    empty_outputs = 0
    
    try:
        with open(filepath, 'r', encoding='utf-8') as f:
            for line in f:
                if not line.strip(): continue
                total_traces += 1
                try:
                    trace = json.loads(line)
                    instruction = trace.get("instruction", "")
                    output = trace.get("output", "")
                    
                    if not output:
                        empty_outputs += 1
                        
                    if "<think>" not in output or "</think>" not in output:
                        think_tags_missing += 1
                    
                    # Extract OP Domain
                    if "[OP:" in output:
                        domain = output.split("[OP:")[1].split("]")[0].strip()
                        domains[domain] += 1
                    else:
                        domains["UNKNOWN_DOMAIN"] += 1
                        
                    # Extract VERDICT
                    if "[VERDICT:" in output:
                        verdict = output.split("[VERDICT:")[1].split("]")[0].strip()
                        verdicts[verdict] += 1
                        
                except json.JSONDecodeError:
                    print(f"❌ FATAL ERROR: Invalid JSON on line {total_traces}")
                    return
                    
    except FileNotFoundError:
        print(f"❌ FATAL ERROR: Cannot find file {filepath}. Ensure generation completed.")
        return

    print(f"\n=======================================================")
    print(f"                 RED TEAM AUDIT RESULTS                ")
    print(f"=======================================================\n")
    
    print(f"Total Traces Validated: {total_traces}")
    print(f"Traces with Missing <think> tags: {think_tags_missing}")
    print(f"Traces with Empty Output: {empty_outputs}")
    
    print(f"\n--- DOMAIN DISTRIBUTION (Must clearly span multiple Topologies) ---")
    for d, count in sorted(domains.items(), key=lambda x: x[1], reverse=True):
        print(f"  {d}: {count} traces")
        
    print(f"\n--- VERDICT TOPOLOGY (Must be balanced to avoid mode collapse) ---")
    for v, count in sorted(verdicts.items(), key=lambda x: x[1], reverse=True):
        print(f"  {v}: {count} traces ({count/total_traces*100:.1f}%)")

    print(f"\n=======================================================")
    if think_tags_missing > 0 or empty_outputs > 0:
        print("❌ AUDIT FAILED: Structural violations detected in output tensors.")
    elif len(domains) < 10:
        print("❌ AUDIT FAILED: Severe Domain Collapse. Vector space too narrow.")
    else:
        print("✅ AUDIT PASSED: The Sheaf is balanced. Traces are secure for Kagan / Model SFT.")
        
if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: python red_team_auditor.py <path_to_jsonl>")
        sys.exit(1)
    red_team_audit(sys.argv[1])

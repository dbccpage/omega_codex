import json
import logging
from pathlib import Path

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")

def extract_slm_data(project_root: Path, output_file: Path):
    """
    Scan for .compost.json trace files and formatting them 
    into a chat-based JSONL dataset suitable for fine-tuning 
    Codegemma or Qwen2.5 (SLMs).
    """
    compost_dir = project_root / "courage" / ".compost"
    promoted_dir = project_root / "courage" / ".intelligence" / ".knowledge" / ".promoted_prompts"
    
    trace_files = list(compost_dir.glob("*.compost.json")) + list(promoted_dir.glob("**/*.compost.json"))
    
    dataset_records = []
    
    for fpath in trace_files:
        try:
            with open(fpath, "r", encoding="utf-8") as f:
                data = json.load(f)
            
            # The structure from _write_compost typically has 'prompt', 'verdict', 'code' or 'monkey_outputs'
            prompt = data.get("prompt")
            verdict = data.get("verdict", {}).get("verdict", "")
            
            # Only use PROMOTED or high quality answers for SLM training
            if verdict != "PROMOTED" and not data.get("is_promoted", False):
                # Optionally, we might take high-quality composts that were structurally perfect but failed elsewhere
                continue

            outputs = data.get("monkey_outputs", [])
            code = data.get("healed_code") or data.get("best_code") or (outputs[0]["snippet"] if outputs else None)
            
            if not prompt or not code:
                continue
                
            # Create a ShareGPT / ChatML conversational pair
            record = {
                "messages": [
                    {"role": "system", "content": "You are BEGEMOT, a mathematical formalization expert for the Omega Engine."},
                    {"role": "user", "content": prompt},
                    {"role": "assistant", "content": code}
                ]
            }
            dataset_records.append(record)
            
        except Exception as e:
            logging.warning(f"Failed to parse {fpath.name}: {e}")
            
    if not dataset_records:
        logging.warning("No PROMOTED candidates found to build the dataset. Try running the batch solver to generate pure traces.")
        return

    # Dump dataset
    with open(output_file, "w", encoding="utf-8") as out_f:
        for r in dataset_records:
            out_f.write(json.dumps(r) + "\n")
            
    logging.info(f"Successfully generated SLM training dataset at {output_file} with {len(dataset_records)} examples!")

if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    out_file = root / "courage" / ".intelligence" / ".knowledge" / "slm_finetune_data.jsonl"
    extract_slm_data(root, out_file)

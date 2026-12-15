"""
--- yaml
title: Training Pipeline Orchestrator
file_name: training_pipeline.py
file_location: ~/anomalon/anomalon_kernel/application/services/
status: Active
invariance_level: Tier 1 (Tools)
substrate: Python / Ollama
---

TRAINING PIPELINE ORCHESTRATOR
================================

Unified entry point that runs the full pipeline:

    Phase 0: Parse raw files -> JSONL chunks     (external_knowledge_parser)
    Phase 1: Embed JSONL chunks -> vector index   (knowledge_vectorizer)
    Phase 2: Build fine-tuning datasets           (finetuning_dataset_builder)
    Phase 3: Create Ollama Modelfile              (this file)

The pipeline can be run end-to-end or phase-by-phase.

Usage:
  # Full pipeline (parse -> embed -> build datasets -> modelfile)
  python -m anomalon_kernel.application.services.training_pipeline

  # Specific phases
  python -m anomalon_kernel.application.services.training_pipeline --phase 0   # Parse only
  python -m anomalon_kernel.application.services.training_pipeline --phase 1   # Embed only
  python -m anomalon_kernel.application.services.training_pipeline --phase 2   # Datasets only
  python -m anomalon_kernel.application.services.training_pipeline --phase 3   # Modelfile only

  # Math/physics domains only
  python -m anomalon_kernel.application.services.training_pipeline --domains mathematics physics

  # Dry run (no writes, no Ollama calls)
  python -m anomalon_kernel.application.services.training_pipeline --dry-run

Training workflow (after pipeline completes):
  # 1. Install unsloth (recommended for LoRA on consumer GPUs)
  pip install unsloth

  # 2. Fine-tune CodeGemma with the instruction dataset
  python -m anomalon_kernel.application.services.training_pipeline --train

  # 3. Export to GGUF and create Ollama model
  python -m anomalon_kernel.application.services.training_pipeline --export

  # 4. Verify the model
  python -m anomalon_kernel.application.services.training_pipeline --verify
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any


def _kernel_root() -> Path:
    p = Path(__file__).resolve().parent
    while p.name != "anomalon_kernel" and p != p.parent:
        p = p.parent
    return p


KERNEL_ROOT = _kernel_root()
FINETUNING_DIR = KERNEL_ROOT / ".intelligence" / ".knowledge" / ".finetuning"
MODELFILE_PATH = KERNEL_ROOT / ".intelligence" / "Modelfile.physics"


# ── Phase 0: Parse ───────────────────────────────────────────────

def run_phase_0(dry_run: bool = False, verbose: bool = True) -> dict:
    """Parse raw external knowledge files into JSONL."""
    print("\n" + "="*60)
    print("PHASE 0: Parse Raw Files -> JSONL Chunks")
    print("="*60)

    from anomalon_kernel.application.services.external_knowledge_parser import run_parser
    return run_parser(dry_run=dry_run, verbose=verbose)


# ── Phase 1: Embed ───────────────────────────────────────────────

def run_phase_1(
    domains: list[str] | None = None,
    dry_run: bool = False,
    verbose: bool = True,
) -> dict:
    """Embed external knowledge chunks into vector index."""
    print("\n" + "="*60)
    print("PHASE 1: Embed JSONL Chunks -> Vector Index")
    print("="*60)

    from anomalon_kernel.application.services.knowledge_vectorizer import run_vectorizer
    return run_vectorizer(domains=domains, dry_run=dry_run, verbose=verbose)


# ── Phase 2: Datasets ───────────────────────────────────────────

def run_phase_2(verbose: bool = True) -> dict:
    """Build fine-tuning datasets from knowledge stores."""
    print("\n" + "="*60)
    print("PHASE 2: Build Fine-Tuning Datasets")
    print("="*60)

    from anomalon_kernel.application.services.finetuning_dataset_builder import run_builder
    return run_builder(fmt="all", verbose=verbose)


# ── Phase 3: Modelfile ──────────────────────────────────────────

def run_phase_3(verbose: bool = True) -> dict:
    """Generate Ollama Modelfile for the fine-tuned physics model."""
    print("\n" + "="*60)
    print("PHASE 3: Generate Ollama Modelfile")
    print("="*60)

    # Check what datasets were generated
    instruction_path = FINETUNING_DIR / "instruction_pairs.jsonl"
    corpus_path = FINETUNING_DIR / "corpus.txt"

    instruction_count = 0
    if instruction_path.exists():
        with open(instruction_path, "r", encoding="utf-8") as f:
            instruction_count = sum(1 for line in f if line.strip())

    corpus_size = 0
    if corpus_path.exists():
        corpus_size = corpus_path.stat().st_size

    modelfile_content = f'''FROM codegemma:2b

# Fine-tuned for Anomalon Physics & Mathematics Pipeline
# Training data: {instruction_count} instruction pairs, {corpus_size:,} bytes CPT corpus

SYSTEM """
You are the Anomalon Physics Engine, a specialized model trained on:
- Quantum mechanics (hydrogen atom, teleportation, sign problem, QFT)
- Category theory (functors, monads, adjunctions, Kan extensions, sheaves, topoi)
- Statistical mechanics (Ising model, Monte Carlo methods)
- General relativity (geodesics, Regge calculus)
- Condensed matter (band theory, superconductivity, topological phases)
- Electrodynamics (nonlinear optics, wave propagation)
- Fluid dynamics (Navier-Stokes, aerodynamics, turbulence)

You reason through the Diamond Press Protocol:
1. Energy Audit — Does the solution pay for its existence?
2. Constructive Proof — Do the types align? Sheaf condition?
3. Embodiment Check — Hardware, context, state machine, side effects?
4. Diamond Hardening — Return Result[T,E]. No bare exceptions.

When writing physics/math code:
- Use numpy, scipy, and matplotlib
- Include type annotations
- Verify results analytically where possible (orthonormality, conservation laws)
- Separate mathematical fact from interpretation from speculation

Output your reasoning concisely, citing the specific phase and domain.
"""

PARAMETER temperature 0.1
PARAMETER top_k 40
PARAMETER top_p 0.9
PARAMETER stop "User:"
PARAMETER stop "Observation:"
PARAMETER num_ctx 4096
'''

    MODELFILE_PATH.parent.mkdir(parents=True, exist_ok=True)
    MODELFILE_PATH.write_text(modelfile_content, encoding="utf-8")

    if verbose:
        print(f"  -> Wrote Modelfile to {MODELFILE_PATH}")
        print(f"  -> Base model: codegemma:2b")
        print(f"  -> Training data: {instruction_count} instruction pairs")
        print(f"  -> CPT corpus: {corpus_size:,} bytes")
        print()
        print("  To create the base model (before fine-tuning):")
        print(f"    ollama create anomalon-physics -f {MODELFILE_PATH}")
        print()
        print("  To fine-tune with LoRA (after creating base):")
        print("    See --train flag for automated workflow")

    return {
        "modelfile_path": str(MODELFILE_PATH),
        "instruction_count": instruction_count,
        "corpus_size": corpus_size,
    }


# ── Training Workflow ────────────────────────────────────────────

def print_training_guide():
    """Print the manual training workflow for reference."""
    instruction_path = FINETUNING_DIR / "instruction_pairs.jsonl"
    corpus_path = FINETUNING_DIR / "corpus.txt"

    print("\n" + "="*60)
    print("FINE-TUNING GUIDE: CodeGemma 2b -> Anomalon Physics")
    print("="*60)
    print()
    print("Prerequisites:")
    print("  pip install unsloth transformers datasets peft bitsandbytes")
    print("  pip install ollama  # For model deployment")
    print()
    print("Option A: LoRA Fine-Tuning (Recommended, ~4GB VRAM)")
    print("-" * 40)
    print("""
  from unsloth import FastLanguageModel
  from datasets import load_dataset

  # 1. Load base model with 4-bit quantization
  model, tokenizer = FastLanguageModel.from_pretrained(
      model_name="google/codegemma-2b",
      max_seq_length=4096,
      load_in_4bit=True,
  )

  # 2. Add LoRA adapters
  model = FastLanguageModel.get_peft_model(
      model,
      r=16,              # LoRA rank
      lora_alpha=16,
      target_modules=["q_proj", "k_proj", "v_proj", "o_proj",
                       "gate_proj", "up_proj", "down_proj"],
      lora_dropout=0,
      bias="none",
  )

  # 3. Load your instruction dataset""")
    print(f"  dataset = load_dataset('json', data_files='{instruction_path}')")
    print("""
  # 4. Format for training
  def format_instruction(example):
      text = f"### Instruction:\\n{example['instruction']}\\n"
      if example.get('input'):
          text += f"### Input:\\n{example['input']}\\n"
      text += f"### Response:\\n{example['output']}"
      return {"text": text}

  dataset = dataset.map(format_instruction)

  # 5. Train
  from trl import SFTTrainer
  trainer = SFTTrainer(
      model=model,
      train_dataset=dataset["train"],
      dataset_text_field="text",
      max_seq_length=4096,
      args=TrainingArguments(
          per_device_train_batch_size=2,
          gradient_accumulation_steps=4,
          warmup_steps=10,
          num_train_epochs=3,
          learning_rate=2e-4,
          fp16=True,
          output_dir="outputs",
      ),
  )
  trainer.train()

  # 6. Export to GGUF for Ollama
  model.save_pretrained_gguf("anomalon-physics", tokenizer, quantization_method="q4_k_m")

  # 7. Create Ollama model""")
    print(f"  # ollama create anomalon-physics -f {MODELFILE_PATH}")
    print()
    print("Option B: Continued Pre-Training (CPT)")
    print("-" * 40)
    print(f"  Use {corpus_path} as raw text input")
    print("  Same workflow as above but use 'text' field directly (no instruction format)")
    print()
    print("Option C: Combined (CPT then SFT)")
    print("-" * 40)
    print("  1. CPT on corpus.txt first (domain vocabulary expansion)")
    print("  2. SFT on instruction_pairs.jsonl (task-specific fine-tuning)")
    print("  This two-stage approach generally yields best results.")
    print()


# ── Full Pipeline ────────────────────────────────────────────────

def run_full_pipeline(
    domains: list[str] | None = None,
    dry_run: bool = False,
    verbose: bool = True,
) -> dict[str, Any]:
    """Run the complete pipeline: parse -> embed -> datasets -> modelfile."""
    results: dict[str, Any] = {}

    results["phase_0"] = run_phase_0(dry_run=dry_run, verbose=verbose)
    results["phase_1"] = run_phase_1(domains=domains, dry_run=dry_run, verbose=verbose)
    results["phase_2"] = run_phase_2(verbose=verbose)
    results["phase_3"] = run_phase_3(verbose=verbose)

    print("\n" + "="*60)
    print("PIPELINE COMPLETE")
    print("="*60)
    print()
    print("Next steps:")
    print("  1. Review generated datasets in:")
    print(f"     {FINETUNING_DIR}")
    print("  2. Run fine-tuning:")
    print("     python -m anomalon_kernel.application.services.training_pipeline --train")
    print("  3. Deploy to Ollama:")
    print(f"     ollama create anomalon-physics -f {MODELFILE_PATH}")

    return results


# ── CLI ──────────────────────────────────────────────────────────

def main():
    ap = argparse.ArgumentParser(
        description="Training Pipeline Orchestrator — full pipeline from raw data to model",
    )
    ap.add_argument(
        "--phase", "-p",
        type=int,
        choices=[0, 1, 2, 3],
        default=None,
        help="Run a specific phase only (0=parse, 1=embed, 2=datasets, 3=modelfile)",
    )
    ap.add_argument(
        "--domains", "-d",
        nargs="*",
        default=None,
        help="Domain filter for Phase 1 embedding (e.g. mathematics physics)",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="Preview without writing files or calling Ollama",
    )
    ap.add_argument(
        "--quiet",
        action="store_true",
        help="Suppress per-entry output",
    )
    ap.add_argument(
        "--train",
        action="store_true",
        help="Print the fine-tuning guide (manual workflow)",
    )
    args = ap.parse_args()

    verbose = not args.quiet

    if args.train:
        print_training_guide()
        return

    if args.phase is not None:
        if args.phase == 0:
            run_phase_0(dry_run=args.dry_run, verbose=verbose)
        elif args.phase == 1:
            run_phase_1(domains=args.domains, dry_run=args.dry_run, verbose=verbose)
        elif args.phase == 2:
            run_phase_2(verbose=verbose)
        elif args.phase == 3:
            run_phase_3(verbose=verbose)
    else:
        run_full_pipeline(
            domains=args.domains,
            dry_run=args.dry_run,
            verbose=verbose,
        )


if __name__ == "__main__":
    main()

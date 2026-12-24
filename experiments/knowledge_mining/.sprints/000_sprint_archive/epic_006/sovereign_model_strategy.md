# Sovereign Model Strategy: Fine-Tuning & Inference

> [!NOTE]
> **Objective**: Train a custom "Anomalon" LLM that understands our specific laws, architecture, and "flavor".
> **Tools**: LM Studio (Inference), Unsloth (Training), Ollama (Embeddings).

## 1. The Inference Interface (LM Studio)

LM Studio is an excellent **Run-Time Environment** for your local models. It allows you to:

1. **Load GGUF Models**: Run quantized models (e.g., `qwen2.5-coder-7b-instruct-v3-q4_k_m.gguf`) efficiently.
2. **Server Mode**: Expose an OpenAI-compatible API (`http://localhost:1234/v1`).
3. **Vision**: Some models support image inputs.

**Strategy**:

* Use LM Studio as the **Interactive Console** for the user to chat with the "Sovereign Model".
* Use `run_evo.py` (The Daemon) to talk to LM Studio's Local Server API if we want to swap out Ollama.

## 2. The Training Pipeline (Fine-Tuning)

To "improve an LM built just for us," we need to move beyond simple prompting (Context) to weight updates (Fine-Tuning).

### A. Data Generation (The RGB Datasets)

We will use the **Red/Green/Blue Agents** to generate synthetic training data.

1. **Green Dataset (The Builder)**:
    * **Input**: "Create a new Value Object for `GeneticCode`."
    * **Output**: Perfect Python code adhering to `laws.py`, using `Bluebird` composition, and passing `SymmetryHunter`.
    * *Goal*: Teach the model our specific coding style.

2. **Red Dataset (The Critic)**:
    * **Input**: Vulnerable/Bad Code.
    * **Output**: "VULNERABILITY DETECTED. Violation of Functor Law 2. Kill Score: 100."
    * *Goal*: Teach the model to be a ruthless auditor (Immune System).

3. **Blue Dataset (The Refactorer)**:
    * **Input**: Complex, messy code.
    * **Output**: Clean, compressed, DDD-compliant code.
    * *Goal*: Teach the model compression and organization.

### B. Training (LoRA Adapters)

We cannot retrain a 70B model from scratch. We will use **LoRA (Low-Rank Adaptation)**.

* **Tool**: `Unsloth` (Fastest/Most Efficient) or `Llama-Factory`.
* **Base Model**: `Qwen 2.5 Coder 7B` or `Llama 3 8B`.
* **Process**:
    1. Load Base Model.
    2. Feed RGB Datasets (JSONL format).
    3. Train for 1-3 epochs (on a single GPU).
    4. Save `.gguf` file (e.g., `anomalon-sovereign-v1.gguf`).

## 3. The RAG Layer (Context)

Even a fine-tuned model doesn't know "what happened today." We still need **Context**.

* **`.intelligence`**: Our vector store.
* **LM Studio**: Can load text files as context, but for the Daemon, we inject relevant chunks programmatically.

## Summary Workflow

1. **Generate Data**: Run `run_evo.py` to accumulate good code (Green) and bad code (Red).
2. **Train**: Every Sunday, run a fine-tuning job on the week's data.
3. **Deploy**: Copy the new `anomalon-sovereign-vX.gguf` to the LM Studio model folder.
4. **Inference**: User chats with the updated model in LM Studio.

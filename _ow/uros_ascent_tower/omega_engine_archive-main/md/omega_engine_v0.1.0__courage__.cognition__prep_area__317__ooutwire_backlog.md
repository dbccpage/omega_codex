#BACKLOG

## OBJECTIVE

### O1: Create a Claude Code Skill
The Claude Code skill must be able to look at our 

Ascent Tower at omega_core/src/ascent 

And at our Omega Engine at omega_core/src/omega_engine

ANd make itself an expert on the https://www.kaggle.com/competitions/nvidia-nemotron-model-reasoning-challenge

OUR CURRENT PYTHON FOR THE COMPETITION: anomalon_kernel\omega_core\kaggle_inference.py

### PRIMARY OBJECTIVE OF THE SKILL
1. Develop our Ascent Tower to align your Python for the Kaggle challenge to the winning version for the competition
2. Suggest new methods based on our Category, Quantum Mechcanical, and Topos Theoretic approaches to reasoning with LLMs (see Omega Engine SBE, mini-SBE, QUIP, EVERETT, MCTS, etc.)

### % WAYS TO IMPROVE PROMPTING:
  5 Ways to Improve Your Kaggle Nemotron Reasoning Score

  1. Use the Right Model: Nemotron-3-Nano-4B-BF16, not Nemotron-Mini-4B-Instruct

  Your kaggle_inference.py uses nvidia/Nemotron-Mini-4B-Instruct (line 19). The nvidia.md version uses the correct
  NVIDIA-Nemotron-3-Nano-4B-BF16. The Nano model is a hybrid Mamba-Transformer with native <think> reasoning support.
  The Mini-Instruct is an older, weaker model not designed for this competition. Also, you're quantizing to 4-bit NF4 in
   the inference script -- this kills math precision. The Nano-4B at native BF16 fits in ~8GB on a T4's 16GB. Drop
  quantization entirely and run at full BF16 as your nvidia.md version does.

  2. Add Tool-Integrated Reasoning (TIR) -- Code Execution

  NVIDIA's winning AIMO-2 approach used code execution inside the reasoning loop. Their 14B model jumped from 73.7% (CoT
   alone) to 76.3% (TIR) on AIME24. Your current approach is pure text generation. For math problems, instruct the model
   to write Python code to verify its answer, then actually execute it and feed the result back. This catches arithmetic
   errors that plague pure CoT. Your system prompt should say something like:

  "Think step by step. Write Python code to verify calculations. Put your final answer in \boxed{}."

  Then parse code blocks from the output, execute them in a sandboxed exec(), and use the code output to
  validate/override the text answer.

  3. Smarter Majority Voting -- Weighted Consensus, Not Raw Mode

  Your current collapse (line 124-127) takes Counter.most_common(1) -- a flat majority vote. Problems:
  - 8 branches with temp=0.7 is thin. NVIDIA used 64 samples (maj@64).
  - All answers are weighted equally regardless of confidence.

  Improvements inspired by your Everett Amplifier architecture (everett_amplifier.rs):
  - Increase branches to at least 32 (or 64 if time permits). Batch in groups of 4.
  - Weight by reasoning length -- longer, more detailed <think> chains that arrive at an answer correlate with higher
  accuracy. Discount short/degenerate responses.
  - Normalize answers before voting (e.g., 1/2 vs 0.5 vs \frac{1}{2} should all map to the same canonical form). Your
  regex only catches \boxed{} and "answer is" patterns; many valid answers slip through.

  4. Prompt Engineering -- Ditch the Omega Jargon, Use What the Model Was Trained On

  Your system prompt contains <IMMUNE>, H2_violation, H1_detachment, GOO_STATE, PURE_EIGENVECTOR, etc. (lines 68-74).
  The Nemotron-3-Nano model has never seen these tokens during training. They consume context window and confuse the
  model. What the model does understand:

  - "detailed thinking on" -- this is the correct trigger for Nemotron's native <think> mode. Keep this.
  - Everything else in the system prompt: remove it.

  Replace with a clean, math-focused prompt:
  detailed thinking on
  You are an expert mathematician. Solve problems step by step with rigorous reasoning.
  Verify your answer by checking it satisfies the original constraints.
  Always put your final answer in \boxed{}.

  This aligns with how the model was actually trained and what top Kaggle solutions use.

  5. Adaptive Temperature + Early Stopping

  Your fixed temperature=0.7 across all problems is suboptimal:
  - Easy problems (where the model quickly converges): Use temperature=0.1 or greedy decoding. If 4/4 of your first
  batch agree, skip remaining batches and move on. This is exactly what NVIDIA did -- "exit inference early if the model
   had already converged at the correct answer four or more times."
  - Hard problems (where first batch disagrees): Increase to temperature=0.8-1.0 for more diverse exploration, and use
  more branches.

  Implementation pattern:
  # First batch: greedy/low temp
  batch1 = generate(temperature=0.1, num_return_sequences=4)
  answers1 = extract_answers(batch1)
  if len(set(answers1)) == 1:
      final = answers1[0]  # Early convergence -- done
  else:
      # Disagreement: explore with higher temp
      remaining = generate(temperature=0.9, num_return_sequences=12)
      all_answers = answers1 + extract_answers(remaining)
      final = majority_vote(all_answers)

  This saves your 9-hour GPU budget for hard problems instead of wasting cycles on easy ones.

  ---
  Summary Ranking by Impact
  ┌─────┬───────────────────────────────────────┬───────────────────────────────────────────────────────┐
  │  #  │               Strategy                │                    Expected Impact                    │
  ├─────┼───────────────────────────────────────┼───────────────────────────────────────────────────────┤
  │ 1   │ Right model + no quantization         │ Foundational -- without this, everything else is moot │
  ├─────┼───────────────────────────────────────┼───────────────────────────────────────────────────────┤
  │ 2   │ Tool-integrated reasoning (code exec) │ Highest delta on math accuracy                        │
  ├─────┼───────────────────────────────────────┼───────────────────────────────────────────────────────┤
  │ 3   │ Clean prompt (remove jargon)          │ Free accuracy boost by not confusing the model        │
  ├─────┼───────────────────────────────────────┼───────────────────────────────────────────────────────┤
  │ 4   │ More branches + answer normalization  │ Converts marginal correct answers into votes          │
  ├─────┼───────────────────────────────────────┼───────────────────────────────────────────────────────┤
  │ 5   │ Adaptive temperature + early stopping │ Time efficiency = more branches on hard problems      │
  └─────┴───────────────────────────────────────┴───────────────────────────────────────────────────────┘
  Sources:
  - https://www.kaggle.com/competitions/nvidia-nemotron-model-reasoning-challenge
  - https://huggingface.co/nvidia/OpenMath-Nemotron-14B-Kaggle
  - https://blogs.nvidia.com/blog/reasoning-ai-math-olympiad/
  - https://www.kaggle.com/code/ryanholbrook/nvidia-nemotron-submission-demo
  - https://developer.nvidia.com/blog/train-a-reasoning-capable-llm-in-one-weekend-with-nvidia-nemo/
  
#### MISC
Develop techniques that improve reasoning accuracy using NVIDIA Nemotron models.

Participants will experiment with prompting, data pipelines, and lightweight fine-tuning while evaluating their approaches on a new reasoning benchmark developed by NVIDIA Research.

Start

6 days ago
Close
3 months to go
Merger & Entry
Description
Reasoning benchmarks are a useful way to measure progress on structured tasks. When approaches and results are shared openly, the community can compare methods, reproduce improvements, and iterate more effectively.

Today, reasoning improvements are explored across many independent efforts - often using different datasets, prompts, and evaluation setups - making direct comparison difficult. A shared benchmark and common baseline model allow techniques to be tested and compared more consistently.

While language models perform strongly on many tasks, structured reasoning benchmarks remain an active area of research and optimization.

In this competition, participants will work from a shared Nemotron 3 Nano baseline and a novel reasoning benchmark developed by NVIDIA Research. Nemotron provides an open foundation for this challenge, including openly available models, datasets, and training recipes that participants can build on or adapt within their own workflows.

You may experiment with:

Prompting strategies
Data filtering and curation
Synthetic data generation
Reinforcement learning
Lightweight fine-tuning
Or other approaches of your choice
Participants may use any training framework, tooling, or workflow to produce their LoRA adapter. NVIDIA-provided recipes are optional starting points - competitors are free to use other ecosystems and libraries (e.g., Hugging Face, Unsloth, Axolotl, TRL, or similar tooling).

The only requirement is that the final submission produces a compatible LoRA adapter for the Nemotron-3-Nano-30B base model.

Multiple valid solution paths are expected. Clear documentation - including notebooks and write-ups - is encouraged (and required for prize eligibility) to support reproducibility and communal learning.

By bringing models, datasets, and evaluation into an open, shared environment, this challenge creates an opportunity for collaborative iteration - strengthening open reasoning workflows that others can study, reuse, and extend.

Evaluation
Submissions are evaluated based on their Accuracy in solving the provided tasks. The NVIDIA Nemotron-3-Nano-30B model is loaded with your LoRA adapter (which must include an adapter_config.json) using the vLLM inference engine. For each test case, the model is prompted to generate a response and instructed to place its final answer within a \boxed{} LaTeX command. The metric extracts the final answer from the generated text, prioritizing content within the boxed format while falling back to other heuristic patterns or the last numeric value found. A prediction is graded as correct if it matches the ground truth either exactly as a string or within a relative numerical tolerance of 
. The final score is the proportion of correctly answered questions.

You may view the implementation of the metric here: NVIDIA Nemotron Metric. It is being run with the following parameters:

Parameter	Value
max_lora_rank	32
max_tokens	7680
top_p	1.0
temperature	0.0
max_num_seqs	64
gpu_memory_utilization	0.85
max_model_len	8192
Submitting
You must submit a LoRA adapter of rank at most 32 for the NVIDIA Nemotron-3-Nano-30B model packaged into a submission.zip file. You may consider adapting the NVIDIA Nemotron Submission Demo to produce your submission.

Timeline
March 16, 2026 - Start Date.
April 9, 2026 - Midpoint Cut-off Date
June 8, 2026 - Entry Deadline. You must accept the competition rules before this date in order to compete.
June 8, 2026 - Team Merger Deadline. This is the last day participants may join or merge teams.
June 15, 2026 - Competition End Date & Final Submission Deadline.
All deadlines are at 11:59 PM UTC on the corresponding day unless otherwise noted. The competition organizers reserve the right to update the contest timeline if they deem it necessary.

Prizes
To be eligible for any prize, teams must publish a public Kaggle notebook and solution write-up documenting the methods, datasets, and techniques used to produce the submission. Submissions without qualifying public documentation may be deemed ineligible for prizes.

Final Leaderboard Prizes

1st Place - $25,000 + 5 DGX Sparks
2nd Place - $15,000 + 2 DGX Sparks
3rd Place - $5,000 + 1 DGX Sparks
Note: A total of eight (8) NVIDIA DGX Spark systems (Approximate Retail Value: $4,699 per system) will be awarded based on final leaderboard placement. If any team has fewer eligible members than the number of DGX Spark systems allocated for that placement, or if any team member is ineligible to receive hardware due to export, shipping, or regional restrictions, any remaining units will cascade to the next highest-ranked teams on the final leaderboard until all eight (8) DGX Spark systems have been awarded.

Each eligible participant may receive no more than one (1) DGX Spark, and only officially registered team members are eligible to receive hardware prizes. NVIDIA reserves the right to verify team membership and eligibility prior to awarding hardware prizes.

Open Progress Prize (Mid-Competition Milestone)
Open Progress Prize: $5,000 + 1 DGX Sparks

Awarded to the team with the highest leaderboard score as of the Midpoint Cut-off Date: April 9, 2026.
Methodology submissions Cut-off Date: April 16, 2026.
Winners will be announced during Cloud NEXT (April 22-24, 2026)
If the top-ranked submission at the cutoff date does not meet these requirements, the prize will be awarded to the next highest eligible submission.

In the event of a tie, the prize will be awarded to the team whose qualifying submission was submitted earliest.

Each eligible participant may receive no more than one (1) DGX Spark.

Open Contribution Awards
The Open Contribution Awards recognize techniques that meaningfully advance reasoning performance using Nemotron models.

Three awards will be granted:

Best Data/Synthetic Data Method - 1 DGX Spark
Best RL Method - 1 DGX Spark
Best Fine-tuning Method - 1 DGX Spark
Participants must submit their entry for these awards through this form linking to their notebook and clearly identifying the category being entered.

Only submissions ranking within the top 10% of the final leaderboard will be considered for Open Contribution Awards.

Dataset Description
This dataset comprises a collection of logical reasoning puzzles requiring the identification and application of underlying transformation rules. The puzzles cover various domains, such as bit manipulation and algebraic equations.

File and Field Information
train.csv The training set containing puzzles and their corresponding solutions.

id - A unique identifier for each puzzle.
prompt - The puzzle description, including input-output examples and the specific instance to be solved.
answer - The ground truth solution for the puzzle.
test.csv A sample test set to help you author your submissions. When your submission is scored, this will be replaced by a test set of several hundred problems.

id - A unique identifier for each puzzle.
prompt - As in train.csv.
Note that your submission must be a file submission.zip containing a LoRA adapter. See the Evaluation page for details.
test.csv(1.46 kB)

2 of 2 columns


id

prompt
3

unique values
3

unique values
00066667
In Alice's Wonderland, a secret bit manipulation rule transforms 8-bit binary numbers. The transform...
000b53cf
In Alice's Wonderland, a secret bit manipulation rule transforms 8-bit binary numbers. The transform...
00189f6a
In Alice's Wonderland, secret encryption rules are used on text. Here are some examples: ucoov pwgtf...
No more data to show
Data Explorer
3.07 MB

test.csv

train.csv

Summary
2 files

5 columns

How to Get Started + Nemotron Model Reasoning Challenge Resources
Information for First-Timers
New to NVIDIA Nemotron open model family and its NeMo open libraries? If you’re just starting to explore these models, tools, or docs, feel free to start a new thread in this channel, or drop any first-timer questions here and folks can help you get unblocked. If you’re new to Nemotron and NeMo, skim the official Nemotron model pages, NeMo docs, and the resources listed below, then come back with specific questions about setup, fine-tuning, RL, or evaluation. Happy reasoning with Nemotron, and good luck climbing the leaderboard!

1. Core Nemotron model family (models & baselines)
Nemotron overview (model family, capabilities, benchmarks)
Nemotron GitHub(main repo and examples)
Nemotron 3 Nano technical blog (architecture, efficiency, training details)
Nemotron v3 collection on Hugging Face (ready-to-use checkpoints)
2. Nemotron open libraries for data & RL
Synthetic data generation NeMo Data Designer (generate domain/task-specific synthetic data):

GitHub: https://github.com/NVIDIA-NeMo/DataDesigner
Docs: https://nvidia-nemo.github.io/DataDesigner/latest/
Recipes: https://nvidia-nemo.github.io/DataDesigner/latest/recipes/cards/
Data filtering and curation NeMo Curator (multi‑modal data curation: text, images, video, audio):

GitHub: https://github.com/NVIDIA-NeMo/Curator
Docs: https://docs.nvidia.com/nemo/curator/latest/
RL & Gym (reasoning, behavior, agents) NeMo RL (RL training at scale with SOTA algorithms):

GitHub: https://github.com/NVIDIA-NeMo/RL
NeMo Gym (build/manage RL environments)

GitHub: https://github.com/NVIDIA-NeMo/gym
Available environments: https://github.com/NVIDIA-NeMo/Gym?tab=readme-ov-file#-available-environments
Guides & tutorials Nemotron 3 Super – multi‑stage RLVR & RLHF recipe with NeMo RL:

Guide: https://github.com/NVIDIA-NeMo/RL/blob/super-v3/docs/guides/nemotron-3-super.md
GRPO RLVR Jupyter notebook: https://github.com/NVIDIA-NeMo/Nemotron/tree/main/usage-cookbook/Nemotron-3-Super/grpo-dapo
Nemotron 3 Nano RL guide https://docs.nvidia.com/nemo/rl/nightly/guides/nemotron-3-nano.html

3. Nemotron open datasets (instruction-following & reasoning)
Pre‑training datasets collection: Link
Post‑training datasets: Link
RL instruction‑following dataset: Link
Agentic dataset:Link
RAG dataset: Link
Personas collection: Link
More NVIDIA datasets: Link
4. Cookbooks, recipes, and evaluation
Nemotron main repo (cookbooks, training recipes, deployment examples): https://github.com/NVIDIA-NeMo/Nemotron
Nemotron 3 Nano reproducibility / eval guide with NeMo Evaluator: https://github.com/NVIDIA-NeMo/Evaluator/blob/main/packages/nemo-evaluator-launcher/examples/nemotron/nano-v3-reproducibility.md
5. Community & learning paths
If you get stuck, want feedback on an idea, or just want to see how others are approaching the challenge, these are great next stops:

Nemotron / NVIDIA Developer Discord (join + Nemotron channel): Join: https://discord.com/invite/nvidiadeveloper

Nemotron Reasoning Challenge Discord channel: https://discord.gg/kRwhDfTW NVIDIA community email (questions, feedback, sharing work): community@nvidia.com

Learning paths

Build an AI agent (guide + code): https://developer.nvidia.com/topics/ai/how-to-build-an-ai-agent
GitHub: https://github.com/NVIDIA-NeMo
Build a RAG agent (guide + code): https://developer.nvidia.com/topics/ai/how-to-build-agentic-ai-rag
GitHub: https://github.com/NVIDIA-NeMo
Launchable environment for Nemotron (pre‑configured cloud env): https://brev.nvidia.com/launchable/deploy?launchableID=env-32kC34ErT9wsqTcJyaKMxBEuhr2
GitHub: https://github.com/NVIDIA-NeMo
Nemotron Labs livestreams playlist (deep dives, demos, Q&A): https://youtube.com/playlist?list=PL5B692fm6--vEL0FwctKghCpyEnBGAQJA&si=jhVNZVfdj_91hpEJ




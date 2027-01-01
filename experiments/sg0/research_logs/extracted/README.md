# Research logs extraction (AuthorityEffect: None)

8 prompts, 3 responses, 57 antibodies, 31 operads. Regenerate with `python3 ../../extract_walks.py`.

- The five `NSE0_*.yaml` prompt files are kept whole (system and user text), so `sha256` equals the hash of the source file.
- 52 antibodies and 26 operads are library rows inside those prompts. Each has one file; `prompt_sha256` is the first prompt that has it and `also_in_prompt_sha256` lists the later ones.
- The other 5 antibodies and 5 operads come from the replies to `sg_meta_001`, `sg_meta_002` and `rw_001`.
- Only those three prompts have a recorded response file (`responses/`); `NSE0_SG007`-`SG010`'s replies were folded into the next prompt's accumulated state and were not kept verbatim, so they have no response file.

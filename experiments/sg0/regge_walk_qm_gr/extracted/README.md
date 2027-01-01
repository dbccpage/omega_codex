# Regge Walk 2 extraction (AuthorityEffect: None)

23 prompts, one per distinct text sent in the 31 recorded calls; 31 responses, one per receipt (repeated trials of the same prompt can and do return different replies). `sources` on a prompt lists the receipts that used it; a response's `prompt_sha256`/`prompt_file` point back to its one prompt. Regenerate with `python3 ../../extract_walks.py`.

The folder's receipts define no antibodies or operads. The three `AB-RW2-SCREEN` antibodies written about these screens are in `../../regge_walk/extracted/antibodies/`.

`sha256` is the hash of the prompt or response text, not of the YAML file.

# Responses

**AuthorityEffect:** None. Replies to the [subprompts](../prompts/subprompts/README.md) of targets 029 to 043.

- `NNN/NNN.KK.lean`: the reply to part `NNN.KK`, saved as returned.
- `NNN_<name>.lean`: the joined file for target `NNN`, built from its parts as the subprompts README says.
  Its name is the one listed in section 5 of the [campaign](../prompts/campaign_029_043.md).

A reply is evidence only after it compiles here and its `#print axioms` output has been read.

## Answered outside this folder

- Target 032: [TerminationUnderRevision.lean](../../lean4/TerminationUnderRevision.lean), written here in one file with the
  names the parts fix, without Mathlib. Claims ANM-129 to ANM-133.

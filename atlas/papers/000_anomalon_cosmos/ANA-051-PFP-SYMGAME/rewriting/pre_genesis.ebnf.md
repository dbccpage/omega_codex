(* Pre-Genesis Inscription Grammar, Version 1.
   AuthorityEffect: None. GenesisEffect: None.
   Conforms to check_grammars.py EBNF subset. All productions defined here.

   Scope. A later host notation for selected inscriptions discussed in the
   source transcripts. This grammar was not tested by those model trials.
   The inscription alphabet is
   Sigma_pre = { "<", ">", "a", "b" }: two boundary delimiters and two opaque
   payload glyphs. The regime notation additionally uses braces and commas.
   The Sigma36 glyphs, the
   directed cut "<a->b>" and the admission events of genesis.ebnf and sn.ebnf
   arrive only with Genesis.

   Four syntactic states this grammar keeps apart. The ground carrier is not
   one of them. Parsing does not produce a carrier.
     absent input    no document at all; not a word, matched by no start
     empty word      the empty string; refused by every public start
     "<>"            ground_token; a literal host word, not a carrier
     "{}"            pre_genesis_regime with zero inscriptions; an empty host
                     list, not the empty word and not a transition

   Public starts, in order of growth:
     ground_token        exactly "<>"
     inscription         one balanced, non-nested bracketed inscription
     pre_genesis_regime  zero or more inscriptions between braces, commas
                         required between them; "{}" is the empty host list
                         and is not the empty word. Direct adjacency such as
                         "<><a><ab>" matches no public start.

   There are no event productions. The first event, supply("<>"), is the
   Genesis boundary and lives in
   ../../ANA-003-GEN/docs/primitives__grammar__genesis.ebnf.
   The directed cut "<a->b>" lives in ../../ANA-001-SN/grammar/sn.ebnf.
   Parsing a word admits no carrier, transition, or observational operation. *)

pre_genesis_regime = "{", [ inscription, { ",", inscription } ], "}" ;

inscription = ground_token | occupied_token ;
ground_token = "<>" ;
occupied_token = "<", payload, ">" ;

payload = payload_glyph, { payload_glyph } ;
payload_glyph = "a" | "b" ;

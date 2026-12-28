(* MSS-N primitive glyph family, version 1.
   AuthorityEffect: None. GenesisEffect: None.
   Each conformance case names its public start (code/check_mssn.py); there is
   no guessed union/default start. No implicit layout, normalization, semantic binding,
   bytecode execution, or required outer enclosure.
   EBNF convention: grammar/README.md. All productions are defined here.
   Numbers below are lexical annotations until a separate decoder is bound.
   Existing boundary/historical/DDC languages retain their canonical owners. *)

(* 01: Raw finite inscriptions over Gamma38, INCLUDING the empty word.
   Here < and > are ordinary marks. Balanced pairing is not an axiom. *)
raw_glyphs = { glyph | "<" | ">" } ;

(* 02: Nonempty words over Sigma36. No inferred token or entity boundaries. *)
word = glyph, { glyph } ;

(* 03-05: Three distinct tokenization contracts for unwrapped paths.
   glyph_path: a0 is two adjacent vertices with a missing direction: reject.
   label_path: a0 is one identifier.
   suffix_path: a0 is label a and annotation token 0.
   Repeated labels identify vertices ONLY under a declared identity policy. *)
glyph_path = glyph, { direction, glyph } ;
label_path = word, { direction, word } ;
suffix_path = suffix_vertex, { direction, suffix_vertex } ;
suffix_vertex = lower_latin, digits ;
direction = ">" | "<" ;

(* 06-07: Multiple paths; semicolon is an explicitly added separator.
   Order, repeated edges and isolated vertices are retained in the syntax. *)
path_list = glyph_path, { ";", glyph_path } ;
suffix_list = suffix_path, { ";", suffix_path } ;

(* 08-09: Explicit scalar/vector annotations. Literal spelling is retained.
   a:1/0 parses; division-by-zero is a later numeric-domain refusal.
   a[1,2] does not imply a metric space or a physical quantity. *)
scalar_path = scalar_vertex, { direction, scalar_vertex } ;
scalar_vertex = lower_latin, ":", scalar ;
vector_path = vector_vertex, { direction, vector_vertex } ;
vector_vertex = lower_latin, "[", scalar, { ",", scalar }, "]" ;
scalar = [ "+" | "-" ], digits, [ ".", digits | "/", digits ] ;

(* 10: Edge-position annotations: a>2>b has one annotated directed step.
   Both marks on each step must agree; a>2<b is outside this profile. *)
edge_weight_path = lower_latin, { weighted_link, lower_latin } ;
weighted_link = ">", scalar, ">" | "<", scalar, "<" ;

(* 11: Named relation marks; r is a label, not a built-in relation. *)
labelled_path = lower_latin, { "-", word, ">", lower_latin } ;

(* 12-13: Binary prefix/postfix trees over the same glyph/operator inventory.
   Postfix uses a consuming right-recursive form, not left recursion.
   These encode binary trees; they do not silently flatten into graph walks. *)
prefix_tree = glyph | direction, prefix_tree, prefix_tree ;
postfix_tree = glyph, { postfix_tree, direction } ;

(* 14-16: Delimited sequence, nested grouping, and named application shape.
   Parentheses/grouping do not assert sethood or function evaluation. *)
sequence = glyph, { ",", glyph } ;
nested_tree = glyph | "(", [ nested_tree, { ",", nested_tree } ], ")" ;
head_term = word, [ "(", [ head_term, { ",", head_term } ], ")" ] ;

(* 17: Ordered source/target incidence lists, including multiplicities.
   Hypergraph/set semantics need a declared decoder and equality policy. *)
incidence = incidence_item, { ";", incidence_item } ;
incidence_item = glyph_group, ">", glyph_group ;
glyph_group = "[", glyph, { ",", glyph }, "]" ;

(* 18-19: Concrete finite Unicode presentations; these are examples, not a
   universal Unicode alphabet. Exact literal sequences, including the ZWJ in
   the technologist token, are significant. No normalization is implicit. *)
unicode_path = unicode_glyph, { unicode_direction, unicode_glyph } ;
arrow_path = glyph, { unicode_direction, glyph } ;
unicode_direction = "→" | "←" ;
unicode_glyph = "α" | "β" | "γ" | "□" | "●" | "𓀀" | "𓂀" | "👩‍💻" ;

(* 20-21: Downstream serialization surfaces. Bit strings have no implicit
   word size; octets is a LOWERCASE HEX TEXT view of one or more bytes.
   Neither is executable bytecode without a separate codebook/machine. *)
bitstream = bit, { bit } ;
bit = "0" | "1" ;
octets = hex_digit, hex_digit, { hex_digit, hex_digit } ;
hex_digit = digit | "a" | "b" | "c" | "d" | "e" | "f" ;

(* 22: Directed string-rewrite rule shape over Sigma36, with optional empty
   sides. =>a denotes an insertion rule only after its action is declared.
   A rule inscription does not apply itself. *)
rewrite_rule = { glyph }, "=>", { glyph } ;

digits = digit, { digit } ;
glyph = lower_latin | digit ;
digit = "0" | "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" ;
lower_latin = "a" | "b" | "c" | "d" | "e" | "f" | "g" | "h" | "i" | "j"
            | "k" | "l" | "m" | "n" | "o" | "p" | "q" | "r" | "s" | "t"
            | "u" | "v" | "w" | "x" | "y" | "z" ;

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

(* S(n) Presentation Grammar and Wire Token Definitions, Version 1.
   AuthorityEffect: None. GenesisEffect: None.
   Conforms to check_grammars.py EBNF subset. All productions defined here. *)

(* Master presentation surface covering the later flat S(n) wire forms *)
sn_presentation = ground_token | supplied_token | relation_token | section_lift | retraction_map | non_descent ;

(* Stage S(0): Ground token; one opaque token, two ASCII bytes; no datum admission *)


(* Stage S(1): Supplied mark syntax; no admission is performed *)
supplied_token = "<", glyph, ">" ;

(* Stage S(2) and S(3): Retained pairs, directed cuts, and simplicial cuts *)
relation_token = retained_pair | directed_cut | simplex_cut ;
retained_pair = "<", glyph, glyph, ">" ;
directed_cut = "<", glyph, "->", glyph, ">" ;
simplex_cut = "[", glyph, ",", glyph, "]" ;

(* Stage S(6): Section lift and retraction down-map *)
section_lift = "u_", digits, "<", inner_body, ">" ;
retraction_map = "r_", digits, "<", inner_body, ">" ;
non_descent = "NON_DESCENT" ;

(* Inner body inside lift or retraction enclosure *)
inner_body = ( glyph, "->", glyph ) | ( glyph, ",", glyph ) | glyphs ;

(* Terminals and character sets over Sigma36 *)

glyphs = { glyph } ;

(* Witnessed Difference Programme (WDP) Grammar, Version 1.
   AuthorityEffect: None. GenesisEffect: None.
   Conforms to check_grammars.py EBNF subset. All productions defined here.
   Encodes witnessed differences, transport events, quotient forms,
   primal/dual balance projections, and typed obstruction refusals. *)

(* Master start profile *)
wdp_statement = difference_item | transport_event | quotient_witness | balance_matrix | refusal ;

(* 1. Witnessed Difference Tokens *)
difference_item = distinct_cut | simplex_pair | marked_quotient ;
distinct_cut = "<", glyph, "!=", glyph, ">" ;
simplex_pair = "<", glyph, ",", glyph, ">" ;
marked_quotient = "quot<", glyph, "/", word, ">" ;

(* 2. Transport & Homotopy Events *)
transport_event = d0_map | d1_map | h_homotopy ;
d0_map = "d0(", glyph, ")" ;
d1_map = "d1(", glyph, ",", glyph, ")" ;
h_homotopy = "H(", glyph, ",", glyph, ")" ;

(* 3. Quotient Witness & Obstruction Profile *)
quotient_witness = "witness<", "fiber:", word, ",", "status:", witness_status, ">" ;
witness_status = "EXACT_REPAIR" | "HOMOTOPIC_ZERO" | "CLOSED_CLASS" | "OPEN_OBSTRUCTION" ;

(* 4. Balance Matrix & Complex Composite *)
balance_matrix = "balance<", "sites:", digits, ",", "trace:", digits, ">" ;

(* 5. Typed Refusal Codes *)
refusal = "refusal<", refusal_code, ">" ;
refusal_code = "ERR_FIBER_NON_CONSTANT" | "ERR_MALFORMED_FILLER" | "ERR_CAPACITY_EXHAUSTED" | "ERR_DUAL_IMBALANCE" ;

(* 6. Terminals and Character Sets over Sigma36 *)

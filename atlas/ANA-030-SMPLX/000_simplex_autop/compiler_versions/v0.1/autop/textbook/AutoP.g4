// AutoP.g4 - ANTLR4 grammar for the AutoP (.atp) language
// Supports: Algebra, Categories, Logic, HoTT, (∞,1)-categories, TQFTs, and Body Expressions

grammar AutoP;

// ======================
// LEXER RULES
// ======================

// Keywords
UNIVERSE     : 'universe';
EXTENDS      : 'extends';
WHERE        : 'where';
CLOSED_UNDER : 'closed_under';
FIBRANT      : 'fibrant';
UNIVALENT    : 'univalent';
CUMULATIVE   : 'cumulative';
SUPPORT_HITS : 'support_HITs';

PATH         : 'path';
REFL         : 'refl';
AP           : 'ap';
CONCAT       : 'concat';
INV          : 'inv';

HITYPE       : 'hitype';
POINT        : 'point';
HOMOTOPY     : 'homotopy';
SQUARE       : 'Square';

TRUNC        : 'trunc';
HPROP        : 'hProp';
HSET         : 'hSet';

DTYPE        : 'dtype';
WEAK_COMPOSITION : 'weak_composition';
ASSOC_UP_TO  : 'assoc_up_to';
UNITORS_UP_TO : 'unitors_up_to';
PENTAGON     : 'pentagon';

INFCAT       : 'infcat';
MODEL        : 'model';
SIMPLICIAL   : 'simplicial';
SEGAL        : 'segal';
QUASI        : 'quasi';
OBJECTS      : 'objects';
HOM          : 'hom';
COMP         : 'comp';
UNITAL       : 'unital';
ASSOCIATIVE_UP_TO_HOMOTOPY : 'associative_up_to_homotopy';

WF           : 'wf';
OBJ_MAP      : 'obj_map';
MOR_MAP      : 'mor_map';
PRESERVES_ID_UP_TO : 'preserves_id_up_to';
PRESERVES_COMP_UP_TO : 'preserves_comp_up_to';

NH           : 'nh';
COMPONENT    : 'component';
COHERENCE_SQUARE : 'coherence_square';
HIGHER_COHERENCE : 'higher_coherence';

UNIVALENCE   : 'univalence';
ON           : 'on';
EQUIV_TO_PATH : 'equiv_to_path';
TRANSPORT_ALONG : 'transport_along';
CANONICAL_UNIVERSE : 'canonical_universe';

GLUE         : 'glue';
VIA          : 'via';

CUBICAL      : 'cubical';
DIM          : 'dim';
FILLER       : 'filler';
CONNECTION   : 'connection';

TQFT         : 'tqft';
FROM         : 'from';
TO           : 'to';
MONOIDAL     : 'monoidal';
INVARIANT_UNDER_DIFFEO : 'invariant_under_diffeo';
SATISFIES_SEGAL : 'satisfies_segal';

COB          : 'Cob';
VECT         : 'Vect';
HILB         : 'Hilb';
SP           : 'Sp';

ALGEBRA      : 'algebra';
OPERATION    : 'operation';
AXIOM        : 'axiom';
ISGROUP      : 'IsGroup';

CATEGORY     : 'category';
OBJECT       : 'object';
MORPHISM     : 'morphism';
IDENTITY     : 'identity';
COMPOSE      : 'compose';
ASSOC        : 'assoc';
ID_LEFT      : 'id_left';
ID_RIGHT     : 'id_right';

LOGIC        : 'logic';
PROP         : 'prop';
AND          : 'and';
OR           : 'or';
IMPLIES      : 'implies';
NOT          : 'not';
FORALL       : 'forall';
EXISTS       : 'exists';

MODULE       : 'module';
IMPORT       : 'import';
PROPOSITION  : 'proposition';
PROOF        : 'proof';
BY           : 'by';
CONCLUDE     : 'conclude';

// Phase 1 Body & Algebra Keywords
TYPE         : 'type';
BUNDLE       : 'bundle';
MANIFOLD     : 'manifold';
STRUCTURE    : 'structure';
DIAGRAM      : 'diagram';
RULE         : 'rule';
INVARIANT    : 'invariant';
COMPLEX      : 'complex';
INCLUDE      : 'include';

// Phase 2 Higher Cell Keywords
CELL         : 'cell';

// Part 4 Body Keywords
SECTION      : 'section';
CERTIFY      : 'certify';
OBSERVE      : 'observe';
CONDITION    : 'condition';
EMITS        : 'emits';
REQUIRES     : 'requires';
MAPS         : 'maps';
THEOREM      : 'theorem';
VERIFIER     : 'verifier';
GRAPH        : 'graph';
VERTEX       : 'vertex';
EDGE         : 'edge';
LET          : 'let';
IN           : 'in';
ID           : 'id';

// ======================
// QUARANTINED KEYWORDS (BANNED)
// ======================
// These are recognized by the lexer but deliberately EXCLUDED from the parser's identifier rule.
// This ensures that any attempt to use them results in a syntax error, protecting the
// declarative purity of AutoP.

// Optimization / Search
BANNED_METRIC   : 'metric';
BANNED_REPAIR   : 'repair';
BANNED_STRATEGY : 'strategy';
BANNED_TOLERANCE: 'tolerance';
BANNED_STEPS    : 'steps';
BANNED_BEST     : 'best';
BANNED_OPTIMIZE : 'optimize';
BANNED_MINIMIZE : 'minimize';
BANNED_MAXIMIZE : 'maximize';
BANNED_SCORE    : 'score';
BANNED_RANK     : 'rank';
BANNED_SELECT   : 'select';
BANNED_SCHEDULE : 'schedule';

// Evaluation / Control
BANNED_ACCEPT   : 'accept';
BANNED_REJECT   : 'reject';
BANNED_HALT     : 'halt';
BANNED_CONVERGE : 'converge';
BANNED_ITERATE  : 'iterate';
BANNED_LOOP     : 'loop';
BANNED_RETRIES  : 'retries';
BANNED_COMPUTE  : 'compute';
BANNED_APPLY    : 'apply';
BANNED_RUN      : 'run';
BANNED_REDUCE   : 'reduce';
BANNED_NORMALIZE: 'normalize';
BANNED_SOLVE    : 'solve';

// Pattern Matching
BANNED_MATCH    : 'match';
BANNED_CASE     : 'case';
BANNED_ELIM     : 'elim';
BANNED_DESTRUCT : 'destruct';

// Imperative / Generative
BANNED_GENERATE : 'generate';
BANNED_REFINE   : 'refine';
BANNED_MUTATE   : 'mutate';
BANNED_ASSIGN   : 'assign';
BANNED_UPDATE   : 'update';
BANNED_PUSH     : 'push';
BANNED_POP      : 'pop';
BANNED_YIELD    : 'yield';

// Runtime
BANNED_ASYNC    : 'async';
BANNED_AWAIT    : 'await';
BANNED_SPAWN    : 'spawn';
BANNED_SLEEP    : 'sleep';
BANNED_TIMEOUT  : 'timeout';
BANNED_RETRY    : 'retry';

// Literals & Symbols
IDENT        : [a-zA-Z_][a-zA-Z0-9_']*;
NUMBER       : [0-9]+;
STRING_LIT   : '"' ~["
\]* '"';
LINE_COMMENT : '//' ~[
]* -> skip;
BLOCK_COMMENT: '/*' .*? '*/' -> skip;
WS           : [ 	
]+ -> skip;

// Operators
COLON        : ':';
COMMA        : ',';
DOT          : '.';
EQUAL        : '=';
ARROW        : '->';
DARROW       : '=>';
MODIFICATION : '==>'; // 3-cell arrow
TQFT_FUNCTOR : '=>>'; // TQFT functor
SHEAF_FUNCTOR: '-->'; // Sheaf functor
LARROW       : '<-';  // Span leg
TILDE        : '~';
LBRACE       : '{';
RBRACE       : '}';
LPAREN       : '(';
RPAREN       : ')';
LSQUARE      : '[';
RSQUARE      : ']';
MINUS        : '-';
PLUS         : '+';
STAR         : '*';
SLASH        : '/';
CARET        : '^';
AT           : '@';
BACKTICK     : '`';
PIPE         : '|';
PARALLEL     : '||';
COMP_THEN    : '>>>';
COMP_AFTER   : '∘';

// ======================
// PARSER RULES
// ======================

program
    : (section_decl
     | type_decl
     | bundle_decl
     | manifold_decl
     | structure_decl
     | diagram_decl
     | rule_decl
     | invariant_decl
     | complex_decl
     | include_decl
     | cell_decl
     | proof_decl
     | certify_decl
     | observe_decl
     | equation
     | universe_decl
     | path_type_decl
     | hitype_decl
     | truncation_decl
     | directed_type_decl
     | infinity_category_decl
     | weak_functor_decl
     | natural_homotopy_decl
     | univalence_axiom
     | glue_type_decl
     | cubical_structure
     | tqft_decl
     | algebra_decl
     | category_decl
     | logic_decl
     | proposition_decl
     | module_decl
     | import_decl
     | graph_decl)*
    EOF
    ;

// ----------------------
// Phase 1: Core Declarations
// ----------------------
type_decl
    : TYPE name=IDENT COLON type_expr target_annotation*
    ;

bundle_decl
    : BUNDLE name=IDENT COLON type_expr ARROW type_expr target_annotation* (WHERE body_sections_proofs)?
    ;

manifold_decl
    : MANIFOLD name=IDENT target_annotation* (WHERE body_sections_proofs)?
    ;

structure_decl
    : STRUCTURE name=IDENT params=param_list? target_annotation* (WHERE body_sections_proofs)?
    ;

diagram_decl
    : DIAGRAM name=IDENT target_annotation* (WHERE body_sections_proofs)?
    ;

rule_decl
    : RULE name=IDENT target_annotation* (WHERE body_sections_proofs)?
    ;

invariant_decl
    : INVARIANT name=IDENT COLON expr target_annotation*
    ;

complex_decl
    : COMPLEX name=IDENT COLON type_expr target_annotation* (WHERE body_sections_proofs)?
    ;

include_decl
    : INCLUDE path=STRING_LIT
    ;

// ----------------------
// Phase 2: Higher Cells
// ----------------------
cell_decl
    : CELL level=NUMBER name=IDENT COLON type_expr target_annotation* (WHERE body_sections_proofs)?
    ;

// ----------------------
// Body Blocks
// ----------------------
body_sections_proofs
    : (section_decl | proof_decl | certify_decl | observe_decl)*
    ;

section_decl
    : SECTION name=IDENT params=param_list? COLON type_expr target_annotation*
    ;

proof_decl
    : PROOF name=IDENT (LSQUARE ident_list RSQUARE)? COLON proof_statement
    ;

certify_decl
    : CERTIFY name=IDENT params=param_list? WHERE
      (CONDITION name=IDENT COLON expr)*
      target_annotation*
    ;

observe_decl
    : OBSERVE name=IDENT params=param_list? COLON expr target_annotation*
    ;

equation
    : lhs=expr EQUAL rhs=expr
    ;

target_annotation
    : EMITS target_name
    | REQUIRES target_name (THEOREM | VERIFIER)? IDENT
    | MAPS target_name (THEOREM | VERIFIER)? IDENT
    ;

target_name : 'lean' | 'rust' | 'python' ;

graph_decl
    : GRAPH name=IDENT LBRACE (vertex_decl | edge_decl)* RBRACE
    ;

vertex_decl
    : VERTEX name=IDENT COLON type_expr
    ;

edge_decl
    : EDGE name=IDENT ARROW target=IDENT (COLON type_expr)?
    ;

proof_statement
    : expr // Deferred opacity representation
    ;

ident_list
    : IDENT (COMMA IDENT)*
    ;

// ----------------------
// Phase 3-5 Declarations
// ----------------------
universe_decl
    : UNIVERSE level=universe_level? name=IDENT (EXTENDS base=IDENT)?
      (WHERE (closed_under | fibrant | univalent | cumulative | support_hitts)*)?
    ;

universe_level
    : LPAREN ('level'? NUMBER) RPAREN
    ;

closed_under
    : CLOSED_UNDER type_constructor (COMMA type_constructor)*
    ;

type_constructor
    : 'Pi' | 'Sigma' | 'Id' | 'W' | 'Univ' | 'Nat' | 'Circle' | 'Suspension'
    ;

fibrant : FIBRANT ;
univalent : UNIVALENT ;
cumulative : CUMULATIVE ;
support_hitts : SUPPORT_HITS ;

path_type_decl
    : PATH name=IDENT COLON lhs=expr EQUAL rhs=expr (IN ty=type_expr)?
      (AT vars+=IDENT (COMMA vars+=IDENT)*)?
      (WHERE (path_constructor | path_law)*)?
    ;

path_constructor
    : REFL (COLON FORALL x=IDENT COLON ty=type_expr DOT x EQUAL x)?
    ;

path_law
    : AP COLON fn=expr ARROW pty=path_expr
    | CONCAT COLON p1=path_expr ARROW p2=path_expr ARROW pty=path_expr
    | INV COLON p=path_expr ARROW pty=path_expr
    ;

hitype_decl
    : HITYPE name=IDENT params=param_list? ':=' LBRACE
      (point_constructor | path_constructor | homotopy_constructor)*
      RBRACE
      (WHERE (induction_principle | recursion_principle | proof_decl)*)?
    ;

induction_principle: 'induction' COLON expr ;
recursion_principle: 'recursion' COLON expr ;

point_constructor
    : POINT name=IDENT COLON ty=type_expr
    ;

homotopy_constructor
    : HOMOTOPY name=IDENT COLON SQUARE LPAREN e1=expr COMMA e2=expr COMMA e3=expr COMMA e4=expr RPAREN
    ;

truncation_decl
    : TRUNC level=trunc_level? OF ty=type_expr ARROW name=IDENT
      (WHERE proof_decl*)?
    ;

trunc_level
    : MINUS? NUMBER
    | HPROP
    | HSET
    ;

directed_type_decl
    : DTYPE name=IDENT params=param_list? WHERE
      (object_decl | morphism_decl | coherence_cell | weak_composition_rule | fibrant | cofibrant)*
    ;

object_decl
    : OBJECT name=IDENT COLON type_expr
    ;

morphism_decl
    : MORPHISM name=IDENT COLON type_expr
    ;

coherence_cell
    : CELL name=IDENT COLON src=expr (DARROW | MODIFICATION) tgt=expr ('over' domain=expr)?
    ;

weak_composition_rule
    : WEAK_COMPOSITION COLON
      (ASSOC_UP_TO COLON ty=type_expr
      | UNITORS_UP_TO COLON ty=type_expr
      | PENTAGON COLON proof=proof_statement)
    ;

cofibrant : 'cofibrant' ;

infinity_category_decl
    : INFCAT name=IDENT (EXTENDS base=IDENT)?
      ('with' MODEL (SIMPLICIAL | SEGAL | QUASI))?
      WHERE
      (OBJECTS type_expr
      | HOM name=IDENT COLON t1=type_expr ARROW t2=type_expr ARROW HSET
      | COMP COLON 'partial' expr
      | UNITAL COLON proof=proof_statement
      | ASSOCIATIVE_UP_TO_HOMOTOPY COLON proof=proof_statement)*
    ;

weak_functor_decl
    : WF name=IDENT COLON src=IDENT '-~>' tgt=IDENT WHERE
      (OBJ_MAP COLON fn=expr
      | MOR_MAP COLON fn=expr
      | PRESERVES_ID_UP_TO COLON path=expr
      | PRESERVES_COMP_UP_TO COLON path=expr
      | coherence_cell)*
    ;

natural_homotopy_decl
    : NH name=IDENT COLON src=IDENT '-~=>' tgt=IDENT WHERE
      (COMPONENT name=IDENT COLON expr)
      (COHERENCE_SQUARE COLON proof=proof_statement)?
      (HIGHER_COHERENCE COLON hitype=expr)?
    ;

univalence_axiom
    : UNIVALENCE ON name=IDENT COLON ty=type_expr
      (WHERE
        (EQUIV_TO_PATH COLON fn=expr
        | TRANSPORT_ALONG COLON fn=expr
        | CANONICAL_UNIVERSE COLON name=IDENT)
      )?
    ;

glue_type_decl
    : GLUE name=IDENT COLON ty=type_expr LSQUARE lhs=expr TILDE rhs=expr RSQUARE
      VIA equiv=expr
      (WHERE 'partial' COLON part=expr)?
    ;

cubical_structure
    : CUBICAL 'with'
      (DIM COLON name=IDENT
      | PATH COLON src=IDENT ARROW tgt=IDENT LSQUARE dim=IDENT RSQUARE
      | FILLER COLON expr
      | CONNECTION COLON expr)*
    ;

tqft_decl
    : TQFT name=IDENT FROM cob=cobordism_category TO target=target_category
      (WHERE
        ('on_objects' mapping+=obj_mapping (COMMA mapping+=obj_mapping)*
        | 'on_morphisms' mapping+=mor_mapping (COMMA mapping+=mor_mapping)*
        | MONOIDAL COLON proof=proof_statement
        | INVARIANT_UNDER_DIFFEO COLON proof=proof_statement
        | SATISFIES_SEGAL COLON proof=proof_statement)
      )?
    ;

cobordism_category
    : COB LPAREN n=NUMBER RPAREN
    ;

target_category
    : VECT | HILB | SP | IDENT
    ;

obj_mapping
    : src=expr (ARROW | TQFT_FUNCTOR | SHEAF_FUNCTOR) tgt=expr
    ;

mor_mapping
    : src=expr (ARROW | TQFT_FUNCTOR | SHEAF_FUNCTOR) tgt=expr
    ;

algebra_decl
    : ALGEBRA name=IDENT WHERE
      (OPERATION name=IDENT COLON ty=type_expr)*
      (AXIOM name=IDENT COLON proof=proof_statement)*
    ;

category_decl
    : CATEGORY name=IDENT WHERE
      (OBJECT name=IDENT COLON ty=type_expr)*
      (MORPHISM name=IDENT COLON ty=type_expr)*
      (IDENTITY name=IDENT COLON ty=type_expr)*
      (COMPOSE COLON expr)
      (ASSOC COLON proof=proof_statement)?
      (ID_LEFT COLON proof=proof_statement)?
      (ID_RIGHT COLON proof=proof_statement)?
    ;

logic_decl
    : LOGIC name=IDENT WHERE
      (PROP name=IDENT COLON ty=type_expr)*
      (AND | OR | IMPLIES | NOT | FORALL | EXISTS)*
    ;

proposition_decl
    : PROPOSITION name=IDENT (WHERE proof=proof_statement)?
      (PROOF COLON proof_steps+=proof_step*)?
    ;

proof_step
    : BY tactic=IDENT
    | CONCLUDE COLON expr
    ;

module_decl
    : MODULE name=IDENT LBRACE program RBRACE
    ;

import_decl
    : IMPORT path=STRING_LIT
    ;

// ======================
// TYPE AND EXPRESSION RULES (Part 4)
// ======================

type_expr
    : quantified_type
    | product_type ((ARROW | TQFT_FUNCTOR | SHEAF_FUNCTOR) type_expr)?
    ;

quantified_type
    : FORALL ident_list COLON type_expr
    ;

product_type
    : atom_type (STAR atom_type)*
    ;

atom_type
    : 'Id' LPAREN type_expr COMMA expr COMMA expr RPAREN
    | 'equiv' LPAREN type_expr COMMA type_expr RPAREN
    | 'transport' LPAREN type_expr COMMA expr COMMA expr RPAREN
    | AP LPAREN expr COMMA expr RPAREN
    | 'J' LPAREN type_expr COMMA expr COMMA expr RPAREN
    | 'unit'
    | REFL
    | IDENT (LSQUARE ident_list RSQUARE)? (LPAREN type_expr (COMMA type_expr)* RPAREN)?
    | LPAREN type_expr RPAREN
    ;

param_list
    : LPAREN param (COMMA param)* RPAREN
    ;

param
    : IDENT (COLON type_expr)?
    ;

path_expr
    : IDENT
    | expr EQUAL expr (IN expr)?
    ;

// Detailed Expression Hierarchy (Part 4)
expr
    : compose_expr
    ;

compose_expr
    : tensor_expr ((COMP_THEN | COMP_AFTER) tensor_expr)*
    ;

tensor_expr
    : add_expr (PARALLEL add_expr)*
    ;

add_expr
    : mul_expr ((PLUS | MINUS) mul_expr)*
    ;

mul_expr
    : pow_expr ((STAR | SLASH) pow_expr)*
    ;

pow_expr
    : base_expr (CARET pow_expr)?
    ;

base_expr
    : MINUS base_expr
    | LET IDENT EQUAL expr IN expr
    | IDENT LPAREN (expr (COMMA expr)*)? RPAREN
    | LPAREN expr COMMA (expr (COMMA expr)*)? RPAREN
    | LPAREN expr RPAREN
    | NUMBER
    | STRING_LIT
    | ID
    | REFL
    | AP LPAREN expr COMMA expr RPAREN
    | 'J' LPAREN expr COMMA expr COMMA expr RPAREN
    | IDENT
    ;

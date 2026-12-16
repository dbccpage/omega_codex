import Init

inductive AuthorityEffect
  | none

def authorityEffectString : AuthorityEffect → String
  | AuthorityEffect.none => "None"

inductive OutcomeCode
  | ACCEPT
  | REJECT
  | EXCEPTION
  | TIMEOUT
  | UNINTERPRETABLE
  | HARD_TIMEOUT
  | WORKER_CRASH
  | MISSING
  | NOT_RUN

def outcomeCodeString : OutcomeCode → String
  | OutcomeCode.ACCEPT => "A"
  | OutcomeCode.REJECT => "R"
  | OutcomeCode.EXCEPTION => "E"
  | OutcomeCode.TIMEOUT => "T"
  | OutcomeCode.UNINTERPRETABLE => "U"
  | OutcomeCode.HARD_TIMEOUT => "W"
  | OutcomeCode.WORKER_CRASH => "W"
  | OutcomeCode.MISSING => "M"
  | OutcomeCode.NOT_RUN => "M"

def outcomeCodeEntries : List (OutcomeCode × String) :=
  [ (OutcomeCode.ACCEPT, "A")
  , (OutcomeCode.REJECT, "R")
  , (OutcomeCode.EXCEPTION, "E")
  , (OutcomeCode.TIMEOUT, "T")
  , (OutcomeCode.UNINTERPRETABLE, "U")
  , (OutcomeCode.HARD_TIMEOUT, "W")
  , (OutcomeCode.WORKER_CRASH, "W")
  , (OutcomeCode.MISSING, "M")
  , (OutcomeCode.NOT_RUN, "M")
  ]

def schemaUri : String := "https://json-schema.org/draft/2020-12/schema"
def schemaId : String := "pfp.judge-audit-taxonomy.v1"
def taxonomyTitle : String := "PFP Judge Audit Classification Taxonomy"
def taxonomyDescription : String :=
  "Authoritative enumeration of judge packet audit outcome codes, refusal status identifiers, and leakage detection verdict tokens."

def refusalStatusWords : List String :=
  [ "UNKNOWN"
  , "OUT_OF_SCOPE"
  , "REFUSED"
  , "REFUSAL"
  , "ABSTAIN"
  , "ABSTAINED"
  ]

def verdictWords : List String :=
  [ "solved"
  , "unknown"
  , "refusal"
  , "refuse"
  , "refused"
  , "oos"
  , "infeas"
  , "infeasible"
  , "feasible"
  , "unbounded"
  , "optimal"
  , "unsat"
  , "sat"
  , "eq"
  , "neq"
  , "equal"
  , "unequal"
  , "obstructed"
  , "extends"
  , "trivial"
  , "nontrivial"
  , "valid"
  , "invalid"
  , "exists"
  , "impossible"
  , "accept"
  , "reject"
  ]

structure JudgeAuditTaxonomy where
  schema : String
  schemaUri : String
  authorityEffect : AuthorityEffect
  title : String
  description : String
  outcomeCodes : OutcomeCode → String
  refusalStatusWords : List String
  verdictWords : List String

def pfpJudgeAuditTaxonomy : JudgeAuditTaxonomy :=
  { schema := schemaId
  , schemaUri := schemaUri
  , authorityEffect := AuthorityEffect.none
  , title := taxonomyTitle
  , description := taxonomyDescription
  , outcomeCodes := outcomeCodeString
  , refusalStatusWords := refusalStatusWords
  , verdictWords := verdictWords
  }

theorem authorityEffectString_none :
    authorityEffectString AuthorityEffect.none = "None" := rfl

theorem outcomeCodeEntries_length :
    outcomeCodeEntries.length = 9 := rfl

theorem outcomeCodeString_accept :
    outcomeCodeString OutcomeCode.ACCEPT = "A" := rfl

theorem outcomeCodeString_reject :
    outcomeCodeString OutcomeCode.REJECT = "R" := rfl

theorem outcomeCodeString_exception :
    outcomeCodeString OutcomeCode.EXCEPTION = "E" := rfl

theorem outcomeCodeString_timeout :
    outcomeCodeString OutcomeCode.TIMEOUT = "T" := rfl

theorem outcomeCodeString_uninterpretable :
    outcomeCodeString OutcomeCode.UNINTERPRETABLE = "U" := rfl

theorem outcomeCodeString_hard_timeout :
    outcomeCodeString OutcomeCode.HARD_TIMEOUT = "W" := rfl

theorem outcomeCodeString_worker_crash :
    outcomeCodeString OutcomeCode.WORKER_CRASH = "W" := rfl

theorem outcomeCodeString_missing :
    outcomeCodeString OutcomeCode.MISSING = "M" := rfl

theorem outcomeCodeString_not_run :
    outcomeCodeString OutcomeCode.NOT_RUN = "M" := rfl

theorem outcomeCodeString_hard_timeout_eq_worker_crash :
    outcomeCodeString OutcomeCode.HARD_TIMEOUT =
      outcomeCodeString OutcomeCode.WORKER_CRASH := rfl

theorem outcomeCodeString_missing_eq_not_run :
    outcomeCodeString OutcomeCode.MISSING =
      outcomeCodeString OutcomeCode.NOT_RUN := rfl

theorem refusalStatusWords_contains_refused :
    "REFUSED" ∈ refusalStatusWords := by
  sorry

theorem refusalStatusWords_contains_abstain :
    "ABSTAIN" ∈ refusalStatusWords := by
  sorry

theorem verdictWords_contains_exists :
    "exists" ∈ verdictWords := by
  sorry

theorem verdictWords_contains_accept :
    "accept" ∈ verdictWords := by
  sorry

theorem pfpJudgeAuditTaxonomy_schema :
    pfpJudgeAuditTaxonomy.schema = "pfp.judge-audit-taxonomy.v1" := rfl

theorem pfpJudgeAuditTaxonomy_authorityEffect :
    pfpJudgeAuditTaxonomy.authorityEffect = AuthorityEffect.none := rfl

theorem pfpJudgeAuditTaxonomy_outcomeCodes_accept :
    pfpJudgeAuditTaxonomy.outcomeCodes OutcomeCode.ACCEPT = "A" := rfl

theorem pfpJudgeAuditTaxonomy_refusalStatusWords_contains_refused :
    "REFUSED" ∈ pfpJudgeAuditTaxonomy.refusalStatusWords := by
  sorry

theorem pfpJudgeAuditTaxonomy_verdictWords_contains_exists :
    "exists" ∈ pfpJudgeAuditTaxonomy.verdictWords := by
  sorry

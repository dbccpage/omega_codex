import Std

inductive AuthorityEffect where
  | none : AuthorityEffect
  | advisory : AuthorityEffect
  | binding : AuthorityEffect
  deriving DecidableEq, Repr

structure ClaimHygieneCatalogue where
  schemaVersion : String
  metaSchema : String
  authorityEffect : AuthorityEffect
  title : String
  description : String
  forbiddenWords : List String
  deriving DecidableEq, Repr

def pfpClaimHygieneCatalogue : ClaimHygieneCatalogue := {
  schemaVersion := "pfp.demo-runners-claim-hygiene.v1"
  metaSchema := "https://json-schema.org/draft/2020-12/schema"
  authorityEffect := AuthorityEffect.none
  title := "PFP Claim Hygiene Forbidden Words"
  description := "Authoritative catalogue of promotional hype verbs and forbidden absolute claims strictly disallowed in candidate outputs."
  forbiddenWords := [
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized"
  ]
}

def isForbiddenWord (word : String) (catalogue : ClaimHygieneCatalogue := pfpClaimHygieneCatalogue) : Prop :=
  word ∈ catalogue.forbiddenWords

instance (word : String) (catalogue : ClaimHygieneCatalogue) : Decidable (isForbiddenWord word catalogue) :=
  inferInstanceAs (Decidable (word ∈ catalogue.forbiddenWords))

def containsForbiddenSubstr (candidate : String) (catalogue : ClaimHygieneCatalogue := pfpClaimHygieneCatalogue) : Prop :=
  ∃ w ∈ catalogue.forbiddenWords, Substring.contains (candidate.toSubstring) (w.toSubstring)

def violatesClaimHygiene (output : String) (catalogue : ClaimHygieneCatalogue := pfpClaimHygieneCatalogue) : Prop :=
  containsForbiddenSubstr output catalogue

def passesClaimHygiene (output : String) (catalogue : ClaimHygieneCatalogue := pfpClaimHygieneCatalogue) : Prop :=
  ¬ violatesClaimHygiene output catalogue

theorem pfp_authority_effect_is_none :
    pfpClaimHygieneCatalogue.authorityEffect = AuthorityEffect.none := by
  rfl

theorem forbidden_words_count :
    pfpClaimHygieneCatalogue.forbiddenWords.length = 14 := by
  rfl

theorem proves_is_forbidden :
    isForbiddenWord "proves" pfpClaimHygieneCatalogue := by
  decide

theorem guarantees_is_forbidden :
    isForbiddenWord "guarantees" pfpClaimHygieneCatalogue := by
  decide

theorem mathematically_verifies_is_forbidden :
    isForbiddenWord "mathematically verifies" pfpClaimHygieneCatalogue := by
  decide

theorem fundamentally_is_forbidden :
    isForbiddenWord "fundamentally" pfpClaimHygieneCatalogue := by
  decide

theorem true_intelligence_is_forbidden :
    isForbiddenWord "true intelligence" pfpClaimHygieneCatalogue := by
  decide

theorem impossible_is_forbidden :
    isForbiddenWord "impossible" pfpClaimHygieneCatalogue := by
  decide

theorem universal_is_forbidden :
    isForbiddenWord "universal" pfpClaimHygieneCatalogue := by
  decide

theorem flawless_is_forbidden :
    isForbiddenWord "flawless" pfpClaimHygieneCatalogue := by
  decide

theorem perfectly_is_forbidden :
    isForbiddenWord "perfectly" pfpClaimHygieneCatalogue := by
  decide

theorem clearly_is_forbidden :
    isForbiddenWord "clearly" pfpClaimHygieneCatalogue := by
  decide

theorem obviously_is_forbidden :
    isForbiddenWord "obviously" pfpClaimHygieneCatalogue := by
  decide

theorem simply_is_forbidden :
    isForbiddenWord "simply" pfpClaimHygieneCatalogue := by
  decide

theorem merely_is_forbidden :
    isForbiddenWord "merely" pfpClaimHygieneCatalogue := by
  decide

theorem weaponized_is_forbidden :
    isForbiddenWord "weaponized" pfpClaimHygieneCatalogue := by
  decide

theorem passes_hygiene_iff_no_forbidden_substring (output : String) :
    passesClaimHygiene output pfpClaimHygieneCatalogue ↔
      ∀ w ∈ pfpClaimHygieneCatalogue.forbiddenWords, ¬ Substring.contains (output.toSubstring) (w.toSubstring) := by
  simp [passesClaimHygiene, violatesClaimHygiene, containsForbiddenSubstr]

theorem output_with_forbidden_word_violates (output w : String)
    (hw : isForbiddenWord w pfpClaimHygieneCatalogue)
    (hcont : Substring.contains (output.toSubstring) (w.toSubstring)) :
    violatesClaimHygiene output pfpClaimHygieneCatalogue := by
  exact ⟨w, hw, hcont⟩

theorem monotonic_hygiene_under_catalogue_subset (c1 c2 : ClaimHygieneCatalogue)
    (hsub : ∀ w, w ∈ c1.forbiddenWords → w ∈ c2.forbiddenWords)
    (output : String) (hviol : violatesClaimHygiene output c1) :
    violatesClaimHygiene output c2 := by
  rcases hviol with ⟨w, hw, hcont⟩
  exact ⟨w, hsub w hw, hcont⟩

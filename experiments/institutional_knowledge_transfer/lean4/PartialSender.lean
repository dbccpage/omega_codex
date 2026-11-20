import RetentionAndRefusal
import WitnessedDifference.SequentialRetention

/-!
# One message with partial sender observations and a receiver prior

The scoped list, observations, prior and task profile are supplied. A message is
a deterministic function of the sender observation alone. The reusable decoder
may store the whole finite design table. `none` supplies the off-image fallback,
including when the case list and answer type are empty. Equalities of reports,
message symbols and target profiles are decidable in the finite construction.
The conflict relation permits a loop, which rules out every message alphabet.
A fixed-width message from a partially informed sender suffices exactly when the sender observations can be colored with the available words so that every conflict has different endpoint colors.

The conflict graph, equivalence and a curried lookup decoder already occur in
DER-11010. This interface reuses its actual `Proper` and `adequate_iff_proper`,
with the DER-11 pair-input decoder, an option fallback and a fixed-width alphabet.
-/

set_option autoImplicit false

namespace InstitutionalKnowledgeTransfer.PartialSender

open WitnessedDifference.SequentialRetention

variable {X S P A M T U : Type}

/-- One total decoder must answer on every listed case. -/
def Decodes (cases : List X) (report : X → T) (target : X → A) : Prop :=
  ∃ decoder : T → Option A, ∀ x ∈ cases, decoder (report x) = some (target x)

/-- A fixed encoder permits exact decoding precisely when its messages separate
    the endpoints of every conflict contributed by every receiver-prior fibre. -/
theorem encoder_decodes_iff_proper [DecidableEq P] [DecidableEq M] [DecidableEq A]
    (cases : List X) (see : X → S) (prior : X → P) (target : X → A) (enc : S → M) :
    Decodes cases (fun x => (prior x, enc (see x))) target ↔
      Proper cases see prior target enc := by
  refine Iff.trans ?_ (adequate_iff_proper cases see prior target enc)
  have lookup := OmegaCodex.RetentionAndRefusal.oq06_history_report_criterion_fin cases
    (fun x => (prior x, enc (see x))) (fun x => some (target x)) none
  constructor
  · intro dec x hx y hy messages priors
    exact Option.some.inj (lookup.mp dec x hx y hy (Prod.ext priors messages))
  · intro adequate
    apply lookup.mpr
    intro x hx y hy inputs
    exact congrArg some (adequate x hx y hy (congrArg Prod.snd inputs) (congrArg Prod.fst inputs))

/-- `Fin (2^b)` charges a fixed binary word of width b. Even b = 0 permits one word. -/
theorem fixed_bits_iff_coloring [DecidableEq P] [DecidableEq A]
    (cases : List X) (see : X → S) (prior : X → P) (target : X → A) (b : Nat) :
    (∃ enc : S → Fin (2 ^ b), Decodes cases (fun x => (prior x, enc (see x))) target) ↔
      ∃ color : S → Fin (2 ^ b), Proper cases see prior target color := by
  constructor
  · rintro ⟨enc, dec⟩
    exact ⟨enc, (encoder_decodes_iff_proper cases see prior target enc).mp dec⟩
  · rintro ⟨color, proper⟩
    exact ⟨color, (encoder_decodes_iff_proper cases see prior target color).mpr proper⟩

theorem conflict_loop_forbids_every_encoder [DecidableEq P] [DecidableEq M] [DecidableEq A]
    (cases : List X) (see : X → S) (prior : X → P) (target : X → A) (u : S)
    (loop : Conflict cases see prior target u u) (enc : S → M) :
    ¬ Decodes cases (fun x => (prior x, enc (see x))) target := by
  intro dec
  exact (encoder_decodes_iff_proper cases see prior target enc).mp dec u u loop rfl

/-- The two listed records give a loop even when the encoder alphabet is unbounded. -/
theorem two_unseen_cases [DecidableEq M] (enc : Unit → M) :
    ¬ Decodes [false, true] (fun _ : Bool => ((), enc ())) id := by
  apply conflict_loop_forbids_every_encoder [false, true] (fun _ => ()) (fun _ => ()) id () _ enc
  exact ⟨false, by decide, true, by decide, rfl, rfl, rfl, by decide⟩

/-- Any decoder for a deterministic downstream view also supplies one upstream. -/
theorem decodes_before_postprocessing (cases : List X) (report : X → T) (post : T → U)
    (target : X → A) (downstream : Decodes cases (post ∘ report) target) :
    Decodes cases report target := by
  obtain ⟨dec, correct⟩ := downstream
  exact ⟨dec ∘ post, correct⟩

#print axioms encoder_decodes_iff_proper
#print axioms fixed_bits_iff_coloring
#print axioms conflict_loop_forbids_every_encoder
#print axioms two_unseen_cases
#print axioms decodes_before_postprocessing

end InstitutionalKnowledgeTransfer.PartialSender

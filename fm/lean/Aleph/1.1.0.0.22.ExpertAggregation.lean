import WitnessedDifference.ProductOfExperts
import Init.Data.List.Count

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ExpertAggregation.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! A formal companion to F5's positioning statement: the two source decision
helpers on declared finite data, not normalized PoE distribution ranking or
an empirical dominance claim. Floating verdicts are an executable boundary. -/
namespace WitnessedDifference.ExpertAggregation
open Lean.Grind Std ConstructiveOrderedField ProductOfExperts
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

def hard (xs : List (Bool×R)) : Bool := xs.all Prod.fst
def totalWeight (xs : List (Bool×R)) : R := total (xs.map Prod.snd)
def acceptedMass (xs : List (Bool×R)) : R :=
  total (xs.map (fun p => if p.1 then p.2 else 0))
def score (xs : List (Bool×R)) : R := acceptedMass xs / totalWeight xs
def vote (theta : R) (xs : List (Bool×R)) : Bool :=
  if 0<totalWeight xs then decide (theta≤score xs) else false
def Admitted (xs : List (Bool×R)) : Prop :=
  (∀ p, p∈xs → 0≤p.2) ∧ 0<totalWeight xs

theorem hard_empty : hard ([] : List (Bool×R))=true := rfl

theorem hard_iff_all (xs : List (Bool×R)) :
    hard xs=true ↔ ∀ p, p∈xs → p.1=true := List.all_eq_true

theorem hard_refusal (xs : List (Bool×R)) (p : Bool×R) (hp : p∈xs)
    (hf : p.1=false) : hard xs=false := by
  cases hh : hard xs with
  | false => rfl
  | true =>
    have he := (hard_iff_all xs).mp hh p hp
    rw [hf] at he
    cases he

theorem accepted_mass_nonnegative (xs : List (Bool×R))
    (h : ∀ p, p∈xs → 0≤p.2) : 0≤acceptedMass xs := by
  apply total_nonnegative
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  cases hb : p.1
  · exact le_refl 0
  · exact h p hp

theorem accepted_mass_le_total (xs : List (Bool×R))
    (h : ∀ p, p∈xs → 0≤p.2) : acceptedMass xs≤totalWeight xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons p ps ih =>
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    change (if p.1 then p.2 else 0)+acceptedMass ps ≤ p.2+totalWeight ps
    cases hb : p.1
    · exact OrderedAdd.add_le_add (h p (by simp)) ht
    · exact OrderedAdd.add_le_add (le_refl p.2) ht

theorem score_nonnegative (xs : List (Bool×R)) (h : Admitted xs) : 0≤score xs := by
  unfold score
  rw [Field.div_eq_mul_inv]
  exact mul_nonneg (accepted_mass_nonnegative xs h.1) (Preorder.le_of_lt (inv_pos h.2))

theorem score_le_one (xs : List (Bool×R)) (h : Admitted xs) : score xs≤1 := by
  have he := mul_le_right (accepted_mass_le_total xs h.1) (Preorder.le_of_lt (inv_pos h.2))
  rw [Field.mul_inv_cancel (Preorder.ne_of_gt h.2)] at he
  simpa only [score,Field.div_eq_mul_inv] using he

theorem all_accept_mass (xs : List (Bool×R)) (h : hard xs=true) :
    acceptedMass xs=totalWeight xs := by
  unfold acceptedMass totalWeight
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [(hard_iff_all xs).mp h p hp]
  rfl

theorem all_accept_score (xs : List (Bool×R)) (h : Admitted xs) (hh : hard xs=true) :
    score xs=1 := by
  unfold score
  rw [all_accept_mass xs hh,Field.div_eq_mul_inv,Field.mul_inv_cancel (Preorder.ne_of_gt h.2)]

theorem hard_accept_implies_vote (xs : List (Bool×R)) (h : Admitted xs)
    (theta : R) (ht : theta≤1) (hh : hard xs=true) : vote theta xs=true := by
  unfold vote
  rw [if_pos h.2,all_accept_score xs h hh]
  exact decide_eq_true ht

theorem zero_threshold_accepts_supported (xs : List (Bool×R)) (h : Admitted xs) :
    vote 0 xs=true := by
  unfold vote
  rw [if_pos h.2]
  exact decide_eq_true (score_nonnegative xs h)

def scale (k : R) (xs : List (Bool×R)) : List (Bool×R) :=
  xs.map (fun p => (p.1,k*p.2))

theorem total_weight_scaled (k : R) (xs : List (Bool×R)) :
    totalWeight (scale k xs)=k*totalWeight xs := by
  unfold totalWeight scale
  simpa only [List.map_map,Function.comp_def] using total_scaled (xs.map Prod.snd) k

theorem accepted_mass_scaled (k : R) (xs : List (Bool×R)) :
    acceptedMass (scale k xs)=k*acceptedMass xs := by
  unfold acceptedMass scale
  rw [← total_scaled]
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro p _
  cases p.1 <;> simp [Semiring.mul_zero]

theorem score_scaled (k : R) (xs : List (Bool×R)) (hk : 0<k) (h : Admitted xs) :
    score (scale k xs)=score xs := by
  unfold score
  rw [total_weight_scaled,accepted_mass_scaled]
  exact scaled_ratio k (acceptedMass xs) (totalWeight xs) hk h.2

def falseAccept {X : Type} (truth predicted : X→Bool) (xs : List X) : Nat :=
  xs.countP (fun x => predicted x && !truth x)
def falseReject {X : Type} (truth predicted : X→Bool) (xs : List X) : Nat :=
  xs.countP (fun x => truth x && !predicted x)
def errors {X : Type} (truth predicted : X→Bool) (xs : List X) : Nat :=
  falseAccept truth predicted xs + falseReject truth predicted xs

theorem false_accept_monotone {X : Type} (truth f g : X→Bool) (xs : List X)
    (h : ∀ x, x∈xs → f x=true → g x=true) :
    falseAccept truth f xs≤falseAccept truth g xs := by
  apply List.countP_mono_left
  intro x hx ht
  simp only [Bool.and_eq_true] at ht ⊢
  exact ⟨h x hx ht.1,ht.2⟩

theorem false_reject_antitone {X : Type} (truth f g : X→Bool) (xs : List X)
    (h : ∀ x, x∈xs → f x=true → g x=true) :
    falseReject truth g xs≤falseReject truth f xs := by
  apply List.countP_mono_left
  intro x hx ht
  simp only [Bool.and_eq_true] at ht ⊢
  obtain ⟨ht,hg⟩ := ht
  refine ⟨ht,?_⟩
  cases hf : f x with
  | false => rfl
  | true =>
    have he := h x hx hf
    simp only [he,Bool.not_true,Bool.false_eq_true] at hg

theorem expert_false_accept_bound {X : Type} (truth : X→Bool)
    (reports : X→List (Bool×R)) (xs : List X) (theta : R) (ht : theta≤1)
    (ha : ∀ x, x∈xs → Admitted (reports x)) :
    falseAccept truth (fun x => hard (reports x)) xs ≤
      falseAccept truth (fun x => vote theta (reports x)) xs := by
  exact false_accept_monotone truth _ _ xs (fun x hx => hard_accept_implies_vote _ (ha x hx) theta ht)

theorem expert_false_reject_bound {X : Type} (truth : X→Bool)
    (reports : X→List (Bool×R)) (xs : List X) (theta : R) (ht : theta≤1)
    (ha : ∀ x, x∈xs → Admitted (reports x)) :
    falseReject truth (fun x => vote theta (reports x)) xs ≤
      falseReject truth (fun x => hard (reports x)) xs := by
  exact false_reject_antitone truth _ _ xs (fun x hx => hard_accept_implies_vote _ (ha x hx) theta ht)

open FiniteHermitianization ConstructiveRationalHost
def sourceAsymmetric : List (Bool×Q) := [(true,4/5),(false,1/10),(false,1/10)]

theorem source_asymmetric_disagreement :
    hard sourceAsymmetric=false ∧ vote (1/2) sourceAsymmetric=true := by decide

theorem negative_truth_prefers_hard :
    errors (fun _ : Unit => false) (fun _ => hard sourceAsymmetric) [()] <
      errors (fun _ : Unit => false) (fun _ => vote (1/2) sourceAsymmetric) [()] := by decide

theorem positive_truth_prefers_vote :
    errors (fun _ : Unit => true) (fun _ => vote (1/2) sourceAsymmetric) [()] <
      errors (fun _ : Unit => true) (fun _ => hard sourceAsymmetric) [()] := by decide

theorem zero_weights_break_acceptance_inclusion :
    hard ([(true,0)] : List (Bool×Q))=true ∧
      vote (0:Q) [(true,0)]=false := by decide

theorem threshold_above_one_breaks_acceptance_inclusion :
    hard ([(true,1)] : List (Bool×Q))=true ∧
      vote (2:Q) [(true,1)]=false := by decide

theorem zero_weight_refusal_is_ignored_by_vote :
    hard ([(true,1),(false,0)] : List (Bool×Q))=false ∧
      vote (1:Q) [(true,1),(false,0)]=true := by decide

end WitnessedDifference.ExpertAggregation

import Gln.ArtinConjecture.SolubleLayers.Algebra.Analysis.Ultrapower
namespace ArtinSoluble.T
open Filter Ultra
variable (F : Type) [NormedField F] [IsUltrametricDist F]
noncomputable def Ball : ValuationSubring F := (NormedField.valuation (K := F)).valuationSubring
variable {F}
lemma mem_ball {x : F} : x ∈ Ball F ↔ ‖x‖ ≤ 1 := Iff.rfl
lemma Ball.norm_le (x : Ball F) : ‖(x : F)‖ ≤ 1 := x.2
lemma Ball.dvd_iff {x y : Ball F} : x ∣ y ↔ ‖(y : F)‖ ≤ ‖(x : F)‖ :=
  (Valuation.valuationSubring.integers (NormedField.valuation (K := F))).dvd_iff_le
lemma Ball.isUnit_iff {x : Ball F} : IsUnit x ↔ ‖(x : F)‖ = 1 := by
  rw [isUnit_iff_dvd_one, Ball.dvd_iff, le_antisymm_iff]; simp [Ball.norm_le x]
lemma Ball.mem_max {x : Ball F} : x ∈ IsLocalRing.maximalIdeal _ ↔ ‖(x : F)‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ball.isUnit_iff, (Ball.norm_le x).lt_iff_ne]
lemma Ball.exists_lim (a : ℕ → Ball F) : ∃ z : Ball (Ultra F), HasLim (fun m => (a m : F)) z :=
  have h := Eventually.of_forall (f := (hyperfilter ℕ).1) fun m => Ball.norm_le (a m)
  let ⟨z, hz⟩ := exists_hasLim h
  ⟨⟨z, mem_ball.2 (hz.norm_le h)⟩, hz⟩
noncomputable def Ball.lim : (ℕ → Ball F) →+* Ball (Ultra F) :=
  have H := fun a : ℕ → Ball F => (Ball.exists_lim a).choose_spec
  { toFun a := (Ball.exists_lim a).choose
    map_one' := Subtype.ext ((H 1).unique .one)
    map_zero' := Subtype.ext ((H 0).unique .zero)
    map_mul' a b := Subtype.ext ((H (a * b)).unique ((H a).mul (H b)))
    map_add' a b := Subtype.ext ((H (a + b)).unique ((H a).add (H b))) }
lemma Ball.hasLim (a : ℕ → Ball F) : HasLim (fun m => (a m : F)) (Ball.lim a) := (Ball.exists_lim a).choose_spec
end ArtinSoluble.T

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Instances

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
open UniformSpace

structure isMulUltrametricNorm {R : Type} [CommRing R] (ν : R → ℝ) : Prop where
  mul : ∀ f g, ν (f * g) = ν f * ν g
  add : ∀ f g, ν (f + g) ≤ max (ν f) (ν g)
  nn : ∀ f, 0 ≤ ν f
  zero : ∀ f, ν f = 0 ↔ f = 0

variable {R : Type} [CommRing R] {ν : R → ℝ}

lemma mulUltrametricNorm_one [Nontrivial R] (h : isMulUltrametricNorm ν) : ν 1 = 1 := by
  have h1 : ν 1 = ν 1 * ν 1 := by rw [← h.mul, one_mul]
  have h2 : ν 1 ≠ 0 := fun e => one_ne_zero ((h.zero 1).1 e)
  have := mul_left_cancel₀ h2 (h1.symm.trans (mul_one (ν 1)).symm)
  exact this

lemma noZeroDivisors_of_mulUltrametricNorm (h : isMulUltrametricNorm ν) : NoZeroDivisors R := by
  refine ⟨fun {a b} hab => ?_⟩
  have : ν a * ν b = 0 := by rw [← h.mul, hab]; exact (h.zero 0).2 rfl
  rcases mul_eq_zero.1 this with e | e
  · exact Or.inl ((h.zero a).1 e)
  · exact Or.inr ((h.zero b).1 e)

noncomputable def ultrametricNormValuation [Nontrivial R] (h : isMulUltrametricNorm ν) : Valuation R NNReal where
  toFun f := ⟨ν f, h.nn f⟩
  map_zero' := by ext; exact (h.zero 0).2 rfl
  map_one' := by ext; exact mulUltrametricNorm_one h
  map_mul' f g := by ext; exact h.mul f g
  map_add_le_max' f g := by
    change (⟨ν (f + g), h.nn _⟩ : NNReal) ≤ max (⟨ν f, h.nn f⟩ : NNReal) ⟨ν g, h.nn g⟩
    rcases le_max_iff.1 (h.add f g) with e | e
    · exact le_max_of_le_left (NNReal.coe_le_coe.1 e)
    · exact le_max_of_le_right (NNReal.coe_le_coe.1 e)

lemma ultrametricNormValuation_apply [Nontrivial R] (h : isMulUltrametricNorm ν) (f : R) : (ultrametricNormValuation h f : ℝ) = ν f := rfl

lemma nonZeroDivisors_le_supp_primeCompl₂ [Nontrivial R] (h : isMulUltrametricNorm ν) : nonZeroDivisors R ≤ (ultrametricNormValuation h).supp.primeCompl := by
  intro x hx
  rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff]
  intro e
  have : ν x = 0 := by rw [← ultrametricNormValuation_apply h, e]; rfl
  exact nonZeroDivisors.ne_zero hx ((h.zero x).1 this)

noncomputable def fractionRingValuation [Nontrivial R] (h : isMulUltrametricNorm ν) : Valuation (FractionRing R) NNReal :=
  (ultrametricNormValuation h).extendToLocalization (nonZeroDivisors_le_supp_primeCompl₂ h) (FractionRing R)

lemma fractionRingValuation_algebraMap [Nontrivial R] (h : isMulUltrametricNorm ν) (f : R) :
    (fractionRingValuation h (algebraMap R (FractionRing R) f) : ℝ) = ν f := by
  unfold fractionRingValuation; rw [Valuation.extendToLocalization_apply_map_apply]; rfl

noncomputable def fractionRingAbsoluteValue₂ [Nontrivial R] (h : isMulUltrametricNorm ν) : AbsoluteValue (FractionRing R) ℝ where
  toFun x := (fractionRingValuation h x : ℝ)
  map_mul' x y := by simp [map_mul]
  nonneg' x := (fractionRingValuation h x).2
  eq_zero' x := by
    have := noZeroDivisors_of_mulUltrametricNorm h; have : IsDomain R := NoZeroDivisors.to_isDomain R
    simp
  add_le' x y := le_trans (NNReal.coe_le_coe.2 ((fractionRingValuation h).map_add x y))
    (by rw [NNReal.coe_max]; exact max_le_add_of_nonneg (fractionRingValuation h x).2 (fractionRingValuation h y).2)

lemma fractionRingAbsoluteValue_apply [Nontrivial R] (h : isMulUltrametricNorm ν) (x : FractionRing R) : fractionRingAbsoluteValue₂ h x = (fractionRingValuation h x : ℝ) := rfl

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.De

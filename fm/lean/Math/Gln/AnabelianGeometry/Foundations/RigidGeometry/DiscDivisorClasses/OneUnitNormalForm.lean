import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.RationalInverse
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.OneUnits
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ProductOfFunction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
namespace CoefficientFieldDescent
variable {l : ℕ} [Fact l.Prime]
theorem exists_field_ge_of_isAlgebraic (k : FinitePadicSubfield l) (s : Finset ℂ_[l]) (hs : ∀ x ∈ s, IsAlgebraic ℚ_[l] x) :
    ∃ k'' : FinitePadicSubfield l, k.1 ≤ k''.1 ∧ ∀ x ∈ s, x ∈ k''.1 := by
  have : FiniteDimensional ℚ_[l] k.1 := k.2
  have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (s : Set ℂ_[l])) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hs x hx).isIntegral
  refine ⟨⟨k.1 ⊔ IntermediateField.adjoin ℚ_[l] (s : Set ℂ_[l]), inferInstance⟩, le_sup_left, fun x hx => ?_⟩
  exact (le_sup_right : IntermediateField.adjoin ℚ_[l] (s : Set ℂ_[l]) ≤ _) (IntermediateField.subset_adjoin _ _ hx)
theorem integerSubring_mem_baseFieldSubring_of_le (k k'' : FinitePadicSubfield l) (h : k.1 ≤ k''.1) (o : IntegerSubring₃ k) : (o : ℂ_[l]) ∈ BaseFieldSubring k'' := by
  have : IntegerSubring₃ k ≤ k''.1.toSubfield.toSubring := by
    apply Subring.closure_le.2
    intro c hc
    exact h hc.1
  exact this o.2
variable {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D ℂ_[l] K)
  (T : Subring ℂ_[l]) (hT : IsClosed (T : Set ℂ_[l]))
theorem ptT (j : Fin (r + 1)) (z : ℂ_[l]) (hz : z ∈ T) : C.pt j z ∈ CoeffSubringSeries C T hT := by
  rw [mem_coeffSubringSeries, OneUnitCoefficients.coeff_pt]
  intro j' i
  apply T.sub_mem
  · split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  · by_cases h1 : j' = j
    · subst h1
      by_cases h2 : i = -1
      · subst h2; simpa using hz
      · simp [h2, T.zero_mem]
    · simp [h1, T.zero_mem]
theorem exists_oneUnit_factors_coeff_mem (hι : ∀ o, C.ι o ∈ T) (hN : N1) (w : K) (hw : w ∈ CoeffSubringSeries C T hT) (hw1 : U1 w) (x y : K) (hxA : x ∈ C.A) (hyB : y ∈ C.B)
    (hx1 : U1 x) (hy1 : U1 y) (he : w = x * y) :
    ∃ x' y', x' ∈ CoeffSubringSeries C T hT ∧ y' ∈ CoeffSubringSeries C T hT ∧ x' ∈ C.A ∧ y' ∈ C.B ∧ U1 x' ∧ U1 y' ∧ w = x' * y' := by
  let CT := CoeffSubringSplitting C T hT hι
  let wT : CoeffSubringSeries C T hT := ⟨w, hw⟩
  have hwT : U1 wT := hw1
  have hG : CT.cl wT ∈ CT.G ‖w - 1‖ := AddSubgroup.subset_closure ⟨wT, ⟨hwT, le_rfl⟩, rfl⟩
  obtain ⟨z, hzh, hz1, -, hzc⟩ := (((hN _ CT).2.2 ‖w - 1‖ (norm_nonneg _)).1 _).1 hG
  have hzu : U1 (1 + z) := by unfold U1; rw [add_sub_cancel_left]; exact hz1
  obtain ⟨x1, hx1A, y1, hy1B, hx11, hy11, hwe⟩ :=
    (((hN _ CT).2.1 wT (1 + z) (OneUnitPointFactor.u1unit CT _ hwT) (OneUnitPointFactor.u1unit CT _ hzu)).2).1 hzc
  obtain ⟨vx, -, hvx, hvxA, -⟩ := (hN K C.toCe).1 x1.1 hx11
  obtain ⟨vy, -, hvy, -, hvyB⟩ := (hN K C.toCe).1 y1.1 hy11
  have hvxu : U1 vx := by
    have := OneUnitCoefficients.isOneUnit_inv C.toCe (OneUnitPointFactor.u1unit C.toCe _ hx11).unit (by rw [IsUnit.unit_spec]; exact hx11)
    rwa [Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact hvx)] at this
  have hvyu : U1 vy := by
    have := OneUnitCoefficients.isOneUnit_inv C.toCe (OneUnitPointFactor.u1unit C.toCe _ hy11).unit (by rw [IsUnit.unit_spec]; exact hy11)
    rwa [Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact hvy)] at this
  have hwK : w = (1 + z.1) * x1.1 * y1.1 := congrArg Subtype.val hwe
  have h1z : (1 + z.1) = 1 * (x * vx) * (y * vy) := by
    calc 1 + z.1 = (1 + z.1) * (x1.1 * vx) * (y1.1 * vy) := by rw [hvx, hvy]; ring
    _ = ((1 + z.1) * x1.1 * y1.1) * vx * vy := by ring
    _ = 1 * (x * vx) * (y * vy) := by rw [← hwK, he]; ring
  have hzK : C.h z.1 = z.1 := congrArg Subtype.val hzh
  have hzK1 : ‖z.1‖ < 1 := hz1
  have hzuK : U1 (1 + z.1) := hzu
  have hcl : C.toCe.cl (1 + z.1) = C.toCe.cl 1 :=
    (((hN K C.toCe).2.1 _ _ (OneUnitPointFactor.u1unit C.toCe _ hzuK) isUnit_one).2).2
      ⟨_, C.A.mul_mem hxA (hvxA hx1A), _, C.B.mul_mem hyB (hvyB hy1B), OneUnitCoefficients.isOneUnit_mul C.toCe hx1 hvxu,
        OneUnitCoefficients.isOneUnit_mul C.toCe hy1 hvyu, h1z⟩
  have h0 := ((((hN K C.toCe).2.2 0 le_rfl).2 z.1 0 hzK (map_zero _) hzK1 (by simp)).1)
    (by rw [add_zero, hcl, sub_self]; exact AddSubgroup.zero_mem _)
  rw [sub_zero] at h0
  have hz0 : z.1 = 0 := norm_le_zero_iff.1 h0
  refine ⟨x1.1, y1.1, x1.2, y1.2, hx1A, hy1B, hx11, hy11, ?_⟩
  rw [hwK, hz0, add_zero, one_mul]
theorem KTz (hι : ∀ o, C.ι o ∈ T) (hN : N1) (u : K) (hu : u ∈ CoeffSubringSeries C T hT) (hu1 : U1 u) :
    ∃ z x y, z ∈ CoeffSubringSeries C T hT ∧ C.h z = z ∧ ‖z‖ < 1 ∧ x ∈ C.A ∧ y ∈ C.B ∧ U1 x ∧ U1 y ∧ u = (1 + z) * x * y := by
  let CT := CoeffSubringSplitting C T hT hι
  let uT : CoeffSubringSeries C T hT := ⟨u, hu⟩
  have huT : U1 uT := hu1
  have hG : CT.cl uT ∈ CT.G ‖u - 1‖ := AddSubgroup.subset_closure ⟨uT, ⟨huT, le_rfl⟩, rfl⟩
  obtain ⟨z, hzh, hz1, -, hzc⟩ := (((hN _ CT).2.2 ‖u - 1‖ (norm_nonneg _)).1 _).1 hG
  have hzu : U1 (1 + z) := by unfold U1; rw [add_sub_cancel_left]; exact hz1
  obtain ⟨x1, hx1A, y1, hy1B, hx11, hy11, hwe⟩ :=
    (((hN _ CT).2.1 uT (1 + z) (OneUnitPointFactor.u1unit CT _ huT) (OneUnitPointFactor.u1unit CT _ hzu)).2).1 hzc
  exact ⟨z.1, x1.1, y1.1, z.2, congrArg Subtype.val hzh, hz1, hx1A, hy1B, hx11, hy11, congrArg Subtype.val hwe⟩
end CoefficientFieldDescent
end PadicSections.G.LocalCurveModels

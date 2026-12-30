import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.RationalUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.NormDivisor
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.H Polynomial

variable {k Fb : Type} [Field k] [Field Fb] [Algebra k Fb]

open Classical in
theorem sum_single_one_apply_eq_ite {tb : Fb} {g : ℕ} (W : Fin g → HPlace k Fb) (ta : Fin g → k)
    (hta : Function.Injective ta) (hW : ∀ i, IsUnif (W i) (tb - algebraMap k Fb (ta i)))
    (i : Fin g) (Q : HPlace k Fb) (hQ : Q.1.valuation (tb - algebraMap k Fb (ta i)) < 1) :
    (∑ j, Finsupp.single (W j) (1 : ℤ)) Q = if W i = Q then 1 else 0 := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Finsupp.single_apply]
  · intro j _ hj
    rw [Finsupp.single_apply, if_neg]
    intro hjQ
    apply hj
    apply hta
    subst hjQ
    exact eq_of_valuation_sub_algebraMap_lt_one₄ (W j) (hW j).1 hQ
  · simp

theorem rootMultiplicity_norm_eq [IsAlgClosed k] (hF : IsFunField k Fb) {tb : Fb} (htb : Transcendental k tb)
    [FiniteDimensional (IntermediateField.adjoin k ({tb} : Set Fb)) Fb]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({tb} : Set Fb)) Fb]
    {n g : ℕ} (W : Fin g → HPlace k Fb) (ta : Fin g → k) (Gb : HDiv k Fb) (f0 : Fb)
    (hta : Function.Injective ta) (hW : ∀ i, IsUnif (W i) (tb - algebraMap k Fb (ta i)))
    (hG : ∀ i (V : HPlace k Fb), V.1.valuation (tb - algebraMap k Fb (ta i)) < 1 → Gb V = 0)
    (hdiv : IsDivOf k Fb f0 (n • ∑ i, Finsupp.single (W i) (1 : ℤ) - Gb)) (hf0 : f0 ≠ 0)
    (p0 : k[X])
    (hp0 : aeval tb p0 = ((Algebra.norm (IntermediateField.adjoin k ({tb} : Set Fb)) f0 : _) : Fb))
    (i : Fin g) : p0 ≠ 0 ∧ rootMultiplicity (ta i) p0 = n := by
  classical
  set L := IntermediateField.adjoin k ({tb} : Set Fb)
  set D : HDiv k Fb := n • ∑ i, Finsupp.single (W i) (1 : ℤ) - Gb
  have hp00 : p0 ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm] at hp0
    have h1 : Algebra.norm L f0 = 0 := by exact_mod_cast hp0
    exact hf0 ((Algebra.norm_eq_zero_iff (R := L)).1 h1)
  refine ⟨hp00, ?_⟩
  set P := LNormA_res (F' := L) (W i)
  set t' : L := ⟨tb - algebraMap k Fb (ta i), sub_algebraMap_mem_adjoin tb (ta i)⟩
  have hu : IsUnif P t' := isUnif_restrict_place_sub_algebraMap htb (W i) (hW i).1
  let _ : Algebra P.1 Fb := ((algebraMap L Fb).comp (algebraMap P.1 L)).toAlgebra
  have : IsScalarTower P.1 L Fb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := place_isDiscreteValuationRing₂ (PadicSections.Y.isFunField_adjoin_transcendental₃ hF htb) P
  have hN := valuation_norm_eq_pow_divisor_norm P hF hu f0 hf0 D hdiv
  have hm : DivisorRestrictionPushforward (F' := L) D P = n := by
    rw [divisor_norm_apply P D, Finset.sum_eq_single (W i)]
    · simp only [D, Finsupp.sub_apply, Finsupp.smul_apply,
        sum_single_one_apply_eq_ite W ta hta hW i (W i) (hW i).1, hG i (W i) (hW i).1]
      simp
    · intro Q hQ hQW
      have hQ' := (Finset.mem_filter.1 hQ).2
      have hlt := valuation_sub_lt_one_of_restrict_place_eq htb Q (W i) (hW i).1 hQ'
      simp only [D, Finsupp.sub_apply, Finsupp.smul_apply, sum_single_one_apply_eq_ite W ta hta hW i Q hlt,
        hG i Q hlt]
      simp [Ne.symm hQW]
    · intro hn
      have : W i ∉ D.support := fun h => hn (Finset.mem_filter.2 ⟨h, rfl⟩)
      exact Finsupp.notMem_support_iff.1 this
  rw [hm, ← map_zpow₀] at hN
  have e := PadicSections.Y.valuation_isEquiv_comap_of_eq_comap P.1 (W i).1 rfl
  have hW' := (e.eq_iff).1 hN
  simp only [Valuation.comap_apply, map_zpow₀] at hW'
  change (W i).1.valuation ((Algebra.norm L f0 : L) : Fb) =
    (W i).1.valuation (tb - algebraMap k Fb (ta i)) ^ (n : ℤ) at hW'
  rw [← hp0, valuation_aeval_eq_pow_rootMultiplicity (W i) tb (ta i) (hW i).1 p0 hp00, ← zpow_natCast] at hW'
  have h0 := valuation_sub_algebraMap_pos (W i) htb (a := ta i)
  exact_mod_cast zpow_right_injective₀ h0 (ne_of_lt (hW i).1) hW'

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.Linearity
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isUnif_push_apply (s : ConstantPreservingAut₃ k F) {V : HPlace k F} {t : F} (ht : IsUnif V t) :
    IsUnif (HPlace.push s V) (s.σ t) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rw [← map_one (HPlace.push s V).1.valuation, HPlace.push_lt_iff]; simpa using ht.1
  · rw [← map_one (HPlace.push s V).1.valuation, HPlace.push_lt_iff] at hb
    rw [HPlace.push_le_iff]
    simpa using ht.2 _ (by simpa using hb)

theorem valuation_mul_symm_pow_le_unif_zpow (s : ConstantPreservingAut₃ k F) {V : HPlace k F} {t f H : F} (ht : IsUnif V t) (n m : ℤ)
    (hf : (HPlace.push s V).1.valuation f ≤ (HPlace.push s V).1.valuation (s.σ t) ^ n)
    (hH : V.1.valuation H ≤ V.1.valuation t ^ m) (Q : ℕ) :
    V.1.valuation (H * (s.σ.symm f) ^ Q) ≤ V.1.valuation t ^ (m + (Q : ℤ) * n) := by
  have h0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have h1 : V.1.valuation (s.σ.symm f) ≤ V.1.valuation t ^ n := by
    rw [← map_zpow₀] at hf
    have := (HPlace.push_le_iff s V f ((s.σ t) ^ n)).1 hf
    rwa [map_zpow₀, RingEquiv.symm_apply_apply, map_zpow₀] at this
  rw [map_mul, map_pow, zpow_add₀ h0, mul_comm (Q : ℤ) n, zpow_mul, zpow_natCast]
  exact mul_le_mul' hH (pow_le_pow_left₀ zero_le h1 Q)

theorem frobenius_twist_maps_level : FrobeniusRaisesLevel := by
  intro k F _ _ _ _ p a s C hS S D H hA j f hf
  obtain ⟨hadd, hsmul⟩ := frobeniusOperatorLinear_holds k F p a s C hS H
  have hCst := hS.2.2.2.2.2.2.2.2
  obtain ⟨_, _, _, hSst, hDst, hHL, _⟩ := hA
  have hHi := mem_LSp_iff_inL.1 hHL
  have hQ : 1 ≤ p ^ a := Nat.one_le_pow _ _ hS.1.pos
  let L : F →ₗ[k] F :=
    { toFun := grdFr s (p ^ a) H
      map_add' := hadd
      map_smul' := hsmul }
  have hexp : ∀ V : HPlace k F,
      -((((p ^ a - 1 : ℕ) : ℤ) • D - S) V) + ((p ^ a : ℕ) : ℤ) * (-(-(D + (j : ℤ) • S)) (HPlace.push s V))
        = -(-(D + ((p ^ a * j + 1 : ℕ) : ℤ) • S)) V := by
    intro V
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg, Finsupp.coe_add, Pi.add_apply,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hSst, hDst]
    push_cast [hQ]
    ring
  have key : ∀ (V : HPlace k F) (t g : F), IsUnif V t →
      (HPlace.push s V).1.valuation g ≤
        (HPlace.push s V).1.valuation (s.σ t) ^ (-(-(D + (j : ℤ) • S)) (HPlace.push s V)) →
      V.1.valuation (grdFr s (p ^ a) H g) ≤ V.1.valuation t ^ (-(-(D + ((p ^ a * j + 1 : ℕ) : ℤ) • S)) V) := by
    intro V t g ht hg
    rw [← hexp V]
    unfold grdFr
    exact valuation_mul_symm_pow_le_unif_zpow s ht _ _ hg (hHi V t ht) (p ^ a)
  have hX : Submodule.span k {g | GrdInOff C (-(D + (j : ℤ) • S)) g} ≤
      (Submodule.span k {g | GrdInOff C (-(D + ((p ^ a * j + 1 : ℕ) : ℤ) • S)) g}).comap L := by
    refine Submodule.span_le.2 fun g hg => Submodule.subset_span ?_
    intro V t hV ht
    exact key V t g ht (hg _ _ (by rw [hCst]; exact hV) (isUnif_push_apply s ht))
  have hY : Submodule.span k {g | GrdInOn C (-(D + (j : ℤ) • S)) g} ≤
      (Submodule.span k {g | GrdInOn C (-(D + ((p ^ a * j + 1 : ℕ) : ℤ) • S)) g}).comap L := by
    refine Submodule.span_le.2 fun g hg => Submodule.subset_span ?_
    intro V t hV ht
    exact key V t g ht (hg _ _ (by rw [hCst]; exact hV) (isUnif_push_apply s ht))
  have hle : riemannRochAddLocalSubmodule k C (-(D + (j : ℤ) • S)) ≤
      (riemannRochAddLocalSubmodule k C (-(D + ((p ^ a * j + 1 : ℕ) : ℤ) • S))).comap L := by
    unfold riemannRochAddLocalSubmodule
    refine sup_le (hX.trans (Submodule.comap_mono le_sup_left)) (hY.trans (Submodule.comap_mono le_sup_right))
  exact hle hf

end G
end PadicSections

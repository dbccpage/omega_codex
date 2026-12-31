import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitDeterminant.Statements
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.Linearity
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.OrbitAdmissible
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.OrbitInduction
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Dimension
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.MatrixRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem coe_reverse_X_pow_sub_C {k : Type} [Field k] (n : ℕ) (c : k) :
    (((Polynomial.X ^ n - Polynomial.C c : Polynomial k).reverse : Polynomial k) : PowerSeries k) =
      1 - PowerSeries.C c * PowerSeries.X ^ n := by
  have hd : (Polynomial.X ^ n - Polynomial.C c : Polynomial k).natDegree = n :=
    Polynomial.natDegree_X_pow_sub_C
  rw [Polynomial.reverse, hd, Polynomial.reflect_sub, Polynomial.reflect_C]
  rw [show (Polynomial.X ^ n : Polynomial k) = Polynomial.C 1 * Polynomial.X ^ n by simp,
    Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le le_rfl]
  simp

theorem riemannRochAddLocalSubmodule_neg_add_le {k F : Type} [Field k] [Field F] [Algebra k F] (C : Set (HPlace k F))
    (D Y : HDiv k F) (hY : 0 ≤ Y) : riemannRochAddLocalSubmodule k C (-(D + Y)) ≤ riemannRochAddLocalSubmodule k C (-D) := by
  have hz : ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ f : F,
      V.1.valuation f ≤ V.1.valuation t ^ (-((-(D + Y)) V)) →
      V.1.valuation f ≤ V.1.valuation t ^ (-((-D) V)) := by
    intro V t ht f hf
    refine hf.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le ?_)
    have := hY V
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    simp only [Finsupp.neg_apply, Finsupp.add_apply, neg_neg]
    omega
  refine sup_le_sup (Submodule.span_mono fun f hf => ?_) (Submodule.span_mono fun f hf => ?_)
  · exact fun V t hV ht => hz V t ht f (hf V t hV ht)
  · exact fun V t hV ht => hz V t ht f (hf V t hV ht)

theorem grdDet2_eq_charpoly_reverse {k F : Type} [Field k] [Field F] [Algebra k F] (C : Set (HPlace k F))
    (D : HDiv k F) (op : F → F) [FiniteDimensional k (DualCohomologyQuotient k C D)]
    (A : DualCohomologyQuotient k C D →ₗ[k] DualCohomologyQuotient k C D)
    (hA : ∀ f : F, A (Submodule.Quotient.mk f) = Submodule.Quotient.mk (op f)) :
    grdDet2 C D op = ((LinearMap.charpoly A).reverse : PowerSeries k) := by
  have hex : FiniteDimensional k (DualCohomologyQuotient k C D) ∧ ∃ A : DualCohomologyQuotient k C D →ₗ[k] DualCohomologyQuotient k C D,
      ∀ f : F, A (Submodule.Quotient.mk f) = Submodule.Quotient.mk (op f) := ⟨inferInstance, A, hA⟩
  unfold grdDet2
  rw [dif_pos hex]
  have hAe : hex.2.choose = A := by
    apply LinearMap.ext
    intro ξ
    induction ξ using Submodule.Quotient.induction_on with
    | _ f => rw [hex.2.choose_spec f, hA f]
  rw [hAe]

theorem detAddOrbit_of_kernel (hK : FrobeniusOperatorPreservesLevel) (hKer : OrbitKernelInducedMap) :
    DeterminantAddOrbit := by
  intro k F _ _ _ _ p a s C hS S D H hA hD P n horb
  obtain ⟨g, hg⟩ := exists_nat_isGenus (ka := k) (K := F) hS.2.2.2.1
  obtain ⟨hA', hdeg'⟩ := addOrbitAdmissible_holds k F p a s C hS S D H hA P n horb
  have hD' : 0 < (D + grdOrb s P n).deg := by rw [hdeg']; omega
  have fd1 : FiniteDimensional k (DualCohomologyQuotient k C D) :=
    (dualCohomologyDimension_holds k F hS.2.2.2.1 g hg C hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1 D hD).1
  have fd2 : FiniteDimensional k (DualCohomologyQuotient k C (D + grdOrb s P n)) :=
    (dualCohomologyDimension_holds k F hS.2.2.2.1 g hg C hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1 _ hD').1
  obtain ⟨hadd, hsmul⟩ := frobeniusOperatorLinear_holds k F p a s C hS H
  let L : F →ₗ[k] F :=
    { toFun := grdFr s (p ^ a) H
      map_add' := hadd
      map_smul' := hsmul }
  have hle1 : riemannRochAddLocalSubmodule k C (-D) ≤ (riemannRochAddLocalSubmodule k C (-D)).comap L :=
    fun f hf => hK k F p a s C hS S D H hA f hf
  have hle2 : riemannRochAddLocalSubmodule k C (-(D + grdOrb s P n)) ≤ (riemannRochAddLocalSubmodule k C (-(D + grdOrb s P n))).comap L :=
    fun f hf => hK k F p a s C hS _ _ H hA' f hf
  let A1 : DualCohomologyQuotient k C D →ₗ[k] DualCohomologyQuotient k C D := Submodule.mapQ _ _ L hle1
  let A2 : DualCohomologyQuotient k C (D + grdOrb s P n) →ₗ[k] DualCohomologyQuotient k C (D + grdOrb s P n) :=
    Submodule.mapQ _ _ L hle2
  have hA1 : ∀ f : F, A1 (Submodule.Quotient.mk f) = Submodule.Quotient.mk (grdFr s (p ^ a) H f) :=
    fun f => by simp [A1, L]
  have hA2 : ∀ f : F, A2 (Submodule.Quotient.mk f) = Submodule.Quotient.mk (grdFr s (p ^ a) H f) :=
    fun f => by simp [A2, L]
  rw [grdDet2_eq_charpoly_reverse C D _ A1 hA1, grdDet2_eq_charpoly_reverse C _ _ A2 hA2]
  have hTR : riemannRochAddLocalSubmodule k C (-(D + grdOrb s P n)) ≤ riemannRochAddLocalSubmodule k C (-D) :=
    riemannRochAddLocalSubmodule_neg_add_le C D _ (fun V => orb_nonneg s P n V)
  set W := (riemannRochAddLocalSubmodule k C (-D)).map (riemannRochAddLocalSubmodule k C (-(D + grdOrb s P n))).mkQ with hWdef
  have hW : W ≤ W.comap A2 := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨L f, hle1 hf, by simp [A2, L]⟩
  have hsplit := GreenBrauerCharacters.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W A2 hW
  have hker := hKer k F p a s C hS S D H hA hD P n horb A2 hA2 hW
  let e := Submodule.quotientQuotientEquivQuotient _ _ hTR
  have hconj : (W.mapQ W A2 hW).charpoly = A1.charpoly := by
    rw [← e.charpoly_conj]
    congr 1
    apply LinearMap.ext
    intro ξ
    obtain ⟨f, rfl⟩ := e.surjective ξ
    induction f using Submodule.Quotient.induction_on with
    | _ x =>
    induction x using Submodule.Quotient.induction_on with
    | _ y =>
    simp [LinearEquiv.conj_apply, e, A1, A2, L]
    rfl
  rw [hsplit, hker, hconj, Polynomial.reverse_mul_of_domain, Polynomial.coe_mul,
    coe_reverse_X_pow_sub_C, mul_comm]

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.LocalEquations
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.PairingIndependence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem mittagLeffler_exists_principal_parts (hRs : ResidueStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (S : Finset C.CurvePlace₂) (η : C.CurvePlace₂ → C.F) :
    ∃ φ : C.F, (∀ V ∈ S, V ≠ C.inf → η V - φ ∈ V.1) ∧ (∀ V ∉ S, V ≠ C.inf → φ ∈ V.1) := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC.1).2.1 W
  obtain ⟨-, hK⟩ := riemannRoch_and_deg_canonical hU hC Δ
  set S' := S.erase C.inf
  let ξ : C.CurvePlace₂ →₀ C.F := ∑ W ∈ S', Finsupp.single W (η W)
  have hξ : ∀ V, ξ V = if V ∈ S' then η V else 0 := by
    intro V
    simp only [ξ, Finsupp.finsetSum_apply, Finsupp.single_apply]
    exact Finset.sum_ite_eq' S' V η
  let D : C.Dv := C.nInf (2 * C.g)
  have hdeg : B.HDiv.deg (Δ.K₀ + -D) < 0 := by
    have e : B.HDiv.deg (-D) = -B.HDiv.deg D := map_neg (B.degHom Ω C.F) D
    rw [PadicSections.G.Mv.PointDivisorDegreeEll.deg_add, e, PadicSections.G.Mv.PointDivisorDegreeEll.deg_nInf hU hC]
    omega
  have hbot : Δ.FormsWithBoundedPoles (-D) = ⊥ := PadicSections.G.PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hC.1 _ hdeg
  obtain ⟨f, hf⟩ := ((hRs p K k Ω hp hU C hC Δ).2.2.2 D).1 ξ |>.2 (by
    intro h' hh'
    rw [hbot, Submodule.mem_bot] at hh'
    subst hh'
    unfold CoordinateDerivation₂.pr Finsupp.sum
    refine Finset.sum_eq_zero (fun V _ => ?_)
    show Δ.rs V (ξ V * 0) = 0
    rw [mul_zero]
    exact residue_zero₂ hp hU hC Δ V)
  have hreg : ∀ V, V ≠ C.inf → ξ V - f ∈ V.1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hun V
    have h1 := hf V t ht
    have e : D V = 0 := by simp [D, Cv.nInf, Ne.symm hV]
    rw [e, neg_zero, zpow_zero] at h1
    exact (ValuationSubring.valuation_le_one_iff _ _).1 h1
  refine ⟨f, fun V hV hVi => ?_, fun V hV hVi => ?_⟩
  · have := hreg V hVi
    rwa [hξ, if_pos (Finset.mem_erase.2 ⟨hVi, hV⟩)] at this
  · have := hreg V hVi
    rw [hξ, if_neg (fun h => hV (Finset.mem_of_mem_erase h)), zero_sub] at this
    simpa using V.1.neg_mem _ this

end PadicSections.G.Mv

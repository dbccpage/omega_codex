import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.MembershipCriterion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem laurentCoeff_sum_smul₃ (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {B' : C.Dv} {n : ℕ}
    (f : Module.Basis (Fin n) Ω (B.LSp B')) (x : C.CurvePlace₂ × ℤ) (v : Fin n → Ω) :
    C.cf x.1 (Φ.t x.1) x.2 ((∑ j, v j • f j : B.LSp B') : C.F) =
      ∑ j, C.cf x.1 (Φ.t x.1) x.2 (f j : C.F) * v j := by
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul]
  rw [laurentCoeff_sum_smul₂ hc (Φ.ht x.1)]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem coeffMatrix_det_eq_zero_iff_dim_ne_zero (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (A B' : C.Dv) (n : ℕ)
    (f : Module.Basis (Fin n) Ω (B.LSp B')) (e : Fin n ≃ C.I A B') (hAB : A ≤ B') :
    ((Φ.mat (fun i => (e i).1) fun j => (f j : C.F)).det = 0 ↔ C.ℓ A ≠ 0) := by
  have : FiniteDimensional Ω (B.LSp A) := (hC.2.1.1 A).1
  have hℓ : C.ℓ A ≠ 0 ↔ B.LSp A ≠ ⊥ := by
    unfold Cv.ℓ
    exact not_congr Submodule.finrank_eq_zero
  rw [hℓ, ← Matrix.exists_mulVec_eq_zero_iff]
  have hmv : ∀ (v : Fin n → Ω) (i : Fin n),
      (Φ.mat (fun i => (e i).1) fun j => (f j : C.F)).mulVec v i =
        C.cf (e i).1.1 (Φ.t (e i).1.1) (e i).1.2 ((∑ j, v j • f j : B.LSp B') : C.F) := by
    intro v i
    rw [laurentCoeff_sum_smul₃ hc Φ f]
    simp [Matrix.mulVec, dotProduct, Frm.mat]
  constructor
  · rintro ⟨v, hv, h0⟩
    intro hbot
    have hmem : ((∑ j, v j • f j : B.LSp B') : C.F) ∈ B.LSp A := by
      refine (forall_coeff_eq_zero_iff_mem_riemannRochSpace hc Φ (Submodule.coe_mem _)).1 ?_
      intro x
      have := hmv v (e.symm x)
      rw [h0, Equiv.apply_symm_apply] at this
      simpa using this.symm
    rw [hbot, Submodule.mem_bot] at hmem
    apply hv
    have hz : (∑ j, v j • f j : B.LSp B') = 0 := by
      ext1; simpa using hmem
    exact funext (Fintype.linearIndependent_iff.1 f.linearIndependent v hz)
  · intro hne
    obtain ⟨h, hh, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hB : h ∈ B.LSp B' := riemannRochSpace_LSp_mono hAB hh
    refine ⟨f.repr ⟨h, hB⟩, ?_, ?_⟩
    · intro h0
      apply hh0
      have h1 : f.repr ⟨h, hB⟩ = 0 := Finsupp.ext fun j => congrFun h0 j
      rw [LinearEquiv.map_eq_zero_iff] at h1
      simpa using congrArg Subtype.val h1
    · funext i
      rw [hmv, Module.Basis.sum_repr]
      exact (forall_coeff_eq_zero_iff_mem_riemannRochSpace hc Φ hB).2 hh (e i)

theorem determinantVanishingCriterion_holds : DeterminantVanishingCriterion := fun _ _ _ _ _ C hC hc Φ A B' n f e hAB =>
  coeffMatrix_det_eq_zero_iff_dim_ne_zero (C := C) hC hc Φ A B' n f e hAB

end Cv

end PadicSections.G.ThetaVarieties

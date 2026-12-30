import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.EulerFactorLogarithm
import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductMatching.TermBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.Continuation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Matrix
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation

section RootBounds
variable {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k]

theorem roots_norm_le (hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (φ : ArtinGalois.Par.Fam k) (hφ : ArtinGalois.Par.OfForm r f φ) (w : RamanujanSelberg.Pl k)
    (Φ : (LocalCorrespondence.lf w).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    ∀ β ∈ ArtinGalois.PW.roots f w, ‖β‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (1 / 2 - 1 / ((f.n : ℝ) ^ 2 + 1)) := by
  intro β hβ
  have hq : (0 : ℝ) < (LocalCorrespondence.lf w).q := ArtinGaloisProofs.entMatch.q_pos _
  by_cases hβ0 : β = 0
  · rw [hβ0, norm_zero]; exact (Real.rpow_pos_of_pos hq _).le
  have hExp := hP.1.ms a ε r hL k f φ hf hφ
  have hG := ArtinGaloisProofs.entMatch.gd_fin_of_expLe hExp w hΦ
  have hev : oneSubMulProd (ArtinGalois.PW.roots f w) β⁻¹ = 0 := by
    unfold oneSubMulProd
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨β, hβ, ?_⟩)
    rw [mul_inv_cancel₀ hβ0, sub_self]
  rw [← detOn_roots hP hL f hf φ hφ w Φ hΦ] at hev
  set V := φ.fin w
  have hst : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (Matrix.mulVecLin (1 - β⁻¹ • V.ρ Φ)) a ∈ V.inertiaInvariantsKerMonodromy := by
    intro a ha
    show (1 - β⁻¹ • V.ρ Φ) *ᵥ a ∈ V.inertiaInvariantsKerMonodromy
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact V.inertiaInvariantsKerMonodromy.sub_mem ha (V.inertiaInvariantsKerMonodromy.smul_mem _ (ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN V Φ a ha))
  unfold LocalCorrespondence.detOn at hev
  rw [dif_pos hst] at hev
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero hev).ne'
  have hv1 : (v : Fin φ.n → ℂ) = β⁻¹ • (V.ρ Φ *ᵥ (v : Fin φ.n → ℂ)) := by
    have := congrArg Subtype.val (LinearMap.mem_ker.1 hv)
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] using this
  have hv2 : V.ρ Φ *ᵥ (v : Fin φ.n → ℂ) = β • (v : Fin φ.n → ℂ) := by
    calc V.ρ Φ *ᵥ (v : Fin φ.n → ℂ) = β • (β⁻¹ • (V.ρ Φ *ᵥ (v : Fin φ.n → ℂ))) := by
          rw [smul_smul, mul_inv_cancel₀ hβ0, one_smul]
      _ = β • (v : Fin φ.n → ℂ) := by rw [← hv1]
  have hne : (v : Fin φ.n → ℂ) ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hN : V.N *ᵥ (v : Fin φ.n → ℂ) = 0 := (mem_inertiaInvariantsKerN_iff.1 v.2).2
  exact ArtinGaloisProofs.a12_ht.norm_frobenius_eigenvalue_ker_monodromy_le hG hne hN hv2
end RootBounds

section LocalEulerFactorSum
variable {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k]

theorem local_sum (hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (f g : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (hg : ArtinGalois.Aut.Sph g.φ) (φf φg η : ArtinGalois.Par.Fam k)
    (hφf : ArtinGalois.Par.OfForm r f φf) (hφg : ArtinGalois.Par.OfForm r g φg) (hT : ArtinGalois.Par.IsTensorFamily₃ φf φg η) (w : RamanujanSelberg.Pl k)
    (tw : Multiset ℂ) (hsat : RamanujanSelberg.Sat w f.φ tw) (ht1 : ∀ α ∈ tw, ‖α‖ = 1) (Φ : (LocalCorrespondence.lf w).W)
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) (hs : 1 < s.re) :
    ∃ L : ℂ, HasSum (fun j : ℕ => psm tw (j + 1) * psm (ArtinGalois.PW.roots g w) (j + 1) *
      (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) ^ (j + 1) / ((j : ℂ) + 1)) L ∧ Complex.exp L = ((η.fin w).WeilDeligneLFactorInv Φ s)⁻¹ := by
  set z : ℂ := ((LocalCorrespondence.lf w).q : ℂ) ^ (-s)
  have hq1 : (1 : ℝ) < (LocalCorrespondence.lf w).q := ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt _
  have hbd : ∀ α ∈ tw, ∀ β ∈ ArtinGalois.PW.roots g w, ‖α * β * z‖ < 1 := by
    intro α hα β hβ
    have hb := roots_norm_le hP hL g hg φg hφg w Φ hΦ β hβ
    rw [norm_mul, norm_mul, ht1 α hα, one_mul, ArtinGaloisProofs.entMatch.norm_q_cpow_neg]
    have hθ : (1 / 2 - 1 / ((g.n : ℝ) ^ 2 + 1)) < 1 / 2 := by
      have : (0 : ℝ) < 1 / ((g.n : ℝ) ^ 2 + 1) := by positivity
      linarith
    calc ‖β‖ * ((LocalCorrespondence.lf w).q : ℝ) ^ (-s.re)
        ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (1 / 2 - 1 / ((g.n : ℝ) ^ 2 + 1)) * ((LocalCorrespondence.lf w).q : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (by linarith) _)
      _ = ((LocalCorrespondence.lf w).q : ℝ) ^ ((1 / 2 - 1 / ((g.n : ℝ) ^ 2 + 1)) - s.re) := by
          rw [← Real.rpow_add (by linarith)]; ring_nf
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  obtain ⟨L, hL1, hL2⟩ := log_euler tw (ArtinGalois.PW.roots g w) z hbd
  refine ⟨L, ?_, ?_⟩
  · have h0 : psm tw 0 * psm (ArtinGalois.PW.roots g w) 0 * z ^ 0 / ((0 : ℕ) : ℂ) = 0 := by simp
    have := (hasSum_nat_add_iff' 1).2 hL1
    simp only [Finset.range_one, Finset.sum_singleton, h0, sub_zero] at this
    have e : (fun j : ℕ => psm tw (j + 1) * psm (ArtinGalois.PW.roots g w) (j + 1) * z ^ (j + 1) / ((j : ℂ) + 1)) =
        fun n => psm tw (n + 1) * psm (ArtinGalois.PW.roots g w) (n + 1) * z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) := by
      funext j; push_cast; ring
    rw [e]; exact this
  · rw [hL2, Linv_eq_prod_evm_roots_of_not_mem hP hL f hf g hg φf φg η hφf hφg hT w tw hsat Φ hΦ s]
end LocalEulerFactorSum

end ArtinGaloisProofs.TensorFunctionalEquation

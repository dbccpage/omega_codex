import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.FiniteMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

theorem main : AdelicAnalysis.St_cmp → ReductionTheory.St_right → ReductionTheory.St_trans → GodementJacquet.BandVolumeFinite → ArchimedeanModels.ClosedInvariantSpaceEqOfOrthogonal → ArchimedeanModels.PrincipalSeriesModelExists → ArchimedeanWhittaker.St_lam → ArchimedeanWhittaker.St_wf → ClassAdmissibility.ClassInnerProductProperties → ArchimedeanParameters.St_nz → BandIntegralVanishing := by
  intro _ _ _ hband hoc hmod _ _ hipT hnz k _ _ _ _ A f D M 𝒰 _ _ hLI hcs H
  haveI : IsFiniteMeasure (mu0 k f.n) := isFiniteMeasure_of_bandVolumeFinite hband f.pos
  obtain ⟨U0, hU0⟩ : ∃ U0 : Submodule ℂ (AdelicBoundedContinuous k f.n), U0 = 𝒰 ⊓ ⨅ p, (Lam D hLI p).ker := ⟨_, rfl⟩
  have m0 : ∀ v, v ∈ U0 ↔ v ∈ 𝒰 ∧ ∀ p, Lam D hLI p v = 0 := fun v => by rw [hU0]; exact mem_inf' _ _ v
  have le0 : U0 ≤ 𝒰 := fun v hv => ((m0 v).1 hv).1
  have st0 : ∀ v ∈ U0, ∀ x, RightTranslationOperator₂ (jE x) v ∈ U0 := fun v hv x => by
    refine (m0 _).2 ⟨(hcs.2 v (le0 hv)).2.2.2 x, fun p => ?_⟩
    obtain ⟨x', a, b⟩ := p
    have := ((m0 v).1 hv).2 (x' * x, a, b)
    rw [Lam_apply] at this ⊢
    rwa [rightTranslate_rightTranslate₁₃, ← map_mul]
  have cs0 : IsClosedInvariantFormSpace f M U0 := cs_sub hcs le0 (by rw [hU0]; exact closed_inf _ hcs.1 _) st0
  obtain ⟨U1, hU1⟩ : ∃ U1 : Submodule ℂ (AdelicBoundedContinuous k f.n), U1 = 𝒰 ⊓ ⨅ u : U0, (ipL (u : AdelicBoundedContinuous k f.n)).ker := ⟨_, rfl⟩
  have m1 : ∀ v, v ∈ U1 ↔ v ∈ 𝒰 ∧ ∀ u ∈ U0, ip (v : G k f.n → ℂ) u = 0 := fun v => by
    rw [hU1, mem_inf']
    simp only [innerProductL_apply, Subtype.forall]
  have le1 : U1 ≤ 𝒰 := fun v hv => ((m1 v).1 hv).1
  have st1 : ∀ v ∈ U1, ∀ x, RightTranslationOperator₂ (jE x) v ∈ U1 := fun v hv x => by
    refine (m1 _).2 ⟨(hcs.2 v (le1 hv)).2.2.2 x, fun u hu => ?_⟩
    rcases (hcs.2 v (le1 hv)).1 with rfl | cv
    · rw [map_zero, ← innerProductL_apply, map_zero]
    rcases (hcs.2 u (le0 hu)).1 with rfl | cu
    · simp [ip]
    have e := (hipT k f v u cv cu).2.1 (jE x)
    have e2 := ((m1 v).1 hv).2 _ (st0 u hu x⁻¹)
    rw [map_inv] at e2
    exact e.trans e2
  have cs1 : IsClosedInvariantFormSpace f M U1 := cs_sub hcs le1 (by rw [hU1]; exact closed_inf _ hcs.1 _) st1
  have bot1 : U1 = ⊥ := by
    by_contra hne
    obtain ⟨L, hL, hMdl⟩ := hmod k ℝ volume (k →+* ℂ) A (-1) f M U1 sd_vol (Or.inr rfl) cs1 hne
    obtain ⟨κ, ⟨y0, hy0, hκ⟩, hm⟩ := id hMdl
    have e1 : (((-1 : ℤ) : ℤ) : ℝ) = -1 := by norm_num
    have hK : MdK A L U1 κ := fun F hF => by
      obtain ⟨v, hv, s1, s2, h⟩ := hm F hF
      simp only [e1] at h
      exact ⟨v, hv, s1, s2, hF, ⟨y0, hy0, hκ⟩, h⟩
    have hz : ∀ τ, ∃ F ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := f.n) (L τ), Wf volume (-1) (L τ) F 1 ≠ 0 := fun τ =>
      hnz ℝ volume sd_vol f.n (-1) (L τ) (by norm_num) (hL.1 τ)
    choose F hF hW using hz
    obtain ⟨v, hv, _, _, hMv⟩ := hK F hF
    have v0 : v ≠ 0 := by
      rintro rfl
      have := hMv.2.2 y0 1 hy0
      have z : co (((-1 : ℤ) : ℤ) : k) 0 ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = 0 := fourierCoeff_zero _ _
      rw [z] at this
      simp only [map_one, Pi.zero_apply] at this
      exact mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun τ _ => hW τ) this.symm
    have hv0 : v ∈ U0 := by
      refine (m0 v).2 ⟨le1 hv, fun p => ?_⟩
      obtain ⟨x, a, b⟩ := p
      rw [Lam_apply]
      refine H U1 L le1 cs1 hL hMdl κ hK (RightTranslationOperator₂ (jE x) v) (st1 v hv x) (fun τ g => F τ (g * A.gI τ x)) ⟨fun τ => rightTranslate_mem_induced (hF τ) _, ⟨y0, hy0, hκ⟩, fun y x' hy => ?_⟩ a b
      rw [co_tr, mul_assoc, ← map_mul, hMv.2.2 y (x' * x) hy]
      congr 1
      refine Finset.prod_congr rfl fun τ _ => ?_
      exact ((wf_tr (-1) (L τ) (F τ) (A.gI τ x') (A.gI τ x)).trans (by rw [map_mul])).symm
    have cv : InCuspidalClass f v := ((hcs.2 v (le1 hv)).1).resolve_left v0
    exact (hipT k f v v cv cv).2.2 (((m1 v).1 hv).2 v hv0)
  have heq : U0 = 𝒰 := hoc k f M 𝒰 U0 hcs cs0 le0 fun v hv h => by
    have : v ∈ U1 := (m1 v).2 ⟨hv, h⟩
    rw [bot1] at this
    exact (Submodule.mem_bot ℂ).1 this
  intro v hv a b
  rw [← heq] at hv
  have := ((m0 v).1 hv).2 (1, a, b)
  rwa [Lam_apply, map_one, rightTranslate_one₁₇] at this

end GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart

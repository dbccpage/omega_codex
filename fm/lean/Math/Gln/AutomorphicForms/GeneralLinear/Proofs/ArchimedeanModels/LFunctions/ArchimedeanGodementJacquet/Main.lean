import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.GaussianSchwartz
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.Main

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetSchwartzFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {n : ℕ}

lemma coordF {H : Type} (𝒴 : Submodule ℂ (H → ℂ)) [FiniteDimensional ℂ 𝒴] (lam : Module.Dual ℂ 𝒴) :
    ∃ c : H →₀ ℂ, ∀ v : 𝒴, lam v = c.sum fun g a => a * v.1 g := by
  let ev : H → Module.Dual ℂ 𝒴 := fun g => (LinearMap.proj g).comp 𝒴.subtype
  have top : Submodule.span ℂ (Set.range ev) = ⊤ := by
    have h := Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range ev))
    have hb : (Submodule.span ℂ (Set.range ev)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      refine (Submodule.mem_bot ℂ).2 (Subtype.ext (funext fun g => ?_))
      exact hv (ev g) (Submodule.subset_span ⟨g, rfl⟩)
    rw [hb, Submodule.dualAnnihilator_bot] at h
    exact h.symm
  have hm : lam ∈ Submodule.span ℂ (Set.range ev) := top ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hm
  refine ⟨c, fun v => ?_⟩
  rw [← hc]
  simp [Finsupp.sum, LinearMap.sum_apply, ev]

lemma exp_mul_log_mul_rpow_div_pow {D : ℝ} (hD : 0 < D) (s : ℂ) (n : ℕ) :
    exp (s * Real.log D) * ((D ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) / (D : ℂ) ^ n = exp ((s - (n + 1) / 2) * Real.log D) := by
  have h1 : (D : ℂ) = exp (Real.log D : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hD]
  have h2 : ((D ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) = exp ((Real.log D : ℂ) * (((n : ℂ) - 1) / 2)) := by
    rw [Real.rpow_def_of_pos hD, Complex.ofReal_exp]; push_cast; rfl
  have h3 : (D : ℂ) ^ n = exp (n * (Real.log D : ℂ)) := by rw [Complex.exp_nat_mul, ← h1]
  rw [h2, h3, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1; ring

lemma ZL_volume_eq_Zt {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) (w : H → ℂ) (Ψ : Mx n ℝ → ℂ) (s : ℂ) (g : H) :
    GodementJacquetIntegralLeft volume j w Ψ (0, s) g = LocalGodementJacquetZeta volume j Ψ w s g := by
  unfold GodementJacquetIntegralLeft GeneralLinearIntegral LocalGodementJacquetZeta
  refine congrArg _ (funext fun x => ?_)
  by_cases h : IsUnit (of x)
  · have hd : (of x).det ≠ 0 := by
      have := (Matrix.isUnit_iff_isUnit_det _).1 h
      exact this.ne_zero
    have hD : 0 < ‖(of x).det‖ := norm_pos_iff.2 hd
    have hdd : dd ℝ = 1 := by simp [dd]
    have hmd : md (of x).det = ‖(of x).det‖ := by simp [md, hdd]
    have hdt : (dt h.unit).val = (of x).det := rfl
    have hv : (h.unit.val : Mx n ℝ) = x := rfl
    simp only [ex0, dif_pos h, ArchimedeanWhittaker.ch, hdt, hmd, zpow_zero, one_mul, hv]
    rw [← exp_mul_log_mul_rpow_div_pow hD s n]
    ring
  · simp [ex0, h]

theorem main : ZetaIntegralSpanFiniteDimensional → ReducedZetaEntireCuspForms → GodementJacquetEntireQuotient := by
  intro hY hU k _ _ _ _ A f L hL hP τ q l l' hq hl hl' hfac hnz Ψ hΨ
  obtain ⟨σ₁, hfin⟩ := hY k A f hP τ Ψ hΨ
  obtain ⟨Ψ', hΨ'⟩ := exists_schwartzMap_eq hΨ
  have hΨe : (Ψ' : Mx f.n ℝ → ℂ) = Ψ := funext hΨ'
  have hcl : InCuspidalClass f f.φ := ⟨f.cusp, hP.1.mono fun v ⟨a, ha⟩ => ⟨a, ha, ha⟩, hP.2.1⟩
  obtain ⟨σ₂, hE⟩ := hU k ℝ volume (k →+* ℂ) A f L τ q l l' GeneralLinearForms.Proofs₂.RealGroupAdmissibility.sd_vol hL hq hl.1 hl'.1 hfac hnz f.φ hcl
  choose E' hE1 hE2 using hE Ψ'
  set 𝒴 := Submodule.span ℂ {v : G k f.n → ℂ | ∃ s : ℂ, σ₁ < s.re ∧ v = LocalGodementJacquetZeta volume (jA A τ) Ψ f.φ s} with h𝒴
  let b := Module.finBasis ℂ 𝒴
  choose c hc using fun r => coordF 𝒴 (b.coord r)
  refine ⟨_, fun r s => (c r).sum fun g a => a * E' g s, fun r => (b r).1, max σ₁ σ₂, fun r => ?_, fun s hs g => ?_⟩
  · unfold Finsupp.sum
    exact Differentiable.fun_sum fun g _ => (hE1 g).const_mul _
  · have h1 : σ₁ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have h2 : σ₂ < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have hm : LocalGodementJacquetZeta volume (jA A τ) Ψ f.φ s ∈ 𝒴 := Submodule.subset_span ⟨s, h1, rfl⟩
    have e1 : LocalGodementJacquetZeta volume (jA A τ) Ψ f.φ s g = ∑ r, b.repr ⟨_, hm⟩ r * (b r).1 g := by
      have hr := congrArg (fun v : 𝒴 => v.1 g) (b.sum_repr ⟨_, hm⟩)
      refine hr.symm.trans ?_
      show ((∑ r, b.repr ⟨_, hm⟩ r • b r : 𝒴) : G k f.n → ℂ) g = _
      rw [Submodule.coe_sum, Finset.sum_apply]
      rfl
    rw [e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc]
    congr 1
    have := hc r ⟨_, hm⟩
    rw [Module.Basis.coord_apply] at this
    rw [this, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun g' _ => ?_
    rw [← hE2 g' s h2, hΨe, ZL_volume_eq_Zt]; ring

end GeneralLinearForms.Proofs₂.GodementJacquetSchwartzFunctions

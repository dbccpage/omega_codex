import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.PoincareSeries.OneTermFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParsevalPoincareSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.PoincareParseval_cut GeneralLinearForms.Proofs₂.CentralAverage

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {D : G k m → ℂ} {L : ℝ}

theorem T_cont (B : St_base) : Continuous fun p : G k m × ℝ => z k m ((p.2 - RankinSelbergDefinitions.lnd p.1) / m) * p.1 :=
  ((z_cont B.cont (B.mat _ m) (B.ln k)).comp ((continuous_snd.sub ((B.om k m).lnd.1.comp continuous_fst)).div_const _)).mul continuous_fst

theorem IsOneTermFunction.nrm (B : St_base) (hs : SliceMeasureIntegration) (hu : UnfoldingNonnegative) (hm : 0 < m) (h : IsOneTermFunction D L) {ω : ℝ → ℝ≥0∞} (hω : Measurable ω) :
    ∫⁻ g, ‖D g‖ₑ ^ 2 * ω (RankinSelbergDefinitions.lnd g) ∂qm k m 0 = ∫⁻ x, (∫⁻ g, ‖E m (sumOverUnipotentCosets D) g x‖ₑ ^ 2 ∂mu0 k m) * ω x := by
  have O := B.om k m
  have ml : Measurable (RankinSelbergDefinitions.lnd : G k m → ℝ) := O.lnd.1.measurable
  have := (hs k m hm).1
  rw [(hu k m).2 (fun g => ‖D g‖ₑ ^ 2 * ω (RankinSelbergDefinitions.lnd g)) ((h.cont.measurable.enorm.pow_const 2).mul (hω.comp ml)) (fun γ g hγ => by simp only [h.inv γ g hγ, logNormDet_rat_mul O])]
  simp only [logNormDet_rat_mul O, ENNReal.tsum_mul_right, h.sq]
  have mf : Measurable fun g => ‖sumOverUnipotentCosets D g‖ₑ ^ 2 * ω (RankinSelbergDefinitions.lnd g) := (h.continuous_poincareSum.measurable.enorm.pow_const 2).mul (hω.comp ml)
  have s1 := ((hs k m hm).2 _ mf (fun γ g hγ => by simp only [unipotentSum_invariant B h.inv γ g hγ, logNormDet_rat_mul O])).2 (-L) L
  rw [setLIntegral_eq_of_support_subset (s := {g | RankinSelbergDefinitions.lnd g ∈ Set.Icc (-L) L}) (fun g hg => h.logNormDet_mem_Icc_of_poincareSum_ne_zero B g fun h0 => hg (by simp [h0]))] at s1
  have mT : Measurable fun p : G k m × ℝ => ‖sumOverUnipotentCosets D (blockScalarDiagonal m (zr k ((p.2 - RankinSelbergDefinitions.lnd p.1) / m)) * p.1)‖ₑ ^ 2 * ω (RankinSelbergDefinitions.lnd (blockScalarDiagonal m (zr k ((p.2 - RankinSelbergDefinitions.lnd p.1) / m)) * p.1)) :=
    mf.comp (T_cont B).measurable
  rw [← s1, lintegral_lintegral_swap mT.aemeasurable, ← setLIntegral_eq_of_support_subset (s := Set.Icc (-L) L) (μ := volume)
    (fun x hx => by_contra fun h0 => hx (by simp [h.ez B hm h0]))]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_mul_const _ ((h.bz B hm x).1.measurable.enorm.pow_const 2)]
  refine lintegral_congr fun g => ?_
  rw [show RankinSelbergDefinitions.lnd (blockScalarDiagonal m (zr k ((x - RankinSelbergDefinitions.lnd g) / m)) * g) = x from logDet_central_normalise (B.ln k) O hm g x]
  rfl

theorem sl_int (B : St_base) (hs : SliceMeasureIntegration) (hm : 0 < m) {H : G k m → ℂ} (hH : Continuous H) (hi : IsInvariantRationalUnipotentFromRow m H) (hI : Integrable H (qm k m m))
    (hL : ∀ g, H g ≠ 0 → RankinSelbergDefinitions.lnd g ∈ Set.Icc (-L) L) : ∫ g, H g ∂qm k m m = ∫ x in Set.Icc (-L) L, ∫ g, E m H g x ∂mu0 k m := by
  have := (hs k m hm).1
  have hE := E_cont B.cont (B.mat _ m) (B.ln k) (B.om k m) hH
  have := B.trans _ _ (qm k m m) ((mu0 k m).prod (volume.restrict (Set.Icc (-L) L))) H (Function.uncurry (E m H)) 1 one_pos hH.measurable hE.measurable
    fun f hf f0 => by
      have s1 := ((hs k m hm).2 (fun g => f (H g)) (hf.comp hH.measurable) (fun γ g hγ => by simp only [hi γ g hγ])).2 (-L) L
      rw [setLIntegral_eq_of_support_subset (s := {g | RankinSelbergDefinitions.lnd g ∈ Set.Icc (-L) L}) (fun g hg => hL g fun h0 => hg (by simp [h0, f0]))] at s1
      rw [← s1, lintegral_prod (fun y => f (Function.uncurry (E m H) y)) (hf.comp hE.measurable).aemeasurable, ENNReal.ofReal_one, one_mul]
      rfl
  rw [this.2, integral_prod_symm _ (this.1.1 hI), ofReal_one, one_mul]
  rfl

theorem IsOneTermFunction.continuous_unfolded_integral (B : St_base) (hs : SliceMeasureIntegration) (hm : 0 < m) (h : IsOneTermFunction D L) {φ : G k m → ℂ} (hφ : GodementJacquet.IsBoundedAutomorphicScalarFixed φ) :
    Continuous fun x => ∫ g, E m (sumOverUnipotentCosets D) g x * φ g ∂mu0 k m := by
  have := (hs k m hm).1
  have hE := E_cont B.cont (B.mat _ m) (B.ln k) (B.om k m) h.continuous_poincareSum
  obtain ⟨C, hC⟩ := h.sbd
  obtain ⟨C', hC'⟩ := hφ.2.1
  refine continuous_of_dominated (bound := fun _ => C * C') (fun x => ((h.bz B hm x).1.mul hφ.1).aestronglyMeasurable) (fun x => ae_of_all _ fun g => ?_)
    (integrable_const _) (ae_of_all _ fun g => (hE.comp (continuous_const.prodMk continuous_id)).mul continuous_const)
  rw [norm_mul]
  exact mul_le_mul (hC _) (hC' _) (norm_nonneg _) ((norm_nonneg _).trans (hC 1))

theorem IsOneTermFunction.den (B : St_base) (hs : SliceMeasureIntegration) (hu : UnfoldingIntegrable) (hm : 0 < m) (h : IsOneTermFunction D L) {φ : G k m → ℂ} (hφ : GodementJacquet.IsBoundedAutomorphicScalarFixed φ) :
    Den (fun g => D g * φ g) fun x => ∫ g, E m (sumOverUnipotentCosets D) g x * φ g ∂mu0 k m := by
  have O := B.om k m
  have z0 : ∀ x ∉ Set.Icc (-L) L, ∫ g, E m (sumOverUnipotentCosets D) g x * φ g ∂mu0 k m = 0 := fun x hx => by simp [h.ez B hm hx]
  refine ⟨⟨h.continuous_unfolded_integral B hs hm hφ, HasCompactSupport.intro isCompact_Icc z0⟩, fun ρ hρ => ?_⟩
  have iφ : ∀ γ g, φ (rat γ * g) = φ g := fun γ g => hφ.2.2.1 γ g ((B.mat k m).z0 γ).2.2.2.2.1
  have c1 : Continuous fun g => D g * φ g * ρ (RankinSelbergDefinitions.lnd g) := (h.cont.mul hφ.1).mul (hρ.comp O.lnd.1)
  have i1 : Integrable (fun g => D g * φ g * ρ (RankinSelbergDefinitions.lnd g)) (qm k m 0) := by
    obtain ⟨s, hs, h1⟩ := h.fin
    obtain ⟨C, hC⟩ := h.bd
    obtain ⟨C', hC'⟩ := hφ.2.1
    obtain ⟨C'', hC''⟩ := (isCompact_Icc (a := -L) (b := L)).exists_bound_of_continuousOn hρ.continuousOn
    have p1 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
    have p2 : 0 ≤ C' := (norm_nonneg _).trans (hC' 1)
    rw [← integrableOn_iff_integrable_of_support_subset (s := s) (fun g hg => h1 g fun h0 => hg (by simp [h0]))]
    refine Measure.integrableOn_of_bounded (M := C * C' * |C''|) hs.ne c1.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    by_cases h0 : D g = 0
    · simp only [h0, zero_mul, norm_zero]; positivity
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hC _) (hC' _) (norm_nonneg _) p1) ((hC'' _ (h.lnd g h0)).trans (le_abs_self _)) (norm_nonneg _) (mul_nonneg p1 p2)
  obtain ⟨u1, u2⟩ := hu k m _ c1.measurable (fun γ g hγ => by simp only [h.inv γ g hγ, iφ, logNormDet_rat_mul O]) i1
  have e : sumOverUnipotentCosets (fun g => D g * φ g * ρ (RankinSelbergDefinitions.lnd g)) = fun g => sumOverUnipotentCosets D g * φ g * ρ (RankinSelbergDefinitions.lnd g) := by
    funext g; simp only [sumOverUnipotentCosets, iφ, logNormDet_rat_mul O, tsum_mul_right]
  rw [e] at u1 u2
  rw [← u2, sl_int B hs hm (L := L) (H := fun g => sumOverUnipotentCosets D g * φ g * ρ (RankinSelbergDefinitions.lnd g)) ((h.continuous_poincareSum.mul hφ.1).mul (hρ.comp O.lnd.1)) (fun γ g hγ => by simp only [unipotentSum_invariant B h.inv γ g hγ, iφ, logNormDet_rat_mul O]) u1
    (fun g hg => h.logNormDet_mem_Icc_of_poincareSum_ne_zero B g fun h0 => hg (by simp [h0])), ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-L) L) (fun x hx => by simp only [z0 x hx, zero_mul])]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [E, logDet_central_normalise (B.ln k) O hm]
  rw [show φ (z k m ((x - RankinSelbergDefinitions.lnd g) / m) * g) = φ g from hφ.2.2.2 _ g]

end GeneralLinearForms.Proofs₂.ParsevalPoincareSeries

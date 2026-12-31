import Gln.Functoriality.SmallRank.LFunctions.Unfolding.AbstractUnfolding
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AbstractUnfolding
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ N : Subgroup H} [Countable Γ] {μ : Measure H}
  [μ.IsMulLeftInvariant] [SigmaFinite μ] {D : Set H} {ν : Measure N} [ν.IsMulLeftInvariant] [SFinite ν]
  {E : Set N} {ι : Type} {r : ι → H}
theorem integral_tsum_eq_zero_of_constantTerm_eq_zero {κ : Type} [Group κ] (a : κ →* H)
    (hD : IsFundamentalDomain Γ D μ) (hE : IsFundamentalDomain (Γ.subgroupOf N) E ν) (hE1 : ν E = 1)
    (hr : RepsOf Γ N fun p : ι × κ => a p.2 * r p.1) (ha : ∀ j, ∀ u ∈ N, a j * u * (a j)⁻¹ ∈ N)
    {Ψ : H → ℂ} (hΨ : Measurable Ψ) (hN : ∀ u ∈ N, u ∈ Γ → ∀ g, Ψ (u * g) = Ψ g)
    (hA : ∀ j g, Ψ (a j * g) = Ψ g) (h0 : ∀ g, ∫ e in E, Ψ (e.1 * g) ∂ν = 0)
    (hL : ∫⁻ g in D, ∑' i, ‖Ψ (r i * g)‖ₑ ∂μ ≠ ∞) : ∫ g in D, ∑' i, Ψ (r i * g) ∂μ = 0 := by
  classical
  have := hr.countable
  have : Countable ι := (Prod.mk_left_injective (1 : κ)).countable
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · simp
  have : Countable κ := (Prod.mk_right_injective i0).countable
  have : Countable (Γ.subgroupOf N) := Function.Injective.countable
    (f := fun δ : Γ.subgroupOf N => (⟨δ.1.1, δ.2⟩ : Γ)) fun _ _ h => Subtype.ext (Subtype.ext (congrArg (·.1) h))
  obtain ⟨b, b0, bm, bi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have bm' : Measurable fun x => (b x : ℝ≥0∞) := bm.coe_nnreal_ennreal
  have c1 : Measurable fun p : H × N => p.2.1⁻¹ * p.1 := (by fun_prop : Continuous _).measurable
  have c2 : ∀ h : H, Measurable fun x : N => x.1⁻¹ * h := fun h => (by fun_prop : Continuous _).measurable
  set bt : H → ℝ≥0∞ := fun h => ∫⁻ e in E, b (e.1⁻¹ * h) ∂ν with hbt
  set q : H → ℝ≥0∞ := fun h => ∫⁻ x, b (x.1⁻¹ * h) ∂ν with hq
  have btm : Measurable bt := (bm'.comp c1).lintegral_prod_right'
  have qm : Measurable q := (bm'.comp c1).lintegral_prod_right'
  have sq : ∀ h, ∑' δ : Γ.subgroupOf N, bt (δ.1.1 * h) = q h := fun h => by
    rw [hq]; dsimp only
    rw [hE.lintegral_eq_tsum' (fun x : N => (b (x.1⁻¹ * h) : ℝ≥0∞))]
    refine tsum_congr fun δ => lintegral_congr fun e => ?_
    simp [Subgroup.smul_def, mul_assoc]
  have qN : ∀ u ∈ N, ∀ h, q (u * h) = q h := fun u hu h => by
    rw [hq]; dsimp only
    rw [← lintegral_mul_left_eq_self (fun x : N => (b (x.1⁻¹ * (u * h)) : ℝ≥0∞)) ⟨u, hu⟩]
    simp [mul_assoc]
  have q0 : ∀ h, q h ≠ 0 := fun h e => by
    replace e := (lintegral_eq_zero_iff (bm'.comp (c2 h))).1 e
    have : ∀ᵐ x ∂ν, False := e.mono fun x hx => (b0 _).ne' (by simpa using hx)
    rw [eventually_false_iff_eq_bot, ae_eq_bot] at this
    simp [this] at hE1
  set Q : H → ℝ≥0∞ := fun h => ∑' j, q (a j * h) with hQ
  have Qm : Measurable Q := Measurable.tsum fun j => qm.comp (measurable_const_mul _)
  have QN : ∀ u ∈ N, ∀ h, Q (u * h) = Q h := fun u hu h => tsum_congr fun j => by
    rw [← qN _ (ha j u hu) (a j * h)]; simp only [mul_assoc, inv_mul_cancel_left]
  have Qa : ∀ j h, Q (a j * h) = Q h := fun j h => by
    rw [hQ]; dsimp only
    rw [← (Equiv.mulRight j).tsum_eq fun j => q (a j * h)]
    simp only [Equiv.coe_mulRight, map_mul, mul_assoc]
  have Q0 : ∀ h, Q h ≠ 0 := fun h e => q0 _ (ENNReal.tsum_eq_zero.1 e 1)
  have eqv : ∀ p : (ι × κ) × Γ.subgroupOf N, (hr.equiv p).1 = p.2.1.1 * (a p.1.2 * r p.1.1) := fun _ => rfl
  have rs : ∀ (F : H → ℝ≥0∞) g, ∑' γ : Γ, F (γ.1 * g) =
      ∑' i, ∑' j, ∑' δ : Γ.subgroupOf N, F (δ.1.1 * (a j * (r i * g))) := fun F g => by
    rw [← hr.equiv.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_prod']
    simp only [eqv, mul_assoc]
  have un : ∀ F : H → ℝ≥0∞, Measurable F → ∫⁻ h, F h ∂μ = ∫⁻ g in D, ∑' γ : Γ, F (γ.1 * g) ∂μ := fun F hF => by
    rw [hD.lintegral_eq_tsum'']
    exact (lintegral_tsum fun γ : Γ => (hF.comp (measurable_const_mul γ.1)).aemeasurable).symm
  have fub : ∀ F : H → ℝ≥0∞, Measurable F → ∫⁻ h, bt h * F h ∂μ = ∫⁻ e in E, ∫⁻ h, b (e.1⁻¹ * h) * F h ∂μ ∂ν :=
    fun F hF => by
      rw [← lintegral_lintegral_swap ((bm'.comp c1).mul (hF.comp measurable_fst)).aemeasurable]
      exact lintegral_congr fun h => (lintegral_mul_const _ (bm'.comp (c2 h))).symm
  have hfin : ∫⁻ g in D, ∑' i, Q (r i * g) ∂μ ≠ ∞ := by
    have h1 := fub (fun _ => 1) measurable_const
    simp only [mul_one, lintegral_mul_left_eq_self (fun h => (b h : ℝ≥0∞)), lintegral_const,
      Measure.restrict_apply_univ, hE1] at h1
    rw [un _ btm] at h1
    simp only [rs, sq] at h1
    rw [h1]; exact (bi.trans ENNReal.one_lt_top).ne
  set ω : H → ℝ≥0∞ := fun h => bt h * (Q h)⁻¹ with hω
  have ωm : Measurable ω := btm.mul Qm.inv
  have sω : ∀ h, ∑' j, ∑' δ : Γ.subgroupOf N, ω (δ.1.1 * (a j * h)) = Q h * (Q h)⁻¹ := fun h => by
    simp only [hω, fun δ : Γ.subgroupOf N => QN _ δ.1.2, Qa, ENNReal.tsum_mul_right, sq]; rfl
  have sΨ : ∀ g, ∑' γ : Γ, ω (γ.1 * g) * ‖Ψ (γ.1 * g)‖ₑ ≤ ∑' i, ‖Ψ (r i * g)‖ₑ := fun g => by
    rw [rs (fun h => ω h * ‖Ψ h‖ₑ)]
    refine ENNReal.tsum_le_tsum fun i => ?_
    simp only [fun δ : Γ.subgroupOf N => hN _ δ.1.2 δ.2, hA, ENNReal.tsum_mul_right, sω]
    exact mul_le_of_le_one_left' (ENNReal.mul_inv_le_one _)
  have fin : ∫⁻ h, ω h * ‖Ψ h‖ₑ ∂μ ≠ ∞ := by
    rw [un (fun h => ω h * ‖Ψ h‖ₑ) (ωm.mul hΨ.enorm)]; exact ne_top_of_le_ne_top hL (lintegral_mono sΨ)
  have en : ∀ (x : ℝ≥0∞) (z : ℂ), ‖(x.toReal : ℂ) * z‖ₑ ≤ x * ‖z‖ₑ := fun x z => by
    rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_left ENNReal.ofReal_toReal_le _
  set m : H → ℂ := fun h => ((ω h).toReal : ℂ) * Ψ h with hm
  have mm : Measurable m := (Complex.measurable_ofReal.comp ωm.ennreal_toReal).mul hΨ
  have mi : Integrable m μ := ⟨mm.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun h => en _ _) fin.lt_top⟩
  have e1 : ∫ h, m h ∂μ = ∫ g in D, ∑' i, Ψ (r i * g) ∂μ := by
    have fl : ∑' γ : Γ, ∫⁻ g in D, ‖m (γ.1 * g)‖ₑ ∂μ ≠ ∞ := by
      have := hD.lintegral_eq_tsum'' fun h => ‖m h‖ₑ
      exact this ▸ mi.2.ne
    rw [hD.integral_eq_tsum'' m mi]
    refine (integral_tsum (fun γ : Γ => (mm.comp (measurable_const_mul γ.1)).aestronglyMeasurable) fl).symm.trans ?_
    refine integral_congr_ae ?_
    filter_upwards [ae_lt_top (Measurable.tsum fun i => Qm.comp (measurable_const_mul (r i))) hfin,
      ae_lt_top (Measurable.tsum fun i => (hΨ.comp (measurable_const_mul (r i))).enorm) hL] with g g1 g2
    have sm : Summable fun γ : Γ => m (γ.1 * g) := E6.summable_of_enorm (fun γ => en _ _) ((sΨ g).trans_lt g2).ne
    show ∑' γ : Γ, m (γ.1 * g) = _
    rw [← (Equiv.prodAssoc ι κ _).symm.trans hr.equiv |>.tsum_eq]
    refine (((Equiv.prodAssoc ι κ _).symm.trans hr.equiv).summable_iff.2 sm).tsum_prod.trans ?_
    refine tsum_congr fun i => ?_
    have s1 : ∑' p : κ × Γ.subgroupOf N, ω (p.2.1.1 * (a p.1 * (r i * g))) = 1 := by
      rw [ENNReal.tsum_prod', sω, ENNReal.mul_inv_cancel (Q0 _) ((ENNReal.le_tsum i).trans_lt g1).ne]
    simp only [Function.comp, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, eqv, hm, mul_assoc,
      fun δ : Γ.subgroupOf N => hN _ δ.1.2 δ.2, hA]
    rw [tsum_mul_right, ← Complex.ofReal_tsum, ← ENNReal.tsum_toReal_eq fun p =>
      ne_top_of_le_ne_top (s1 ▸ ENNReal.one_ne_top) (ENNReal.le_tsum
        (f := fun p : κ × Γ.subgroupOf N => ω (p.2.1.1 * (a p.1 * (r i * g)))) p), s1]
    simp
  rw [← e1]
  have : IsFiniteMeasure (ν.restrict E) := ⟨by simp [hE1]⟩
  set k : H → ℂ := fun h => (((Q h)⁻¹).toReal : ℂ) with hk
  have km : Measurable k := Complex.measurable_ofReal.comp Qm.inv.ennreal_toReal
  have bc : Measurable fun h => ((b h : ℝ) : ℂ) := Complex.measurable_ofReal.comp bm.coe_nnreal_real
  have c3 : Measurable fun p : N × H => p.1.1⁻¹ * p.2 := (by fun_prop : Continuous _).measurable
  have c4 : Measurable fun p : N × H => p.1.1 * p.2 := (by fun_prop : Continuous _).measurable
  have bd : ∫⁻ e in E, ∫⁻ h, ‖((b (e.1⁻¹ * h) : ℝ) : ℂ) * (k h * Ψ h)‖ₑ ∂μ ∂ν < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun e => lintegral_mono fun h => ?_)
      ((fub (fun h => (Q h)⁻¹ * ‖Ψ h‖ₑ) (Qm.inv.mul hΨ.enorm)).symm.le.trans_lt (by simpa only [hω, mul_assoc] using fin.lt_top))
    exact (en (b _) _).trans (mul_le_mul_right (en _ _) _)
  have G1 : Integrable (Function.uncurry fun (e : N) h => ((b (e.1⁻¹ * h) : ℝ) : ℂ) * (k h * Ψ h))
      ((ν.restrict E).prod μ) := by
    have ms := (bc.comp c3).mul ((km.mul hΨ).comp measurable_snd)
    exact ⟨ms.aestronglyMeasurable, (lintegral_prod _ ms.enorm.aemeasurable).trans_lt bd⟩
  have sh : ∀ (e : N) h, ((b (e.1⁻¹ * (e.1 * h)) : ℝ) : ℂ) * (k (e.1 * h) * Ψ (e.1 * h)) =
      (b h : ℝ) * k h * Ψ (e.1 * h) := fun e h => by simp only [hk, QN _ e.2, inv_mul_cancel_left, mul_assoc]
  have G2 : Integrable (Function.uncurry fun (e : N) h => ((b h : ℝ) : ℂ) * k h * Ψ (e.1 * h))
      ((ν.restrict E).prod μ) := by
    have ms := ((bc.mul km).comp measurable_snd).mul (hΨ.comp c4)
    refine ⟨ms.aestronglyMeasurable, (lintegral_prod _ ms.enorm.aemeasurable).trans_lt (lt_of_eq_of_lt ?_ bd)⟩
    refine lintegral_congr fun e => ?_
    rw [← lintegral_mul_left_eq_self (fun h => ‖((b (e.1⁻¹ * h) : ℝ) : ℂ) * (k h * Ψ h)‖ₑ) e.1]
    simp only [sh]; rfl
  calc ∫ h, m h ∂μ = ∫ h, ∫ e in E, ((b (e.1⁻¹ * h) : ℝ) : ℂ) * (k h * Ψ h) ∂ν ∂μ := by
        refine integral_congr_ae (.of_forall fun h => ?_)
        dsimp only
        rw [integral_mul_const, integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun _ => NNReal.coe_nonneg _) (bm.coe_nnreal_real.comp (c2 h)).aestronglyMeasurable]
        simp [hm, hω, hk, hbt, mul_assoc]
    _ = ∫ e in E, ∫ h, ((b h : ℝ) : ℂ) * k h * Ψ (e.1 * h) ∂μ ∂ν := by
        rw [← integral_integral_swap G1]
        refine integral_congr_ae (.of_forall fun e => ?_)
        dsimp only
        rw [← integral_mul_left_eq_self (fun h => ((b (e.1⁻¹ * h) : ℝ) : ℂ) * (k h * Ψ h)) e.1]
        simp only [sh]
    _ = 0 := by
        rw [integral_integral_swap G2]
        simp only [integral_const_mul, h0, mul_zero, integral_zero]
end EisensteinContinuation.C

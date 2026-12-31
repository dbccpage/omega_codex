import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.AbstractUnfolding
section
open MeasureTheory Filter Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer.AbstractUnfolding
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsMulLeftInvariant] [SFinite μ]

theorem fd_unique {G : Subgroup H} [Countable G] {s : Set H} (h : IsFundamentalDomain G s μ) :
    ∀ᵐ x ∂μ, ∃! g : G, g • x ∈ s := by
  have h2 : ∀ᵐ x ∂μ, ∀ p : G × G, p.1 ≠ p.2 → ¬ (p.1 • x ∈ s ∧ p.2 • x ∈ s) := by
    refine ae_all_iff.2 fun p => ?_
    by_cases hp : p.1 = p.2
    · exact ae_of_all _ fun _ h => absurd hp h
    · have e : μ ((p.1⁻¹ • s) ∩ (p.2⁻¹ • s)) = 0 := h.aedisjoint (fun e => hp (inv_injective e))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 e] with x hx _ hh
      exact hx ⟨mem_inv_smul_set_iff.2 hh.1, mem_inv_smul_set_iff.2 hh.2⟩
  filter_upwards [h.ae_covers, h2] with x ⟨g, hg⟩ hx
  exact ⟨g, hg, fun g' hg' => by_contra fun ne => hx (g', g) ne ⟨hg', hg⟩⟩

theorem fd_meas {G : Subgroup H} [Countable G] {s : Set H} (h : IsFundamentalDomain G s μ) :
    ∃ t, MeasurableSet t ∧ IsFundamentalDomain G t μ := by
  obtain ⟨t, ht, hm, e⟩ := h.nullMeasurableSet.exists_measurable_superset_ae_eq
  have hd : μ (t \ s) = 0 := (ae_eq_set.1 e).1
  refine ⟨t, hm, IsFundamentalDomain.mk'' hm.nullMeasurableSet
    (h.ae_covers.mono fun x ⟨g, hg⟩ => ⟨g, ht hg⟩) (fun g hg => ?_)
    (fun g => (measurePreserving_smul g μ).quasiMeasurePreserving)⟩
  have h1 : μ (g • s ∩ s) = 0 := by
    have := h.aedisjoint (i := g) (j := 1) hg
    simpa [AEDisjoint] using this
  have h2 : μ (g • (t \ s)) = 0 := by rw [measure_smul]; exact hd
  refine measure_mono_null (fun x hx => ?_) (measure_union_null (measure_union_null h1 h2) hd)
  obtain ⟨hx1, hx2⟩ := hx
  rw [mem_smul_set_iff_inv_smul_mem] at hx1
  by_cases a : x ∈ s
  · by_cases b : g⁻¹ • x ∈ s
    · exact Or.inl (Or.inl ⟨mem_smul_set_iff_inv_smul_mem.2 b, a⟩)
    · exact Or.inl (Or.inr (mem_smul_set_iff_inv_smul_mem.2 ⟨hx1, b⟩))
  · exact Or.inr ⟨hx2, a⟩

def infEq (Γ N : Subgroup H) : ↥(Γ ⊓ N) ≃ ↥(Γ.subgroupOf N) where
  toFun δ := ⟨⟨δ.1, (Subgroup.mem_inf.1 δ.2).2⟩, Subgroup.mem_subgroupOf.2 (Subgroup.mem_inf.1 δ.2).1⟩
  invFun δ := ⟨δ.1.1, Subgroup.mem_inf.2 ⟨Subgroup.mem_subgroupOf.1 δ.2, δ.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance infCount (Γ N : Subgroup H) [Countable Γ] : Countable ↥(Γ ⊓ N) :=
  Function.Injective.countable (f := fun x : ↥(Γ ⊓ N) => (⟨x.1, (Subgroup.mem_inf.1 x.2).1⟩ : Γ))
    fun a b e => Subtype.ext (by simpa using congrArg Subtype.val e)
def repsEq {Γ N : Subgroup H} {ι : Type} {r : ι → H} (hr : RepsOf Γ N r) : ι × ↥(Γ ⊓ N) ≃ Γ :=
  (Equiv.prodCongr (Equiv.refl ι) (infEq Γ N)).trans hr.equiv
theorem repsEq_val {Γ N : Subgroup H} {ι : Type} {r : ι → H} (hr : RepsOf Γ N r) (p : ι × ↥(Γ ⊓ N)) :
    (repsEq hr p).1 = p.2.1 * r p.1 := rfl

theorem maj {Γ N : Subgroup H} [Countable Γ] {ι : Type} {r : ι → H} (hr : RepsOf Γ N r) {DN : Set H}
    (hDN : IsFundamentalDomain (Γ ⊓ N : Subgroup H) DN μ) {f : H → ℝ≥0∞} (hf : Measurable f)
    (hfN : ∀ δ ∈ Γ ⊓ N, ∀ y, f (δ * y) = f y) {S : Set H} (hS : MeasurableSet S) {cnt : ℝ≥0∞}
    (hc : ∀ y, ∑' γ : Γ, S.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1⁻¹ * y) ≤ cnt) :
    ∑' i, ∫⁻ y in S, f (r i * y) ∂μ ≤ cnt * ∫⁻ y in DN, f y ∂μ := by
  have := hr.countable
  have hi : Measurable (S.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hS
  have e1 : ∀ i, ∫⁻ y in S, f (r i * y) ∂μ =
      ∫⁻ y, S.indicator (fun _ => 1) ((r i)⁻¹ * y) * f y ∂μ := fun i => by
    rw [← lintegral_indicator hS,
      ← lintegral_mul_left_eq_self (fun y => S.indicator (fun _ => (1 : ℝ≥0∞)) ((r i)⁻¹ * y) * f y) (r i)]
    refine lintegral_congr fun y => ?_
    simp only [inv_mul_cancel_left]
    by_cases hy : y ∈ S <;> simp [hy]
  have hm : ∀ i, Measurable fun y => S.indicator (fun _ => (1 : ℝ≥0∞)) ((r i)⁻¹ * y) * f y :=
    fun i => (hi.comp (measurable_const_mul _)).mul hf
  simp only [e1]
  rw [← lintegral_tsum fun i => (hm i).aemeasurable, hDN.lintegral_eq_tsum'',
    ← lintegral_tsum (f := fun (δ : ↥(Γ ⊓ N)) x => ∑' i, S.indicator (fun _ => (1 : ℝ≥0∞)) ((r i)⁻¹ * (δ • x)) * f (δ • x))
      fun δ => ((Measurable.ennreal_tsum hm).comp (measurable_const_smul δ)).aemeasurable,
    ← lintegral_const_mul _ hf]
  refine lintegral_mono fun y => ?_
  simp only [Subgroup.smul_def, smul_eq_mul]
  have e2 : ∀ δ : ↥(Γ ⊓ N), ∑' i, S.indicator (fun _ => (1 : ℝ≥0∞)) ((r i)⁻¹ * (δ.1 * y)) * f (δ.1 * y) =
      (∑' i, S.indicator (fun _ => (1 : ℝ≥0∞)) ((r i)⁻¹ * (δ.1 * y))) * f y := fun δ => by
    rw [hfN δ.1 δ.2, ENNReal.tsum_mul_right]
  simp only [e2, ENNReal.tsum_mul_right]
  have e3 : (∑' (δ : ↥(Γ ⊓ N)) (i : ι), S.indicator (fun _ => (1 : ℝ≥0∞)) ((r i)⁻¹ * (δ.1 * y))) =
      ∑' γ : Γ, S.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1⁻¹ * y) := by
    rw [← (Equiv.inv ↥(Γ ⊓ N)).tsum_eq, ENNReal.tsum_comm, ← ENNReal.tsum_prod, ← (repsEq hr).tsum_eq]
    refine tsum_congr fun p => ?_
    simp only [repsEq_val, Equiv.inv_apply, mul_inv_rev, mul_assoc]
    rfl
  rw [e3]; gcongr; exact hc y

theorem unfold {Γ N : Subgroup H} [Countable Γ] {ι : Type} {r : ι → H} (hr : RepsOf Γ N r) {D DN : Set H}
    (hD : IsFundamentalDomain Γ D μ) (hDN : IsFundamentalDomain (Γ ⊓ N : Subgroup H) DN μ) (hDNm : MeasurableSet DN)
    {w φ : H → ℂ} (hi : IntegrableOn (fun g => w g * φ g) DN μ)
    (hwN : ∀ δ ∈ Γ ⊓ N, ∀ y, w (δ * y) = w y) (hφ : ∀ γ ∈ Γ, ∀ y, φ (γ * y) = φ y) :
    ∫ g in D, (∑' i, w (r i * g)) * φ g ∂μ = ∫ g in DN, w g * φ g ∂μ := by
  have := hr.countable
  set F := DN.indicator fun g => w g * φ g with hFd
  have hF : Integrable F μ := hi.integrable_indicator hDNm
  have hFm : ∀ γ : Γ, AEStronglyMeasurable (fun g => F (γ • g)) (μ.restrict D) := fun γ =>
    (hF.1.comp_measurePreserving (measurePreserving_smul γ μ)).restrict
  rw [← integral_indicator hDNm, hD.integral_eq_tsum'' F hF, ← integral_tsum hFm ?fin]
  case fin =>
    rw [← hD.lintegral_eq_tsum'' fun g => ‖F g‖ₑ]; exact hF.2.ne
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  have hP : ∀ᵐ g ∂μ, ∀ i, ∃! δ : ↥(Γ ⊓ N), δ • (r i * g) ∈ DN := ae_all_iff.2 fun i =>
    (measurePreserving_mul_left μ (r i)).quasiMeasurePreserving.ae (fd_unique hDN)
  filter_upwards [hP] with g hg
  choose d hd hdu using hg
  rw [← (repsEq hr).tsum_eq]
  have hinj : Function.Injective fun i => (i, d i) := fun a b e => congrArg Prod.fst e
  rw [← hinj.tsum_eq (f := fun p => F ((repsEq hr) p • g)) ?supp, ← tsum_mul_right]
  case supp =>
    intro p hp
    refine ⟨p.1, Prod.ext rfl (hdu p.1 p.2 ?_).symm⟩
    by_contra hc
    apply hp
    simp only [hFd, Subgroup.smul_def, smul_eq_mul, repsEq_val, mul_assoc] at hc ⊢
    exact indicator_of_notMem hc _
  refine tsum_congr fun i => ?_
  have hm : ((repsEq hr) (i, d i)).1 * g ∈ DN := by
    simpa only [repsEq_val, Subgroup.smul_def, smul_eq_mul, mul_assoc] using hd i
  simp only [hFd, Subgroup.smul_def, smul_eq_mul]
  rw [indicator_of_mem hm, repsEq_val, mul_assoc, hwN _ (d i).2]
  show w (r i * g) * φ g = w (r i * g) * φ ((d i).1 * (r i * g))
  rw [← mul_assoc, hφ _ (mul_mem (Subgroup.mem_inf.1 (d i).2).1 (hr.1 i))]
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open MeasureTheory Filter Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingAverage
open SymplecticTransfer.AbstractUnfolding UnitaryConverseTheorem.FundamentalDomainUnfolding
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsMulLeftInvariant] [SFinite μ] {Γ N : Subgroup H} [Countable Γ]
  {ν : Measure N} [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [SFinite ν] [ν.IsInvInvariant] {F : Set N} {DN : Set H}

def sF (DN : Set H) (ν : Measure N) (g : H) : ℝ≥0∞ := ∫⁻ x, DN.indicator (fun _ => (1 : ℝ≥0∞)) (x.1 * g) ∂ν

theorem meas_mul : Measurable fun p : N × H => p.1.1 * p.2 := by
  have : Continuous fun p : N × H => p.1.1 * p.2 := by fun_prop
  exact this.measurable

theorem measurable_sF (hDNm : MeasurableSet DN) : Measurable (sF DN ν) :=
  ((measurable_const.indicator hDNm).comp meas_mul).lintegral_prod_left'

theorem sF_subgroup_mul (y : N) (g : H) : sF DN ν (y.1 * g) = sF DN ν g := by
  unfold sF
  rw [← lintegral_mul_right_eq_self (fun x : N => DN.indicator (fun _ => (1 : ℝ≥0∞)) (x.1 * g)) y]
  simp only [Subgroup.coe_mul, mul_assoc]

theorem lintegral_fundamentalDomain_unfold (hF : IsFundamentalDomain (Γ.subgroupOf N) F ν)
    (hDN : IsFundamentalDomain (Γ ⊓ N : Subgroup H) DN μ) (hDNm : MeasurableSet DN) {G : H → ℝ≥0∞} (hG : Measurable G)
    (hGi : ∀ δ ∈ Γ ⊓ N, ∀ y, G (δ * y) = G y) :
    ∫⁻ g in DN, ∫⁻ e in F, G (e.1 * g) ∂ν ∂μ = ∫⁻ g in DN, G g * sF DN ν g ∂μ := by
  set ind := DN.indicator (fun _ => (1 : ℝ≥0∞)) with hind
  have hi : Measurable ind := measurable_const.indicator hDNm
  have hGm : Measurable fun p : H × N => G (p.2.1 * p.1) := hG.comp (meas_mul.comp measurable_swap)
  have hm2 : Measurable fun p : N × H => ind (p.1.1⁻¹ * p.2) * G p.2 :=
    (hi.comp meas_inv_mul).mul (hG.comp measurable_snd)
  have e1 : ∀ e : N, ∫⁻ g in DN, G (e.1 * g) ∂μ = ∫⁻ g, ind (e.1⁻¹ * g) * G g ∂μ := fun e => by
    rw [← lintegral_indicator hDNm,
      ← lintegral_mul_left_eq_self (fun g => ind (e.1⁻¹ * g) * G g) e.1]
    refine lintegral_congr fun g => ?_
    simp only [inv_mul_cancel_left, hind]
    by_cases hg : g ∈ DN <;> simp [hg]
  have hv : Measurable fun g => ∫⁻ e in F, ind (e.1⁻¹ * g) ∂ν :=
    (hi.comp meas_inv_mul).lintegral_prod_left'
  set P : H → ℝ≥0∞ := fun g => (∫⁻ e in F, ind (e.1⁻¹ * g) ∂ν) * G g with hPd
  have hP : Measurable P := hv.mul hG
  calc ∫⁻ g in DN, ∫⁻ e in F, G (e.1 * g) ∂ν ∂μ
      = ∫⁻ e in F, ∫⁻ g in DN, G (e.1 * g) ∂μ ∂ν :=
        lintegral_lintegral_swap (f := fun g (e : N) => G (e.1 * g)) hGm.aemeasurable
    _ = ∫⁻ e in F, ∫⁻ g, ind (e.1⁻¹ * g) * G g ∂μ ∂ν := by simp only [e1]
    _ = ∫⁻ g, ∫⁻ e in F, ind (e.1⁻¹ * g) * G g ∂ν ∂μ :=
        lintegral_lintegral_swap (f := fun (e : N) g => ind (e.1⁻¹ * g) * G g) hm2.aemeasurable
    _ = ∫⁻ g, P g ∂μ := by
        refine lintegral_congr fun g => ?_
        exact lintegral_mul_const _ ((hi.comp meas_inv_mul).comp measurable_prodMk_right)
    _ = ∫⁻ g in DN, ∑' δ : ↥(Γ ⊓ N), P (δ • g) ∂μ := by
        rw [hDN.lintegral_eq_tsum'', ← lintegral_tsum (f := fun (δ : ↥(Γ ⊓ N)) g => P (δ • g))
          fun δ => (hP.comp (measurable_const_smul δ)).aemeasurable]
    _ = ∫⁻ g in DN, G g * sF DN ν g ∂μ := by
        refine lintegral_congr fun g => ?_
        have e2 : ∀ δ : ↥(Γ ⊓ N), P (δ • g) = (∫⁻ e in F, ind (e.1⁻¹ * (δ.1 * g)) ∂ν) * G g := fun δ => by
          simp only [hPd, Subgroup.smul_def, smul_eq_mul]; rw [hGi δ.1 δ.2]
        simp only [e2]
        rw [ENNReal.tsum_mul_right, mul_comm]
        congr 1
        exact ((infEq Γ N).tsum_eq (fun d => ∫⁻ e in F, ind (e.1⁻¹ * (d.1.1 * g)) ∂ν)).trans (fd_lsum hF ind g)

theorem s_one (hF : IsFundamentalDomain (Γ.subgroupOf N) F ν) (hF1 : ν F = 1)
    (hDN : IsFundamentalDomain (Γ ⊓ N : Subgroup H) DN μ) (hDNm : MeasurableSet DN) {w : H → ℂ} {χ : N → ℂ}
    (hw : Measurable w) (hχ1 : ∀ x, ‖χ x‖ = 1) (hwχ : ∀ (x : N) g, w (x.1 * g) = χ x * w g)
    (hwi : ∫⁻ g in DN, ‖w g‖ₑ ∂μ ≠ ∞) : ∀ᵐ g ∂μ.restrict DN, w g ≠ 0 → sF DN ν g = 1 := by
  have hs := measurable_sF (ν := ν) hDNm
  have ha : ∀ (x : N) g, ‖w (x.1 * g)‖ₑ = ‖w g‖ₑ := fun x g => by
    have : ‖χ x‖ₑ = 1 := by rw [← ofReal_norm, hχ1]; simp
    rw [hwχ, enorm_mul, this, one_mul]
  have key : ∀ B, MeasurableSet B → ∫⁻ g in DN, (sF DN ν ⁻¹' B).indicator (fun g => ‖w g‖ₑ) g ∂μ =
      ∫⁻ g in DN, (sF DN ν ⁻¹' B).indicator (fun g => ‖w g‖ₑ) g * sF DN ν g ∂μ := fun B hB => by
    have hGm : Measurable ((sF DN ν ⁻¹' B).indicator (fun g => ‖w g‖ₑ)) := hw.enorm.indicator (hs hB)
    have hGN : ∀ (x : N) g, (sF DN ν ⁻¹' B).indicator (fun g => ‖w g‖ₑ) (x.1 * g) =
        (sF DN ν ⁻¹' B).indicator (fun g => ‖w g‖ₑ) g := fun x g => by
      have hmem : x.1 * g ∈ sF DN ν ⁻¹' B ↔ g ∈ sF DN ν ⁻¹' B := by rw [mem_preimage, mem_preimage, sF_subgroup_mul]
      by_cases h : g ∈ sF DN ν ⁻¹' B
      · rw [indicator_of_mem h, indicator_of_mem (hmem.2 h), ha]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.1 h)]
    rw [← lintegral_fundamentalDomain_unfold hF hDN hDNm hGm (fun δ hδ y => hGN ⟨δ, (Subgroup.mem_inf.1 hδ).2⟩ y)]
    simp only [hGN, lintegral_const, Measure.restrict_apply_univ, hF1, mul_one]
  have fin : ∀ B, ∫⁻ g in DN, (sF DN ν ⁻¹' B).indicator (fun g => ‖w g‖ₑ) g ∂μ ≠ ∞ := fun B =>
    ne_top_of_le_ne_top hwi (lintegral_mono fun g => indicator_le_self _ _ g)
  have hup := ae_eq_of_ae_le_of_lintegral_le (μ := μ.restrict DN)
    (f := (sF DN ν ⁻¹' Ioi 1).indicator (fun g => ‖w g‖ₑ))
    (g := fun g => (sF DN ν ⁻¹' Ioi 1).indicator (fun g => ‖w g‖ₑ) g * sF DN ν g)
    (ae_of_all _ fun g => by
      by_cases h : g ∈ sF DN ν ⁻¹' Ioi 1
      · exact le_mul_of_one_le_right' (le_of_lt h)
      · simp [h]) (fin _)
    ((hw.enorm.indicator (hs measurableSet_Ioi)).mul hs).aemeasurable (key _ measurableSet_Ioi).ge
  have hdn := ae_eq_of_ae_le_of_lintegral_le (μ := μ.restrict DN)
    (g := (sF DN ν ⁻¹' Iio 1).indicator (fun g => ‖w g‖ₑ))
    (f := fun g => (sF DN ν ⁻¹' Iio 1).indicator (fun g => ‖w g‖ₑ) g * sF DN ν g)
    (ae_of_all _ fun g => by
      by_cases h : g ∈ sF DN ν ⁻¹' Iio 1
      · exact mul_le_of_le_one_right' (le_of_lt h)
      · simp [h]) (by rw [← key _ measurableSet_Iio]; exact fin _)
    (hw.enorm.indicator (hs measurableSet_Iio)).aemeasurable (key _ measurableSet_Iio).le
  filter_upwards [hup, hdn] with g h1 h2 hw0
  have ha0 : ‖w g‖ₑ ≠ 0 := enorm_ne_zero.2 hw0
  have cancel : ∀ t, ‖w g‖ₑ * t = ‖w g‖ₑ → t = 1 := fun t ht =>
    (ENNReal.mul_right_inj ha0 enorm_ne_top).1 (by rw [ht, mul_one])
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : g ∈ sF DN ν ⁻¹' Iio 1 := h
    simp only [indicator_of_mem hm] at h2
    exact hne (cancel _ h2)
  · have hm : g ∈ sF DN ν ⁻¹' Ioi 1 := h
    simp only [indicator_of_mem hm] at h1
    exact hne (cancel _ h1.symm)

set_option warn.classDefReducibility false in
def invariantMeasurableSpace₂ (Δ : Subgroup H) : MeasurableSpace H where
  MeasurableSet' A := MeasurableSet A ∧ ∀ δ ∈ Δ, ∀ y, δ * y ∈ A ↔ y ∈ A
  measurableSet_empty := ⟨.empty, by simp⟩
  measurableSet_compl A h := ⟨h.1.compl, fun δ hδ y => not_congr (h.2 δ hδ y)⟩
  measurableSet_iUnion f h := ⟨.iUnion fun i => (h i).1, fun δ hδ y => by
    simp only [mem_iUnion]; exact exists_congr fun i => (h i).2 δ hδ y⟩

theorem avg (hF : IsFundamentalDomain (Γ.subgroupOf N) F ν) (hF1 : ν F = 1)
    (hDN : IsFundamentalDomain (Γ ⊓ N : Subgroup H) DN μ) (hDNm : MeasurableSet DN) {w φ : H → ℂ} {χ : N → ℂ}
    (hw : Measurable w) (hφ : Measurable φ) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (hχ : Measurable χ) (hχ1 : ∀ x, ‖χ x‖ = 1)
    (hwχ : ∀ (x : N) g, w (x.1 * g) = χ x * w g) (hχΓ : ∀ x : N, x.1 ∈ Γ → χ x = 1)
    (hφΓ : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (hwi : ∫⁻ g in DN, ‖w g‖ₑ ∂μ ≠ ∞) :
    ∫ g in DN, w g * φ g ∂μ = ∫ g in DN, w g * ∫ e in F, φ (e.1 * g) * χ e ∂ν ∂μ := by
  have hsone := s_one hF hF1 hDN hDNm hw hχ1 hwχ hwi
  set W : Set H := (w ⁻¹' {0})ᶜ with hWd
  have hW : MeasurableSet W := (hw (measurableSet_singleton 0)).compl
  have memW : ∀ g, g ∈ W ↔ w g ≠ 0 := fun g => by simp [hWd]
  have hχ0 : ∀ x, χ x ≠ 0 := fun x h => by simpa [h] using hχ1 x
  have hWN : ∀ (x : N) g, x.1 * g ∈ W ↔ g ∈ W := fun x g => by
    rw [memW, memW, hwχ]; simp [hχ0 x]
  set f : H → ℂ := fun g => w g * φ g with hfd
  have fm : Measurable f := hw.mul hφ
  have hfi : ∀ δ ∈ (Γ ⊓ N : Subgroup H), ∀ y, f (δ * y) = f y := fun δ hδ y => by
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hδ
    have e : w (δ * y) = w y := by
      have := hwχ ⟨δ, h2⟩ y
      rw [hχΓ ⟨δ, h2⟩ h1, one_mul] at this
      exact this
    simp only [hfd, e, hφΓ δ h1]
  have hm : invariantMeasurableSpace₂ (Γ ⊓ N : Subgroup H) ≤ ‹MeasurableSpace H› := fun A h => h.1
  have hfs : StronglyMeasurable[invariantMeasurableSpace₂ (Γ ⊓ N : Subgroup H)] f := by
    have : Measurable[invariantMeasurableSpace₂ (Γ ⊓ N : Subgroup H)] f := fun B hB =>
      ⟨fm hB, fun δ hδ y => by simp only [mem_preimage, hfi δ hδ y]⟩
    exact this.stronglyMeasurable
  set ρ := (μ.restrict DN).restrict W with hρ
  have hFfin : IsFiniteMeasure (ν.restrict F) := ⟨by simp [hF1]⟩
  have htrim : (((ν.restrict F).prod ρ).map fun p : N × H => p.1.1 * p.2).trim hm = ρ.trim hm := by
    refine @Measure.ext _ (invariantMeasurableSpace₂ (Γ ⊓ N : Subgroup H)) _ _ fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, Measure.map_apply meas_mul hA.1,
      Measure.prod_apply_symm (meas_mul hA.1)]
    have hAW : MeasurableSet (A ∩ W) := hA.1.inter hW
    set G : H → ℝ≥0∞ := (A ∩ W).indicator 1 with hGd
    have hGm : Measurable G := measurable_one.indicator hAW
    have hGi : ∀ δ ∈ (Γ ⊓ N : Subgroup H), ∀ y, G (δ * y) = G y := fun δ hδ y => by
      have h3 : δ * y ∈ A ∩ W ↔ y ∈ A ∩ W :=
        and_congr (hA.2 δ hδ y) (hWN ⟨δ, (Subgroup.mem_inf.1 hδ).2⟩ y)
      by_cases h : y ∈ A ∩ W
      · rw [hGd, indicator_of_mem h, indicator_of_mem (h3.2 h)]; rfl
      · rw [hGd, indicator_of_notMem h, indicator_of_notMem (mt h3.1 h)]
    have l : ∫⁻ y, (ν.restrict F) ((fun x : N => (x, y)) ⁻¹' ((fun p : N × H => p.1.1 * p.2) ⁻¹' A)) ∂ρ =
        ∫⁻ g in DN, ∫⁻ e in F, G (e.1 * g) ∂ν ∂μ := by
      rw [hρ, ← lintegral_indicator hW]
      refine lintegral_congr fun g => ?_
      have hS : MeasurableSet ((fun x : N => (x, g)) ⁻¹' ((fun p : N × H => p.1.1 * p.2) ⁻¹' A)) :=
        measurable_prodMk_right (meas_mul hA.1)
      by_cases hg : g ∈ W
      · rw [indicator_of_mem hg, ← lintegral_indicator_one hS]
        refine lintegral_congr fun e => ?_
        by_cases he : e.1 * g ∈ A
        · have h1 : e ∈ (fun x : N => (x, g)) ⁻¹' ((fun p : N × H => p.1.1 * p.2) ⁻¹' A) := he
          have h2 : e.1 * g ∈ A ∩ W := ⟨he, (hWN e g).2 hg⟩
          rw [indicator_of_mem h1, hGd, indicator_of_mem h2]; rfl
        · have h1 : e ∉ (fun x : N => (x, g)) ⁻¹' ((fun p : N × H => p.1.1 * p.2) ⁻¹' A) := he
          have h2 : e.1 * g ∉ A ∩ W := fun h => he h.1
          rw [indicator_of_notMem h1, hGd, indicator_of_notMem h2]
      · rw [indicator_of_notMem hg]
        have : ∀ e : N, G (e.1 * g) = 0 := fun e =>
          indicator_of_notMem (fun h => hg ((hWN e g).1 h.2)) _
        simp [this]
    have r : ρ A = ∫⁻ g in DN, G g * sF DN ν g ∂μ := by
      rw [hρ, Measure.restrict_apply hA.1, ← lintegral_indicator_one hAW]
      refine lintegral_congr_ae ?_
      filter_upwards [hsone] with g hg
      by_cases h : g ∈ A ∩ W
      · rw [hGd, indicator_of_mem h, hg ((memW g).1 h.2)]; simp
      · rw [hGd, indicator_of_notMem h]; simp
    rw [l, r, lintegral_fundamentalDomain_unfold hF hDN hDNm hGm hGi]
  have hwint : Integrable w (μ.restrict DN) := ⟨hw.aestronglyMeasurable, lt_top_iff_ne_top.2 hwi⟩
  have hint : Integrable (fun p : N × H => f (p.1.1 * p.2)) ((ν.restrict F).prod ρ) := by
    have hb : Integrable (fun p : N × H => ‖w p.2‖ * C) ((ν.restrict F).prod ρ) :=
      ((hwint.restrict (s := W)).norm.mul_const C).comp_snd _
    refine hb.mono' (fm.comp meas_mul).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have : ‖w (p.1.1 * p.2)‖ = ‖w p.2‖ := by rw [hwχ, norm_mul, hχ1, one_mul]
    simp only [hfd, norm_mul, this]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have e3 : ∫ x, f x ∂(((ν.restrict F).prod ρ).map fun p : N × H => p.1.1 * p.2) =
      ∫ p, f (p.1.1 * p.2) ∂((ν.restrict F).prod ρ) :=
    integral_map meas_mul.aemeasurable fm.aestronglyMeasurable
  have e4 : ∫ x, f x ∂(((ν.restrict F).prod ρ).map fun p : N × H => p.1.1 * p.2) = ∫ x, f x ∂ρ := by
    rw [integral_trim hm hfs, htrim, ← integral_trim hm hfs]
  rw [integral_prod_symm _ hint] at e3
  have e5 : ∫ g, f g ∂ρ = ∫ g in DN, f g ∂μ := by
    rw [hρ, ← integral_indicator hW]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    by_cases hg : g ∈ W
    · exact indicator_of_mem hg _
    · have : w g = 0 := by_contra fun h => hg ((memW g).2 h)
      rw [indicator_of_notMem hg]; simp [hfd, this]
  have e6 : ∫ g in DN, w g * ∫ e in F, φ (e.1 * g) * χ e ∂ν ∂μ = ∫ g, ∫ e in F, f (e.1 * g) ∂ν ∂ρ := by
    rw [hρ, ← integral_indicator hW]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    by_cases hg : g ∈ W
    · rw [indicator_of_mem hg]
      show w g * _ = _
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun e => ?_)
      simp only [hfd, hwχ]; ring
    · have : w g = 0 := by_contra fun h => hg ((memW g).2 h)
      rw [indicator_of_notMem hg]; simp [this]
  rw [e6, ← e3, e4, e5]

end UnitaryConverseTheorem.UnfoldingAverage
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingRepresentatives
open SymplecticTransfer.AbstractUnfolding UnitaryConverseTheorem.FundamentalDomainUnfolding
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsMulLeftInvariant] [SFinite μ]

structure P (μ : Measure H) (Γ N : Subgroup H) {ι : Type} (r : ι → H) (DN : Set H) (w α : H → ℂ) (ht : H → ℝ) : Prop where
  hr : RepsOf Γ N r
  hDN : IsFundamentalDomain (Γ ⊓ N : Subgroup H) DN μ
  wc : Continuous w
  wN : ∀ δ ∈ Γ ⊓ N, ∀ g, w (δ * g) = w g
  wi : ∫⁻ g in DN, ‖w g‖ₑ ∂μ ≠ ⊤
  ac : Continuous α
  as : HasCompactSupport α
  cv : ∀ g, ∫ x, α x * w (g * x) ∂μ = w g
  cnt : ∀ S : Set H, IsCompact S → ∃ C e : ℝ, 0 ≤ C ∧ ∀ g y : H,
    ∑' γ : Γ, {x | g⁻¹ * x ∈ S}.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1⁻¹ * y) ≤ ENNReal.ofReal (C * ht g ^ e)

theorem shift (f : H → ℝ≥0∞) {Ω : Set H} (hΩ : MeasurableSet Ω) (g : H) :
    ∫⁻ x in Ω, f (g * x) ∂μ = ∫⁻ y in {y | g⁻¹ * y ∈ Ω}, f y ∂μ := by
  have hm : MeasurableSet {y | g⁻¹ * y ∈ Ω} := measurable_const_mul g⁻¹ hΩ
  rw [← lintegral_indicator hΩ, ← lintegral_indicator hm,
    ← lintegral_mul_left_eq_self (fun y => {y | g⁻¹ * y ∈ Ω}.indicator f y) g]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ Ω
  · rw [indicator_of_mem h, indicator_of_mem (show g * x ∈ {y | g⁻¹ * y ∈ Ω} by simpa using h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show g * x ∉ {y | g⁻¹ * y ∈ Ω} by simpa using h)]

theorem pt_bd {w α : H → ℂ} (hcv : ∀ g, ∫ x, α x * w (g * x) ∂μ = w g) {Ω : Set H} (hΩ : MeasurableSet Ω)
    (hs : ∀ x, x ∉ Ω → α x = 0) {c : ℝ≥0∞} (hc : ∀ x, ‖α x‖ₑ ≤ c) (hct : c ≠ ⊤) (g : H) :
    ‖w g‖ₑ ≤ c * ∫⁻ x in Ω, ‖w (g * x)‖ₑ ∂μ := by
  rw [← lintegral_const_mul' c _ hct, ← lintegral_indicator hΩ]
  conv_lhs => rw [← hcv g]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
  by_cases h : x ∈ Ω
  · rw [indicator_of_mem h, enorm_mul]
    exact mul_le_mul' (hc x) le_rfl
  · simp [hs x h]

variable {Γ N : Subgroup H} [Countable Γ] {ι : Type} {r : ι → H} {DN : Set H} {w α : H → ℂ} {ht : H → ℝ}

theorem wm (p : P μ Γ N r DN w α ht) : Measurable fun y => ‖w y‖ₑ := p.wc.enorm.measurable

theorem sum_loc (p : P μ Γ N r DN w α ht) {K : Set H} (hK : IsCompact K) : ∃ C e : ℝ, 0 ≤ C ∧ ∀ g,
    ∑' i, ∫⁻ x in K, ‖w (r i * (g * x))‖ₑ ∂μ ≤ ENNReal.ofReal (C * ht g ^ e) * ∫⁻ y in DN, ‖w y‖ₑ ∂μ := by
  obtain ⟨C, e, hC, h⟩ := p.cnt K hK
  refine ⟨C, e, hC, fun g => ?_⟩
  have hKm := hK.isClosed.measurableSet
  have hm : MeasurableSet {y | g⁻¹ * y ∈ K} := measurable_const_mul g⁻¹ hKm
  have e1 : ∀ i, ∫⁻ x in K, ‖w (r i * (g * x))‖ₑ ∂μ = ∫⁻ y in {y | g⁻¹ * y ∈ K}, ‖w (r i * y)‖ₑ ∂μ :=
    fun i => shift (fun y => ‖w (r i * y)‖ₑ) hKm g
  simp only [e1]
  exact maj p.hr p.hDN (wm p) (fun δ hδ y => by simp only [p.wN δ hδ y]) hm (h g)

theorem major (p : P μ Γ N r DN w α ht) {K : Set H} (hK : IsCompact K) : ∃ u : ι → ℝ≥0∞, ∑' i, u i ≠ ⊤ ∧
    ∀ i, ∀ g ∈ K, ‖w (r i * g)‖ₑ ≤ u i := by
  have hΩ : IsCompact (tsupport α) := p.as
  have hS : IsCompact (K * tsupport α) := hK.mul hΩ
  have hSm := hS.isClosed.measurableSet
  obtain ⟨C, e, hC, h⟩ := p.cnt _ hS
  have h1 : ∀ y, ∑' γ : Γ, (K * tsupport α).indicator (fun _ => (1 : ℝ≥0∞)) (γ.1⁻¹ * y) ≤
      ENNReal.ofReal (C * ht 1 ^ e) := fun y => by simpa using h 1 y
  obtain ⟨B, hB⟩ := p.as.exists_bound_of_continuous p.ac
  have hc : ∀ x, ‖α x‖ₑ ≤ ENNReal.ofReal B := fun x => by
    rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hB x)
  refine ⟨fun i => ENNReal.ofReal B * ∫⁻ y in K * tsupport α, ‖w (r i * y)‖ₑ ∂μ, ?_, fun i g hg => ?_⟩
  · rw [ENNReal.tsum_mul_left]
    have hj := maj p.hr p.hDN (wm p) (fun δ hδ y => by simp only [p.wN δ hδ y]) hSm h1
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top p.wi) hj)
  · refine (pt_bd p.cv (isClosed_tsupport α).measurableSet (fun x hx => image_eq_zero_of_notMem_tsupport hx) hc
      ENNReal.ofReal_ne_top _).trans (mul_le_mul' le_rfl ?_)
    simp only [mul_assoc]
    rw [shift (fun y => ‖w (r i * y)‖ₑ) (isClosed_tsupport α).measurableSet g]
    refine lintegral_mono_set fun y hy => ?_
    have h2 : g * (g⁻¹ * y) ∈ K * tsupport α := Set.mul_mem_mul hg hy
    simpa using h2

theorem major' (p : P μ Γ N r DN w α ht) {K : Set H} (hK : IsCompact K) : ∃ u : ι → ℝ, Summable u ∧
    ∀ i, ∀ g ∈ K, ‖w (r i * g)‖ ≤ u i := by
  obtain ⟨u, hu, h⟩ := major p hK
  refine ⟨fun i => (u i).toReal, ENNReal.summable_toReal hu, fun i g hg => ?_⟩
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hu i) (h i g hg)

theorem A_summable (p : P μ Γ N r DN w α ht) (g : H) : Summable fun i => w (r i * g) := by
  obtain ⟨u, hu, h⟩ := major' p (isCompact_singleton (x := g))
  exact Summable.of_norm_bounded hu fun i => h i g rfl

theorem A_cont [LocallyCompactSpace H] (p : P μ Γ N r DN w α ht) : Continuous fun g => ∑' i, w (r i * g) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨K, hK, hg⟩ := exists_compact_mem_nhds g
  obtain ⟨u, hu, h⟩ := major' p hK
  exact (continuousOn_tsum (fun i => (p.wc.comp (continuous_const.mul continuous_id)).continuousOn) hu
    (fun i x hx => h i x hx)).continuousAt hg

theorem A_swap (p : P μ Γ N r DN w α ht) {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ρ : Measure X) [IsFiniteMeasureOnCompacts ρ] {m : X → ℂ} (mc : Continuous m) (ms : HasCompactSupport m)
    {j : X → H} (jc : Continuous j) (hrep : ∀ g, ∫ x, m x * w (g * j x) ∂ρ = w g) (g : H) :
    ∫ x, m x * ∑' i, w (r i * (g * j x)) ∂ρ = ∑' i, w (r i * g) := by
  have := p.hr.countable
  have hK : IsCompact ((fun x => g * j x) '' tsupport m) :=
    IsCompact.image ms (continuous_const.mul jc)
  obtain ⟨u, hu, h⟩ := major' p hK
  have fc : ∀ i, Continuous fun x => m x * w (r i * (g * j x)) := fun i =>
    mc.mul (p.wc.comp (continuous_const.mul (continuous_const.mul jc)))
  have fi : ∀ i, Integrable (fun x => m x * w (r i * (g * j x))) ρ := fun i =>
    (fc i).integrable_of_hasCompactSupport ms.mul_right
  have hm : Integrable (fun x => ‖m x‖) ρ := mc.norm.integrable_of_hasCompactSupport ms.norm
  have pt : ∀ i x, ‖m x * w (r i * (g * j x))‖ ≤ u i * ‖m x‖ := fun i x => by
    rw [norm_mul, mul_comm]
    by_cases hx : x ∈ tsupport m
    · exact mul_le_mul_of_nonneg_right (h i _ ⟨x, hx, rfl⟩) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have sm : Summable fun i => ∫ x, ‖m x * w (r i * (g * j x))‖ ∂ρ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _) (fun i => ?_)
      (hu.mul_right (∫ x, ‖m x‖ ∂ρ))
    rw [← integral_const_mul]
    exact integral_mono (fi i).norm (hm.const_mul _) (pt i)
  simp only [← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm fi sm]
  refine tsum_congr fun i => ?_
  rw [← hrep (r i * g)]
  simp only [mul_assoc]

theorem A_loc (p : P μ Γ N r DN w α ht) {K : Set H} (hK : IsCompact K) : ∃ B e : ℝ, 0 ≤ B ∧ ∀ g,
    ∫⁻ x in K, ‖∑' i, w (r i * (g * x))‖ₑ ∂μ ≤ ENNReal.ofReal (B * ht g ^ e) := by
  have := p.hr.countable
  obtain ⟨C, e, hC, h⟩ := sum_loc p hK
  refine ⟨C * (∫⁻ y in DN, ‖w y‖ₑ ∂μ).toReal, e, mul_nonneg hC ENNReal.toReal_nonneg, fun g => ?_⟩
  have hm : ∀ i, AEMeasurable (fun x => ‖w (r i * (g * x))‖ₑ) (μ.restrict K) := fun i =>
    (p.wc.comp (continuous_const.mul (continuous_const.mul continuous_id))).enorm.measurable.aemeasurable
  calc _ ≤ ∫⁻ x in K, ∑' i, ‖w (r i * (g * x))‖ₑ ∂μ := lintegral_mono fun x => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ x in K, ‖w (r i * (g * x))‖ₑ ∂μ := lintegral_tsum hm
    _ ≤ _ := h g
    _ = _ := by
      rw [show C * (∫⁻ y in DN, ‖w y‖ₑ ∂μ).toReal * ht g ^ e = C * ht g ^ e * (∫⁻ y in DN, ‖w y‖ₑ ∂μ).toReal by ring,
        ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal p.wi]

theorem perm (hr : RepsOf Γ N r) {γ : H} (hγ : γ ∈ Γ) : ∃ σ : ι ≃ ι, ∀ i, r i * γ * (r (σ i))⁻¹ ∈ Γ ⊓ N := by
  have hu : ∀ a b : ι, r a * (r b)⁻¹ ∈ N → a = b := fun a b h => by
    obtain ⟨k, -, hk⟩ := hr.2 _ (hr.1 a)
    exact (hk a (by simp [N.one_mem])).trans (hk b h).symm
  have ex : ∀ i, ∃ j, r i * γ * (r j)⁻¹ ∈ N := fun i => (hr.2 _ (mul_mem (hr.1 i) hγ)).exists
  have ex' : ∀ j, ∃ i, r j * γ⁻¹ * (r i)⁻¹ ∈ N := fun j => (hr.2 _ (mul_mem (hr.1 j) (inv_mem hγ))).exists
  choose s hs using ex
  have hbij : Function.Bijective s := by
    constructor
    · intro a b e
      refine hu a b ?_
      have := mul_mem (hs a) (inv_mem (hs b))
      rw [e] at this
      simpa [mul_assoc] using this
    · intro j
      obtain ⟨i, hi⟩ := ex' j
      refine ⟨i, (hu _ _ ?_)⟩
      have := mul_mem hi (hs i)
      rw [show r j * γ⁻¹ * (r i)⁻¹ * (r i * γ * (r (s i))⁻¹) = r j * (r (s i))⁻¹ by group] at this
      simpa using inv_mem this
  refine ⟨Equiv.ofBijective s hbij, fun i => Subgroup.mem_inf.2
    ⟨mul_mem (mul_mem (hr.1 i) hγ) (inv_mem (hr.1 _)), hs i⟩⟩

theorem A_inv (p : P μ Γ N r DN w α ht) {γ : H} (hγ : γ ∈ Γ) (g : H) :
    ∑' i, w (r i * (γ * g)) = ∑' i, w (r i * g) := by
  obtain ⟨σ, hσ⟩ := perm p.hr hγ
  rw [← σ.tsum_eq fun i => w (r i * g)]
  refine tsum_congr fun i => ?_
  rw [← p.wN _ (hσ i) (r (σ i) * g)]
  simp [mul_assoc]
end UnitaryConverseTheorem.UnfoldingRepresentatives
end
end

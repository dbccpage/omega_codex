import Mathlib

open Filter Topology MeasureTheory
open scoped Classical ComplexConjugate ENNReal Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.PoincareLemmaSymmetricSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] {m : Measure G} {f : G → ℂ}

def th (m : Measure G) (f : G → ℂ) (x g : G) : ℂ := ∫ y, f (x⁻¹ * y * g) ∂m
structure Good (m : Measure G) : Prop where
  fin : IsFiniteMeasureOnCompacts m
  sf : SFinite m
  inv : ∀ S, MeasurableSet S → m S ≠ 0 → ∃ h ∈ S, m.map (· * h) = m

theorem th_cont (M : Good m) (hf : Continuous f) (hc : HasCompactSupport f) : Continuous (Function.uncurry (th m f)) := by
  have := M.fin
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨s, hs, hp⟩ := exists_compact_mem_nhds p
  refine (continuousOn_integral_of_compact_support (μ := m) (f := fun (p : G × G) y => f (p.1⁻¹ * y * p.2))
    (((hs.image continuous_fst).mul hc).mul (hs.image continuous_snd).inv) (Continuous.continuousOn (by fun_prop)) fun p y h hy => ?_).continuousAt hp
  by_contra e
  exact hy ⟨_, ⟨p.1, ⟨p, h, rfl⟩, _, subset_tsupport _ e, rfl⟩, p.2⁻¹, Set.inv_mem_inv.2 ⟨p, h, rfl⟩, by simp [mul_assoc]⟩

theorem bound (M : Good m) (hf : Continuous f) (hc : HasCompactSupport f) {Ω : Set G} (hΩ : IsCompact Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Ω, ∀ g, ∫⁻ y, ‖f (x⁻¹ * y * g)‖ₑ ∂m ≤ .ofReal L := by
  have := M.fin
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hc
  have hB : IsCompact (Ω * tsupport f * (Ω * tsupport f)⁻¹) := (hΩ.mul hc).mul (hΩ.mul hc).inv
  refine ⟨(ENNReal.ofReal C * m (Ω * tsupport f * (Ω * tsupport f)⁻¹)).toReal, ENNReal.toReal_nonneg, fun x hx g => ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.measure_lt_top.ne)]
  have hS : MeasurableSet {y | x⁻¹ * y * g ∈ tsupport f} := ((isClosed_tsupport f).preimage (by fun_prop)).measurableSet
  have h1 : m {y | x⁻¹ * y * g ∈ tsupport f} ≤ m (Ω * tsupport f * (Ω * tsupport f)⁻¹) := by
    by_cases e : m {y | x⁻¹ * y * g ∈ tsupport f} = 0
    · simp [e]
    obtain ⟨h, h0, h1⟩ := M.inv _ hS e
    conv_lhs => rw [← h1]
    rw [Measure.map_apply (measurable_mul_const h) hS]
    refine measure_mono fun y hy => ⟨_, ⟨x, hx, _, hy, rfl⟩, _, Set.inv_mem_inv.2 ⟨x, hx, _, h0, rfl⟩, ?_⟩
    simp [mul_assoc]
  refine le_trans ?_ (mul_le_mul' le_rfl h1)
  rw [← lintegral_indicator_const hS]
  refine lintegral_mono fun y => ?_
  by_cases e : x⁻¹ * y * g ∈ tsupport f
  · rw [Set.indicator_of_mem (show y ∈ {y | x⁻¹ * y * g ∈ tsupport f} from e), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC _)
  · simp [image_eq_zero_of_notMem_tsupport e]

theorem th_le (M : Good m) (hf : Continuous f) (hc : HasCompactSupport f) {Ω : Set G} (hΩ : IsCompact Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f' : G → ℂ, (∀ g, ‖f' g‖ ≤ ‖f g‖) → ∀ x ∈ Ω, ∀ g, ‖th m f' x g‖ ≤ L := by
  obtain ⟨L, h0, h⟩ := bound M hf hc hΩ
  refine ⟨L, h0, fun f' hf' x hx g => (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal h0 (le_trans ?_ (h x hx g)))⟩
  exact lintegral_mono fun y => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf' _)

theorem th_int (M : Good m) (hf : Continuous f) (hc : HasCompactSupport f) (x g : G) : Integrable (fun y => f (x⁻¹ * y * g)) m := by
  obtain ⟨L, -, h⟩ := bound M hf hc (isCompact_singleton (x := x))
  exact ⟨Continuous.aestronglyMeasurable (by fun_prop), (h x rfl g).trans_lt ENNReal.ofReal_lt_top⟩

section
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {κ : X → ℂ} {j : X → G}
theorem th_op (M : Good m) (hf : Continuous f) (hc : HasCompactSupport f) (hκ : Integrable κ ν) (hj : Measurable j) (x g : G) :
    th m (fun y => ∫ a, κ a * f (y * j a) ∂ν) x g = ∫ a, κ a * th m f x (g * j a) ∂ν := by
  have := M.sf
  obtain ⟨L, h0, h⟩ := bound M hf hc (isCompact_singleton (x := x))
  have hm : Measurable fun p : X × G => f (x⁻¹ * p.2 * g * j p.1) := hf.measurable.comp (by fun_prop)
  simp only [th, ← integral_const_mul, ← mul_assoc]
  symm
  refine integral_integral_swap ((integrable_prod_iff (hκ.1.comp_fst.mul hm.aestronglyMeasurable)).2 ⟨.of_forall fun a => ?_, ?_⟩)
  · simpa only [mul_assoc, Pi.mul_apply] using (th_int M hf hc x (g * j a)).const_mul (κ a)
  · refine (hκ.norm.mul_const L).mono' (hκ.1.comp_fst.mul hm.aestronglyMeasurable).norm.integral_prod_right' (.of_forall fun a => ?_)
    simp only [Pi.mul_apply, norm_mul, integral_const_mul, norm_norm]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal h0 ?_)) (norm_nonneg _)
    simpa only [norm_norm, ofReal_norm, mul_assoc] using h x rfl (g * j a)
end

theorem integral_mul_conj_kernel_unfolding (M : Good m) (hf : Continuous f) (hc : HasCompactSupport f) {σ μ : Measure G} [SFinite σ] [μ.IsHaarMeasure] {c : ℝ} (h0 : 0 ≤ c)
    (U : (σ.prod m).map (fun p => p.2 * p.1) = ENNReal.ofReal c • μ) {φ : G → ℂ} (hφ : Continuous φ) (hi : ∀ g, ∀ᵐ y ∂m, φ (y * g) = φ g) (x : G) :
    ∫ g, φ g * conj (th m f x g) ∂σ = c * ∫ g, conj (f g) * φ (x * g) ∂μ := by
  have := M.sf
  have hH : Continuous fun g => conj (f (x⁻¹ * g)) * φ g := by fun_prop
  have iH : Integrable (fun g => conj (f (x⁻¹ * g)) * φ g) μ := hH.integrable_of_hasCompactSupport
    (HasCompactSupport.mul_right ((hc.comp_homeomorph (Homeomorph.mulLeft x⁻¹)).comp_left (g := conj) (map_zero _)))
  have hm : Measurable fun p : G × G => p.2 * p.1 := by fun_prop
  have i2 := iH.smul_measure (ENNReal.ofReal_ne_top (r := c))
  rw [← U, integrable_map_measure hH.aestronglyMeasurable hm.aemeasurable, Function.comp_def] at i2
  have e := integral_map (μ := σ.prod m) hm.aemeasurable hH.aestronglyMeasurable
  rw [U, integral_smul_measure, ENNReal.toReal_ofReal h0, ← integral_mul_left_eq_self _ x, integral_prod _ i2] at e
  simp only [inv_mul_cancel_left, Complex.real_smul] at e
  rw [e]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [th]
  rw [← integral_conj, ← integral_const_mul]
  refine integral_congr_ae ((hi g).mono fun y hy => ?_)
  simp only [hy, mul_assoc, mul_comm (φ g)]

section
variable {X : Type} [MeasurableSpace X] (ν : Measure X) (χ : X → ℂ) (u : X → G)
def po (m : Measure G) (f : G → ℂ) (g : G) : ℂ := ∫ p, th m f (u p) g * χ p ∂ν
structure Mean : Prop where
  prob : IsProbabilityMeasure ν
  mχ : Measurable χ
  le : ∀ p, ‖χ p‖ ≤ 1
  mu : Measurable u
  cpt : ∃ C, IsCompact C ∧ ∀ᵐ p ∂ν, u p ∈ C
variable {ν χ u}

theorem exists_ae_norm_th_mul_le (M : Good m) (E : Mean ν χ u) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ L : ℝ, ∀ f' : G → ℂ, (∀ g, ‖f' g‖ ≤ ‖f g‖) → ∀ᵐ p ∂ν, ∀ g, ‖th m f' (u p) g * χ p‖ ≤ L := by
  obtain ⟨C, hC, h⟩ := E.cpt
  obtain ⟨L, h0, hL⟩ := th_le M hf hc hC
  exact ⟨L, fun f' hf' => h.mono fun p hp g => by
    rw [norm_mul]; exact (mul_le_mul (hL f' hf' _ hp g) (E.le p) (norm_nonneg _) h0).trans_eq (mul_one L)⟩

theorem exists_norm_po_le (M : Good m) (E : Mean ν χ u) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ L : ℝ, ∀ f' : G → ℂ, (∀ g, ‖f' g‖ ≤ ‖f g‖) → ∀ g, ‖po ν χ u m f' g‖ ≤ L := by
  have := E.prob
  obtain ⟨L, h⟩ := exists_ae_norm_th_mul_le M E hf hc
  exact ⟨L, fun f' hf' g => by simpa [po] using norm_integral_le_of_norm_le_const ((h f' hf').mono fun p hp => hp g)⟩

theorem measurable_th_mul (M : Good m) (E : Mean ν χ u) (hf : Continuous f) (hc : HasCompactSupport f) :
    Measurable fun p : X × G => th m f (u p.1) p.2 * χ p.1 :=
  ((th_cont M hf hc).measurable.comp ((E.mu.comp measurable_fst).prodMk measurable_snd)).mul (E.mχ.comp measurable_fst)

theorem continuous_po (M : Good m) (E : Mean ν χ u) (hf : Continuous f) (hc : HasCompactSupport f) : Continuous (po ν χ u m f) := by
  have := E.prob
  obtain ⟨L, h⟩ := exists_ae_norm_th_mul_le M E hf hc
  refine continuous_of_dominated (bound := fun _ => L) (fun g => ((measurable_th_mul M E hf hc).comp measurable_prodMk_right).aestronglyMeasurable)
    (fun g => (h f fun _ => le_rfl).mono fun p hp => hp g) (integrable_const L) (.of_forall fun p => ?_)
  exact ((th_cont M hf hc).comp (Continuous.prodMk_right (u p))).mul continuous_const

theorem integral_mul_po_swap (M : Good m) (E : Mean ν χ u) (hf : Continuous f) (hc : HasCompactSupport f) {Y : Type} [MeasurableSpace Y] {τ : Measure Y} [SFinite τ]
    {κ : Y → ℂ} {j : Y → G} (hκ : Integrable κ τ) (hj : Measurable j) :
    ∫ a, κ a * po ν χ u m f (j a) ∂τ = ∫ p, (∫ a, κ a * th m f (u p) (j a) ∂τ) * χ p ∂ν := by
  have := E.prob
  obtain ⟨L, h⟩ := exists_ae_norm_th_mul_le M E hf hc
  simp only [po, ← integral_const_mul, ← integral_mul_const, mul_assoc]
  refine integral_integral_swap ((hκ.comp_fst ν).mul_bdd (c := L) ((measurable_th_mul M E hf hc).comp (measurable_snd.prodMk (hj.comp measurable_fst))).aestronglyMeasurable ?_)
  exact (Measure.quasiMeasurePreserving_snd.ae (h f fun _ => le_rfl)).mono fun p hp => hp _

theorem po_integral_translate_comm (M : Good m) (E : Mean ν χ u) (hf : Continuous f) (hc : HasCompactSupport f) {Y : Type} [MeasurableSpace Y] {τ : Measure Y} [SFinite τ]
    {κ : Y → ℂ} {j : Y → G} (hκ : Integrable κ τ) (hj : Measurable j) (g : G) :
    po ν χ u m (fun y => ∫ a, κ a * f (y * j a) ∂τ) g = ∫ a, κ a * po ν χ u m f (g * j a) ∂τ := by
  rw [integral_mul_po_swap M E hf hc hκ (hj.const_mul g)]
  simp only [po, th_op M hf hc hκ hj]

theorem integral_mul_conj_po_unfolding (M : Good m) (E : Mean ν χ u) (hf : Continuous f) (hc : HasCompactSupport f) {σ μ : Measure G} [IsFiniteMeasure σ] [μ.IsHaarMeasure]
    {c : ℝ} (h0 : 0 ≤ c) (U : (σ.prod m).map (fun p => p.2 * p.1) = ENNReal.ofReal c • μ) {φ : G → ℂ} (hφ : Continuous φ) {B : ℝ} (hB : ∀ g, ‖φ g‖ ≤ B)
    (hi : ∀ g, ∀ᵐ y ∂m, φ (y * g) = φ g) :
    ∫ g, φ g * conj (po ν χ u m f g) ∂σ = c * ∫ g, conj (f g) * (∫ p, φ (u p * g) * conj (χ p) ∂ν) ∂μ := by
  have := E.prob
  have i1 : Integrable (fun g => conj (φ g)) σ :=
    .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) B (.of_forall fun g => by simpa using hB g)
  have e := congrArg conj (integral_mul_po_swap M E hf hc i1 measurable_id)
  simp only [← integral_conj, map_mul, Complex.conj_conj, id, integral_mul_conj_kernel_unfolding M hf hc h0 U hφ hi] at e
  rw [e]
  simp only [mul_assoc, integral_const_mul]
  congr 1
  simp only [← integral_const_mul, ← integral_mul_const, mul_assoc]
  symm
  have i2 : Integrable (fun g => conj (f g)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hc.comp_left (g := conj) (map_zero _))
  have := E.mu
  have := E.mχ
  refine integral_integral_swap ((i2.comp_fst ν).mul_bdd (c := B) (Measurable.aestronglyMeasurable ?_) (.of_forall fun p => ?_))
  · exact (hφ.measurable.comp (by fun_prop)).mul (Complex.continuous_conj.measurable.comp (by fun_prop))
  · rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hB _) (E.le _) (norm_nonneg _) ((norm_nonneg _).trans (hB 1))).trans_eq (mul_one B)
end

section
variable {Γ : Type} [Group Γ] [Countable Γ] (ρ : Γ →* G) (z : ℝ → G) (ℓ : G → ℝ) (n : ℝ)
structure Dat : Prop where
  zc : Continuous z
  add : ∀ s t, z (s + t) = z s * z t
  cen : ∀ t g, z t * g = g * z t
  lc : Continuous ℓ
  mul : ∀ a b, ℓ (a * b) = ℓ a + ℓ b
  lρ : ∀ γ, ℓ (ρ γ) = 0
  lz : ∀ t, ℓ (z t) = n * t
  pos : 0 < n
  disc : ∀ K, IsCompact K → {γ | ρ γ ∈ K}.Finite
def ms : Measure G := Measure.sum fun γ => (volume : Measure ℝ).map fun t => ρ γ * z t
variable {ρ z ℓ n}

theorem lintegral_orbitMeasure (D : Dat ρ z ℓ n) {F : G → ℝ≥0∞} (hF : Measurable F) : ∫⁻ y, F y ∂ms ρ z = ∑' γ, ∫⁻ t, F (ρ γ * z t) := by
  rw [ms, lintegral_sum_measure]
  exact tsum_congr fun γ => lintegral_map hF (D.zc.measurable.const_mul _)

theorem integral_orbitMeasure (D : Dat ρ z ℓ n) {F : G → ℂ} (hF : Continuous F) (hi : Integrable F (ms ρ z)) : ∫ y, F y ∂ms ρ z = ∑' γ, ∫ t, F (ρ γ * z t) := by
  rw [ms, integral_sum_measure hi]
  exact tsum_congr fun γ => integral_map (D.zc.measurable.const_mul _).aemeasurable hF.aestronglyMeasurable

theorem orbitMeasure_apply (D : Dat ρ z ℓ n) {S : Set G} (hS : MeasurableSet S) : ms ρ z S = ∑' γ, volume {t | ρ γ * z t ∈ S} := by
  rw [ms, Measure.sum_apply _ hS]
  exact tsum_congr fun γ => Measure.map_apply (D.zc.measurable.const_mul _) hS

theorem ms_eq_zero_of_forall_notMem (D : Dat ρ z ℓ n) {S : Set G} (hS : MeasurableSet S) (h : ∀ γ t, ρ γ * z t ∉ S) : ms ρ z S = 0 := by
  simp [orbitMeasure_apply D hS, h]

theorem map_mul_right_orbitMeasure (D : Dat ρ z ℓ n) (δ : Γ) (s : ℝ) : (ms ρ z).map (· * (ρ δ * z s)) = ms ρ z := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (measurable_mul_const _), lintegral_orbitMeasure D hF, lintegral_orbitMeasure D (hF.fun_comp (measurable_mul_const _)), ← (Equiv.mulRight δ).tsum_eq (fun γ => ∫⁻ t, F (ρ γ * z t))]
  refine tsum_congr fun γ => ?_
  rw [← lintegral_add_right_eq_self (fun t => F (ρ (Equiv.mulRight δ γ) * z t)) s]
  refine lintegral_congr fun t => ?_
  simp only [Equiv.coe_mulRight, map_mul, D.add, mul_assoc]
  rw [← mul_assoc (z t), D.cen t, mul_assoc]

theorem good (D : Dat ρ z ℓ n) : Good (ms ρ z) := by
  refine ⟨⟨fun K hK => ?_⟩, by unfold ms; infer_instance, fun S hS h => ?_⟩
  · have hT : IsCompact ((fun g => ℓ g / n) '' K) := hK.image (D.lc.div_const n)
    have hm γ t (h : ρ γ * z t ∈ K) : t ∈ (fun g => ℓ g / n) '' K := ⟨_, h, by simp [D.mul, D.lρ, D.lz, D.pos.ne']⟩
    have hF := D.disc _ (hK.mul (hT.image D.zc).inv)
    rw [orbitMeasure_apply D hK.measurableSet, tsum_eq_sum (s := hF.toFinset) fun γ hγ => ?_]
    · exact ENNReal.sum_lt_top.2 fun γ _ => (measure_mono (hm γ)).trans_lt hT.measure_lt_top
    · rw [Set.eq_empty_of_forall_notMem (s := {t | ρ γ * z t ∈ K}) fun t ht => hγ (hF.mem_toFinset.2 ?_), measure_empty]
      exact ⟨_, ht, _, Set.inv_mem_inv.2 ⟨t, hm γ t ht, rfl⟩, by simp⟩
  · by_contra e
    exact h (ms_eq_zero_of_forall_notMem D hS fun γ t c => e ⟨_, c, map_mul_right_orbitMeasure D γ t⟩)

theorem unfold (D : Dat ρ z ℓ n) {σ μ : Measure G} [SFinite σ] [μ.IsHaarMeasure]
    (U : ∀ F : G → ℝ≥0∞, Measurable F → ∫⁻ g, F g ∂μ = ∫⁻ g, ∑' γ, F (ρ γ * g) ∂σ) :
    ((σ.restrict {g | ℓ g ∈ Set.Icc (0 : ℝ) 1}).prod (ms ρ z)).map (fun p => p.2 * p.1) = ENNReal.ofReal n⁻¹ • μ := by
  have := (good D).sf
  have hz := D.zc.measurable
  have hI : MeasurableSet {g | ℓ g ∈ Set.Icc (0 : ℝ) 1} := D.lc.measurable measurableSet_Icc
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hm : Measurable fun p : G × G => p.2 * p.1 := by fun_prop
  let I : G → ℝ≥0∞ := {g | ℓ g ∈ Set.Icc (0 : ℝ) 1}.indicator 1
  have mI : Measurable I := measurable_one.indicator hI
  have h2 : Measurable fun p : G × ℝ => I p.1 * F (z p.2 * p.1) := by fun_prop
  have h3 : Measurable fun p : ℝ × G => I ((z p.1)⁻¹ * p.2) * F p.2 := by fun_prop
  rw [lintegral_map hF hm, lintegral_prod _ (hF.fun_comp hm).aemeasurable, ← lintegral_indicator hI, lintegral_smul_measure]
  calc _ = ∫⁻ g, ∑' γ, ∫⁻ t, I (ρ γ * g) * F (z t * (ρ γ * g)) ∂volume ∂σ := lintegral_congr fun g => by
        by_cases e : ℓ g ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem (show g ∈ {g | ℓ g ∈ Set.Icc (0 : ℝ) 1} from e), lintegral_orbitMeasure D (hF.fun_comp (measurable_mul_const g))]
          simp only [I, Set.indicator, Set.mem_ofPred_eq, D.mul, D.lρ, zero_add, e, ite_true, Pi.one_apply, one_mul,
            fun γ t => show z t * (ρ γ * g) = ρ γ * z t * g by rw [← mul_assoc, D.cen]]
        · simp only [I, Set.indicator, Set.mem_ofPred_eq, D.mul, D.lρ, zero_add, e, ite_false, zero_mul, lintegral_zero, tsum_zero]
    _ = ∫⁻ g, ∫⁻ t, I g * F (z t * g) ∂volume ∂μ := (U _ h2.lintegral_prod_right').symm
    _ = ∫⁻ t, ∫⁻ g, I ((z t)⁻¹ * g) * F g ∂μ := by
        rw [lintegral_lintegral_swap h2.aemeasurable]
        refine lintegral_congr fun t => ?_
        rw [← lintegral_mul_left_eq_self (fun g => I ((z t)⁻¹ * g) * F g) (z t)]
        simp only [inv_mul_cancel_left]
    _ = _ := by
        rw [lintegral_lintegral_swap h3.aemeasurable, smul_eq_mul, ← lintegral_const_mul _ hF]
        refine lintegral_congr fun g => ?_
        rw [lintegral_mul_const _ (by fun_prop)]
        congr 1
        have e t : I ((z t)⁻¹ * g) = (Set.Icc ((ℓ g - 1) / n) (ℓ g / n)).indicator 1 t := by
          have : ℓ ((z t)⁻¹ * g) = ℓ g - n * t := by have := D.mul (z t) ((z t)⁻¹ * g); rw [mul_inv_cancel_left, D.lz] at this; linarith
          simp only [I, Set.indicator, Set.mem_ofPred_eq, this, Set.mem_Icc, div_le_iff₀ D.pos, le_div_iff₀ D.pos, Pi.one_apply]
          congr 1
          exact propext ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
        simp only [e]
        rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
        congr 1
        field_simp
        ring
end

theorem cut {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul H] {μ : Measure G} [SFinite μ] {τ : Measure H} [SFinite τ] [τ.IsMulLeftInvariant]
    (π : G →* H) (j : H →* G) (hπ : Measurable π) (hj : ∀ x, π (j x) = x) (K : Subgroup H) (hK : MeasurableSet (K : Set H)) {U : Set H} (hU : MeasurableSet U) (le : U ⊆ K)
    (sp : MeasurePreserving (fun p : G × H => p.1 * j p.2) ((μ.restrict (π ⁻¹' K)).prod τ) μ) {F : G → ℂ} (hF : Integrable F μ)
    (h0 : ∀ g, F g ≠ 0 → π g ∈ K) (h1 : ∀ x ∈ K, ∀ g, F (g * j x) = F g) :
    ∫ g, (if π g ∈ U then F g else 0) ∂μ = τ.real U * ∫ g, F g ∂μ := by
  have i1 : Integrable (fun g => if π g ∈ U then F g else 0) μ := hF.indicator (hπ hU)
  have i2 := (sp.integrable_comp i1.1).2 i1
  rw [Function.comp_def] at i2
  have e := integral_map sp.measurable.aemeasurable (sp.map_eq.symm ▸ i1.1)
  rw [sp.map_eq] at e
  rw [e, integral_prod _ i2, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := π ⁻¹' K) (f := F) fun g hg => by_contra fun c => hg (h0 g c),
    ← integral_const_mul]
  refine setIntegral_congr_fun (hπ hK) fun a ha => ?_
  have e x : (if π (a * j x) ∈ U then F (a * j x) else 0) = U.indicator (fun _ => F a) (π a * x) := by
    rw [map_mul, hj, Set.indicator_apply]
    split_ifs with c
    exacts [h1 x ((K.mul_mem_cancel_left ha).1 (le c)) a, rfl]
  simp only [e]
  rw [integral_mul_left_eq_self, integral_indicator hU, setIntegral_const, Complex.real_smul]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.PoincareLemmaSymmetricSpace

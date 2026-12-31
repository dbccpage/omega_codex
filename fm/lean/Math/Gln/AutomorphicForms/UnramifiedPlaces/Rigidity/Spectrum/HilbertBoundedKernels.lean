import Mathlib

open Filter Topology MeasureTheory Matrix
open scoped Classical ComplexConjugate ENNReal ContDiff

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.PeterssonSpectrum

section fub
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y} {κ : X → ℂ}

theorem swap [SFinite ν] [SFinite μ] {w : Y → ℂ} (hκ : Integrable κ ν) (hw : Integrable w μ) (F : X → Y → ℂ)
    (hF : Measurable fun p : X × Y => F p.1 p.2) {C : ℝ} (hC : ∀ x y, ‖F x y‖ ≤ C) :
    ∫ y, (∫ x, κ x * F x y ∂ν) * w y ∂μ = ∫ x, κ x * ∫ y, F x y * w y ∂μ ∂ν := by
  have := integral_integral_swap (μ := ν) (ν := μ) (f := fun x y => κ x * w y * F x y)
    ((hκ.mul_prod hw).mul_bdd hF.aestronglyMeasurable (.of_forall fun p => hC p.1 p.2))
  simp_rw [← integral_mul_const, ← integral_const_mul]
  refine Eq.trans ?_ (this.symm.trans ?_)
  · congr 1; funext y; congr 1; funext x; ring
  · congr 1; funext x; congr 1; funext y; ring

theorem pt_le {F : X → ℂ} {A : ℝ} (h : ∀ x, κ x ≠ 0 → ‖F x‖ ≤ A) (x : X) : ‖κ x * F x‖ ≤ ‖κ x‖ * A := by
  by_cases e : κ x = 0
  · simp [e]
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h x e) (norm_nonneg _)

theorem int_le (hκ : Integrable κ ν) {F : X → ℂ} {A : ℝ} (h : ∀ x, κ x ≠ 0 → ‖F x‖ ≤ A) :
    ‖∫ x, κ x * F x ∂ν‖ ≤ (∫ x, ‖κ x‖ ∂ν) * A := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hκ.norm.mul_const A) (.of_forall (pt_le h))

theorem int_mul (hκ : Integrable κ ν) {F : X → ℂ} (hF : Measurable F) {A : ℝ} (h : ∀ x, κ x ≠ 0 → ‖F x‖ ≤ A) :
    Integrable (fun x => κ x * F x) ν :=
  (hκ.norm.mul_const A).mono' (hκ.1.mul hF.aestronglyMeasurable) (.of_forall (pt_le h))

theorem int_cont {T : Type} [TopologicalSpace T] [FirstCountableTopology T] (hκ : Integrable κ ν) (F : T → X → ℂ)
    (hc : ∀ x, Continuous fun t => F t x) (hm : ∀ t, Measurable (F t)) {C : ℝ} (hC : ∀ t x, ‖F t x‖ ≤ C) :
    Continuous fun t => ∫ x, κ x * F t x ∂ν :=
  continuous_of_dominated (fun t => hκ.1.mul (hm t).aestronglyMeasurable) (fun t => .of_forall (pt_le fun x _ => hC t x))
    (hκ.norm.mul_const C) (.of_forall fun x => continuous_const.mul (hc x))

theorem approx {κ : ℕ → X → ℂ} (hκ : ∀ i, Integrable (κ i) ν) (h1 : ∀ i, ∫ x, κ i x ∂ν = 1) (h2 : ∀ i, ∫ x, ‖κ i x‖ ∂ν ≤ 1)
    {F : X → ℂ} (hF : Measurable F) {c : ℂ} (h : ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ x, κ i x ≠ 0 → ‖F x - c‖ ≤ ε) :
    Tendsto (fun i => ∫ x, κ i x * F x ∂ν) atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h (ε / 2) (half_pos hε)] with i hi
  have e : ∫ x, κ i x * F x ∂ν = ∫ x, κ i x * (F x - c) ∂ν + c := by
    have : ∫ x, κ i x * c ∂ν = c := by rw [integral_mul_const, h1, one_mul]
    conv_rhs => enter [2]; rw [← this]
    rw [← integral_add (int_mul (hκ i) (hF.sub_const c) hi) ((hκ i).mul_const c)]
    congr 1; funext x; ring
  rw [e, dist_eq_norm, add_sub_cancel_right]
  refine (int_le (hκ i) hi).trans_lt ?_
  have := mul_le_mul_of_nonneg_right (h2 i) (half_pos hε).le
  linarith

variable (μ) in
def cls (f : Y → ℂ) : Lp ℂ 2 μ := if h : MemLp f 2 μ then h.toLp f else 0

theorem cls_lin (c : ℂ) {f f' : Y → ℂ} (h : MemLp f 2 μ) (h' : MemLp f' 2 μ) : cls μ (c • f + f') = c • cls μ f + cls μ f' := by
  simp only [cls, dite_eq_left h, dite_eq_left h', dite_eq_left ((h.const_smul c).add h')]
  rfl

theorem cls_inner {f f' : Y → ℂ} (h : MemLp f 2 μ) (h' : MemLp f' 2 μ) :
    ∫ y, f y * conj (f' y) ∂μ = inner ℂ (cls μ f') (cls μ f) := by
  simp only [cls, dite_eq_left h, dite_eq_left h', L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp, h'.coeFn_toLp] with y a b
  rw [a, b]; simp

theorem self_eq (f : Y → ℂ) : ∫ y, f y * conj (f y) ∂μ = ((∫ y, ‖f y‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  congr 1; funext y; simp [Complex.mul_conj']

theorem cls_norm {f : Y → ℂ} (h : MemLp f 2 μ) : √(∫ y, ‖f y‖ ^ 2 ∂μ) = ‖cls μ f‖ := by
  have := cls_inner h h
  rw [self_eq, inner_self_eq_norm_sq_to_K] at this
  have e : ∫ y, ‖f y‖ ^ 2 ∂μ = ‖cls μ f‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [this]; simp
  rw [e, Real.sqrt_sq (norm_nonneg _)]
end fub

theorem ind_congr {X α : Type} [Zero α] {s t : Set X} {F F' : X → α} {x y : X} (h : x ∈ s ↔ y ∈ t) (e : F x = F' y) :
    s.indicator F x = t.indicator F' y := by
  by_cases c : x ∈ s
  · rw [Set.indicator_of_mem c, Set.indicator_of_mem (h.1 c), e]
  · rw [Set.indicator_of_notMem c, Set.indicator_of_notMem (mt h.2 c)]

theorem cover {H Γ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (μ q : Measure H) (ρ : Γ → H) (L : H → ℝ) (hL : Continuous L) (hρ : ∀ γ g, L (ρ γ * g) = L g)
    (unf : ∀ F : H → ℝ≥0∞, Measurable F → ∫⁻ g, F g ∂μ = ∫⁻ g, ∑' γ, F (ρ γ * g) ∂q)
    (disc : ∃ U ∈ 𝓝 (1 : H), ∀ γ γ', ρ γ / ρ γ' ∈ U → γ = γ') {Ω : Set H} (hΩ : IsCompact Ω) :
    ∃ N : ℕ, ∀ (F : H → ℝ≥0∞) (B : ℝ≥0∞), Measurable F → (∀ γ g, F (ρ γ * g) = F g) →
      (∀ a : ℝ, ∫⁻ g in {g | L g + a ∈ Set.Icc (0 : ℝ) 1}, F g ∂q ≤ B) → ∫⁻ g in Ω, F g ∂μ ≤ N * B := by
  refine hΩ.induction_on (p := fun Ω => ∃ N : ℕ, ∀ (F : H → ℝ≥0∞) (B : ℝ≥0∞), Measurable F → (∀ γ g, F (ρ γ * g) = F g) →
      (∀ a : ℝ, ∫⁻ g in {g | L g + a ∈ Set.Icc (0 : ℝ) 1}, F g ∂q ≤ B) → ∫⁻ g in Ω, F g ∂μ ≤ N * B) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨N, h⟩
    exact ⟨N, fun F B a b c => (lintegral_mono_set hst).trans (h F B a b c)⟩
  · rintro s t ⟨N, h⟩ ⟨N', h'⟩
    refine ⟨N + N', fun F B a b c => (lintegral_union_le _ _ _).trans ?_⟩
    rw [Nat.cast_add, add_mul]
    exact add_le_add (h F B a b c) (h' F B a b c)
  · intro x _
    obtain ⟨U, hU, hd⟩ := disc
    obtain ⟨V, hV, hVU⟩ := exists_nhds_split_inv hU
    have m : {g | g * x⁻¹ ∈ V} ∩ {g | L g + (1 / 2 - L x) ∈ Set.Icc (0 : ℝ) 1} ∈ 𝓝 x := by
      refine inter_mem ((continuous_mul_const x⁻¹).continuousAt.preimage_mem_nhds (by simpa using hV))
        ((hL.add continuous_const).continuousAt.preimage_mem_nhds (Icc_mem_nhds ?_ ?_)) <;> simp <;> norm_num
    obtain ⟨W, hW, ho, hx⟩ := mem_nhds_iff.1 m
    refine ⟨W, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx), 1, fun F B a b c => ?_⟩
    have mS : MeasurableSet {g | L g + (1 / 2 - L x) ∈ Set.Icc (0 : ℝ) 1} := (hL.add continuous_const).measurable measurableSet_Icc
    rw [Nat.cast_one, one_mul, ← lintegral_indicator ho.measurableSet, unf _ (a.indicator ho.measurableSet)]
    refine le_trans ?_ (c (1 / 2 - L x))
    rw [← lintegral_indicator mS]
    refine lintegral_mono fun g => ?_
    by_cases h : ∃ γ, ρ γ * g ∈ W
    · obtain ⟨γ, hγ⟩ := h
      rw [tsum_eq_single γ fun γ' e => Set.indicator_of_notMem (fun h' => e (hd _ _ (by
        have := hVU _ (hW h').1 _ (hW hγ).1
        simpa [div_eq_mul_inv, mul_assoc] using this))) _, Set.indicator_of_mem hγ, b, Set.indicator_of_mem]
      have := (hW hγ).2
      simpa only [Set.mem_ofPred_eq, hρ] using this
    · push Not at h
      simp [Set.indicator_of_notMem (h _)]

section mat
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {n : ℕ}

def ent (g : Matrix (Fin n) (Fin n) A) : Fin n × Fin n → A := fun p => g p.1 p.2

omit [FiniteDimensional ℝ A] in
theorem det_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : E → Matrix (Fin n) (Fin n) A)
    (h : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) : ContDiff ℝ ∞ fun x => (M x).det := by
  simp only [det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

theorem units_open : IsOpen {x : Fin n × Fin n → A | IsUnit (of x.curry)} := by
  have := FiniteDimensional.complete ℝ A
  simp only [isUnit_iff_isUnit_det]
  exact Units.isOpen.preimage (det_smooth (fun x : Fin n × Fin n → A => of x.curry) fun i j => contDiff_apply ℝ A (i, j)).continuous

theorem inv_smooth {x : Fin n × Fin n → A} (hx : IsUnit (of x.curry)) :
    ContDiffAt ℝ ∞ (fun y : Fin n × Fin n → A => ent (of y.curry)⁻¹) x := by
  have := FiniteDimensional.complete ℝ A
  refine contDiffAt_pi.2 fun p => ?_
  simp only [ent, inv_def, Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ContDiffAt.mul ?_ (det_smooth _ fun i j => ?_).contDiffAt
  · obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det _).1 hx
    exact ContDiffAt.comp (g := Ring.inverse) x (hu ▸ contDiffAt_ringInverse ℝ u)
      (det_smooth (fun x : Fin n × Fin n → A => of x.curry) fun i j => contDiff_apply ℝ A (i, j)).contDiffAt
  · simp only [updateRow_apply]
    split_ifs
    · exact contDiff_const
    · exact contDiff_apply ℝ A (i, j)

theorem adjoint (β : (Fin n × Fin n → A) → ℂ) (h1 : ContDiff ℝ ∞ β) (h2 : HasCompactSupport β) (h3 : ∀ x ∈ tsupport β, IsUnit (of x.curry)) :
    ∃ β' : (Fin n × Fin n → A) → ℂ, (ContDiff ℝ ∞ β' ∧ HasCompactSupport β' ∧ ∀ x ∈ tsupport β', IsUnit (of x.curry)) ∧
      ∀ g : GL (Fin n) A, β' (ent g.val) = conj (β (ent (g⁻¹).val)) := by
  let ι : (Fin n × Fin n → A) → Fin n × Fin n → A := fun y => ent (of y.curry)⁻¹
  let β' : (Fin n × Fin n → A) → ℂ := fun x => if IsUnit (of x.curry) then conj (β (ι x)) else 0
  have hK : IsCompact (ι '' tsupport β) :=
    h2.isCompact.image_of_continuousOn fun x hx => (inv_smooth (h3 x hx)).continuousAt.continuousWithinAt
  have hs : tsupport β' ⊆ ι '' tsupport β := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    by_cases u : IsUnit (of x.curry)
    · refine ⟨ι x, subset_tsupport _ fun e => hx (by simp [β', e]), ?_⟩
      show ent ((of x.curry)⁻¹)⁻¹ = x
      rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u)]; rfl
    · exact (hx (ite_eq_right u)).elim
  have hu : ∀ x ∈ tsupport β', IsUnit (of x.curry) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hs hx
    exact isUnit_nonsing_inv_iff.2 (h3 y hy)
  refine ⟨β', ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hK.of_isClosed_subset isClosed_closure hs, hu⟩, fun g => ?_⟩
  · by_cases h : x ∈ tsupport β'
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun y => Complex.conjCLE (β (ι y)))
        (Complex.conjCLE.contDiff.contDiffAt.comp x (h1.contDiffAt.comp x (inv_smooth (hu x h)))) ?_
      filter_upwards [units_open.mem_nhds (hu x h)] with y hy
      exact ite_eq_left hy
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 h)
  · refine (ite_eq_left g.isUnit).trans ?_
    rw [Matrix.coe_units_inv]; rfl

theorem near {S : Set (GL (Fin n) A)} (hS : S ∈ 𝓝 1) : ∃ δ > (0 : ℝ), ∀ g : GL (Fin n) A, ‖ent g.val - ent 1‖ ≤ δ → g ∈ S := by
  have := FiniteDimensional.complete ℝ A
  have he : IsEmbedding (Units.val : GL (Fin n) A → _) :=
    Units.isEmbedding_val_mk' (f := fun x => x⁻¹)
      (fun x hx => (continuousAt_matrix_inv x (by
        obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det _).1 hx
        rw [← hu]
        exact NormedRing.inverse_continuousAt u)).continuousWithinAt)
      (fun u => (Matrix.coe_units_inv u).symm)
  have hc : Continuous fun x : Fin n × Fin n → A => (of x.curry : Matrix _ _ _) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
  rw [he.isInducing.nhds_eq_comap] at hS
  obtain ⟨T, hT, hTS⟩ := hS
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hc.continuousAt.preimage_mem_nhds (x := ent 1) hT)
  exact ⟨δ, hδ, fun g hg => hTS (h (a := ent g.val) (mem_closedBall_iff_norm.2 hg))⟩

theorem bumps : ∃ b : ℕ → (Fin n × Fin n → A) → ℝ, (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
    (∀ x ∈ tsupport (b i), IsUnit (of x.curry)) ∧ (∀ x, 0 ≤ b i x) ∧ b i (ent 1) = 1) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ x ∈ tsupport (b i), ‖x - ent 1‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((units_open (A := A) (n := n)).mem_nhds (x := ent 1) isUnit_one)
  let b (i : ℕ) : ContDiffBump (ent 1 : Fin n × Fin n → A) :=
    ⟨δ / ((i : ℝ) + 1) / 2, δ / ((i : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  refine ⟨fun i => b i, fun i => ⟨(b i).contDiff, (b i).hasCompactSupport, fun x hx => h ?_, fun x => (b i).nonneg,
    (b i).one_of_mem_closedBall (Metric.mem_closedBall_self (b i).rIn_pos.le)⟩, fun ε hε => ?_⟩
  · rw [(b i).tsupport_eq] at hx
    exact Metric.closedBall_subset_closedBall (div_le_self hδ.le (le_add_of_nonneg_left i.cast_nonneg)) hx
  · have t : Tendsto (fun i : ℕ => δ / ((i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [t.eventually_le_const hε] with i hi x hx
    rw [(b i).tsupport_eq] at hx
    exact (mem_closedBall_iff_norm.1 hx).trans hi
end mat

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.PeterssonSpectrum

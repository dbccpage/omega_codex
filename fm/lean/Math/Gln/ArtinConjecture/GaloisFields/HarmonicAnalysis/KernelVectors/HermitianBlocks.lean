import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.KernelVectors.TensorBasis
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
open ArtinGalois.BalanceStatements
namespace ArtinGaloisProofs.A6Kern

section tloc
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsProbabilityMeasure μ] {E : ℕ → Submodule ℂ (G → ℂ)}
  {L d L₂ d₂ : ℕ} {e : Fin d → G → ℂ} {j : Fin d → ℕ} {ε : Fin d₂ → G → ℂ} {ι : Fin d₂ → ℕ}

def gg (e : Fin d → G → ℂ) (a b : Fin d) (y : G) : ℂ := e a y * conj (e b y)
def gh (μ : Measure G) (e : Fin d → G → ℂ) (ε : Fin d₂ → G → ℂ) (a b : Fin d) (m : Fin d₂) : ℂ :=
  ∫ y, gg e a b y * conj (ε m y) ∂μ
def KernelFormMatrix (μ : Measure G) (e : Fin d → G → ℂ) (ε : Fin d₂ → G → ℂ) (c : Fin d → ℝ) (m m' : Fin d₂) : ℂ :=
  ∑ p : Fin d × Fin d, ((c p.1 * c p.2 : ℝ) : ℂ) * conj (gh μ e ε p.1 p.2 m) * gh μ e ε p.1 p.2 m'

lemma hermitian_star_HH_swap (c : Fin d → ℝ) (m m' : Fin d₂) : star (KernelFormMatrix μ e ε c m' m) = KernelFormMatrix μ e ε c m m' := by
  unfold KernelFormMatrix; rw [star_sum]; refine Finset.sum_congr rfl fun p _ => ?_
  simp only [star_mul', RCLike.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

lemma HH_posSemidef (c : Fin d → ℝ) (hc : ∀ a, 0 ≤ c a) : (Matrix.of (KernelFormMatrix μ e ε c)).PosSemidef := by
  refine posSemidef_of_eq_gram_sum _ (fun (p : Fin d × Fin d) m => ((Real.sqrt (c p.1 * c p.2) : ℝ) : ℂ) * gh μ e ε p.1 p.2 m) fun m m' => ?_
  unfold KernelFormMatrix; refine Finset.sum_congr rfl fun p _ => ?_
  have hs : ((Real.sqrt (c p.1 * c p.2) : ℝ) : ℂ) * ((Real.sqrt (c p.1 * c p.2) : ℝ) : ℂ) = ((c p.1 * c p.2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (hc _) (hc _))]
  simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
  rw [← hs]; ring

omit [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
lemma Fz_eq (z : Fin d₂ → ℂ) : (fun x => ∑ m, conj (z m) * ε m x) = ∑ m, conj (z m) • ε m := by
  funext x; simp [Finset.sum_apply]

variable (hgb : IsGradedOrthonormalBasis μ E L d e j) (hgb₂ : IsGradedOrthonormalBasis μ E L₂ d₂ ε ι) (hL : 2 * L ≤ L₂)
  (hmul : ∀ k k', ∀ f ∈ E k, ∀ f' ∈ E k', f * f' ∈ E (k + k')) (hcj : ∀ k, ∀ f ∈ E k, star f ∈ E k)
  (c : Fin d → ℝ) (κ : G → ℂ) (hκ : ∀ x x', κ (x⁻¹ * x') = ∑ a, ((c a : ℝ) : ℂ) * conj (e a x) * e a x')
include hgb hgb₂ hL hmul hcj hκ

omit hgb hgb₂ hL hmul hcj in
lemma norm_sq_kernel_eq_sum_products (x x' : G) : ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) =
    ∑ p : Fin d × Fin d, ((c p.1 * c p.2 : ℝ) : ℂ) * conj (gg e p.1 p.2 x) * gg e p.1 p.2 x' := by
  have h1 : ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) = κ (x⁻¹ * x') * conj (κ (x⁻¹ * x')) := by
    rw [Complex.mul_conj']; push_cast; rfl
  rw [h1, hκ, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [gg, map_mul, Complex.conj_ofReal, Complex.conj_conj]; push_cast; ring

omit hgb₂ hL hmul hcj hκ in
lemma continuous_gg (a b : Fin d) : Continuous (gg e a b) := by
  unfold gg; exact continuous_mul_conj (hgb.econt a) (hgb.econt b)

omit hgb₂ hL hmul hcj in
lemma mass (w : ℕ → ℝ) (hw : ∀ a, c a ^ 2 = w (j a)) (x : G) :
    ∫ x', ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∑ a, c a ^ 2 : ℝ) : ℂ) := by
  simp_rw [norm_sq_kernel_eq_sum_products c κ hκ x]
  have hI : ∫ x', ∑ p : Fin d × Fin d, ((c p.1 * c p.2 : ℝ) : ℂ) * conj (gg e p.1 p.2 x) * gg e p.1 p.2 x' ∂μ =
      ∑ p : Fin d × Fin d, ((c p.1 * c p.2 : ℝ) : ℂ) * conj (gg e p.1 p.2 x) * ∫ x', gg e p.1 p.2 x' ∂μ :=
by
    rw [integral_finsetSum _ (fun p _ => (integrable_of_continuous_compact₃ (continuous_gg hgb p.1 p.2)).const_mul _)]
    exact Finset.sum_congr rfl fun p _ => integral_const_mul _ _
  rw [hI]
  have hgi : ∀ p : Fin d × Fin d, ∫ x', gg e p.1 p.2 x' ∂μ = if p.1 = p.2 then 1 else 0 := fun p => hgb.orth p.1 p.2
  simp_rw [hgi, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2), ((c p.1 * c p.2 : ℝ) : ℂ) * conj (gg e p.1 p.2 x) =
      ∑ a, ((c a ^ 2 * ‖e a x‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_bij' (fun p _ => p.1) (fun a _ => (a, a)) (by simp) (by simp) (by simp) (by simp +contextual [Prod.ext_iff]) ?_
    intro p hp
    have : p.2 = p.1 := ((Finset.mem_filter.mp hp).2).symm
    rw [this]; simp only [gg, map_mul, Complex.conj_conj]
    rw [mul_comm (conj (e p.1 x)), Complex.mul_conj']; push_cast; ring
  rw [hdiag]
  have := hgb.sum_weight_mul_norm_sq_basis w x
  simp_rw [hw]; exact_mod_cast this

lemma norm_sq_kernel_eq_hermitian_sum (x x' : G) : ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) = ∑ m, ∑ m', KernelFormMatrix μ e ε c m m' * conj (ε m x) * ε m' x' := by
  have hg : ∀ a b, gg e a b ∈ E (j a + j b) := by
    intro a b
    have : gg e a b = e a * star (e b) := by funext y; simp [gg]
    rw [this]; exact hmul _ _ _ (hgb.deg a).2 _ (hcj _ _ (hgb.deg b).2)
  have hexp : ∀ a b y, gg e a b y = ∑ m, gh μ e ε a b m * ε m y := by
    intro a b y
    have h1 := congrFun (hgb₂.expand (k := j a + j b) (by have := (hgb.deg a).1; have := (hgb.deg b).1; omega) (hg a b)).1 y
    rw [h1]; simp [Finset.sum_apply, gh]
  have h3 : ∀ p : Fin d × Fin d, ((c p.1 * c p.2 : ℝ) : ℂ) * conj (gg e p.1 p.2 x) * gg e p.1 p.2 x' =
      ∑ m, ∑ m', ((c p.1 * c p.2 : ℝ) : ℂ) * conj (gh μ e ε p.1 p.2 m) * gh μ e ε p.1 p.2 m' * conj (ε m x) * ε m' x' := by
    intro p
    have hh : conj (∑ m, gh μ e ε p.1 p.2 m * ε m x) * (∑ m', gh μ e ε p.1 p.2 m' * ε m' x') =
        ∑ m, ∑ m', conj (gh μ e ε p.1 p.2 m * ε m x) * (gh μ e ε p.1 p.2 m' * ε m' x') := by
      rw [map_sum, Finset.sum_mul_sum]
    rw [hexp p.1 p.2 x, hexp p.1 p.2 x', mul_assoc, hh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [map_mul]; ring
  rw [norm_sq_kernel_eq_sum_products c κ hκ x x', Finset.sum_congr rfl fun p _ => h3 p]
  unfold KernelFormMatrix; simp_rw [Finset.sum_mul]
  calc _ = ∑ m, ∑ p : Fin d × Fin d, ∑ m', ((c p.1 * c p.2 : ℝ) : ℂ) * conj (gh μ e ε p.1 p.2 m) *
        gh μ e ε p.1 p.2 m' * conj (ε m x) * ε m' x' := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm

omit hgb hL hmul hcj hκ in
lemma Fz_cont (z : Fin d₂ → ℂ) : Continuous fun x => ∑ m, conj (z m) * ε m x :=
  continuous_finsetSum _ fun m _ => continuous_const.mul (hgb₂.econt m)

lemma form_int (z z' : Fin d₂ → ℂ) :
    ∑ m, ∑ m', star (z m) * KernelFormMatrix μ e ε c m m' * z' m' =
      ∫ x, (∑ m, conj (z m) * ε m x) * ∫ x', ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) * conj (∑ m, conj (z' m) * ε m x') ∂μ ∂μ := by
  set F' : G → ℂ := fun x => ∑ m, conj (z' m) * ε m x with hF'
  set F : G → ℂ := fun x => ∑ m, conj (z m) * ε m x with hF
  have hcoef' : ∀ m', ∫ x', ε m' x' * conj (F' x') ∂μ = z' m' := by
    intro m'
    have := hgb₂.coef (fun m => conj (z' m)) m'
    rw [← Fz_eq, ← hF'] at this
    rw [← Complex.conj_conj (∫ x', ε m' x' * conj (F' x') ∂μ), ← integral_conj]
    simp only [map_mul, Complex.conj_conj]
    simp_rw [mul_comm (conj (ε m' _))]; rw [this, Complex.conj_conj]
  have hcoef : ∀ m, ∫ x, F x * conj (ε m x) ∂μ = conj (z m) := by
    intro m; have := hgb₂.coef (fun m => conj (z m)) m
    rw [← Fz_eq, ← hF] at this; exact this
  have hinner : ∀ x, ∫ x', ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) * conj (F' x') ∂μ = ∑ m, ∑ m', KernelFormMatrix μ e ε c m m' * conj (ε m x) * z' m' := by
    intro x
    have : ∀ x', ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) * conj (F' x') =
        ∑ m, ∑ m', (KernelFormMatrix μ e ε c m m' * conj (ε m x)) * (ε m' x' * conj (F' x')) := by
      intro x'; rw [norm_sq_kernel_eq_hermitian_sum hgb hgb₂ hL hmul hcj c κ hκ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m' _ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall this)]
    rw [int_sum (fun m x' => ∑ m', (KernelFormMatrix μ e ε c m m' * conj (ε m x)) * (ε m' x' * conj (F' x')))
      (fun m => continuous_finsetSum _ fun m' _ => continuous_const.mul (continuous_mul_conj (hgb₂.econt m') (Fz_cont hgb₂ z')))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [int_sum_mul (fun m' x' => ε m' x' * conj (F' x')) (fun m' => continuous_mul_conj (hgb₂.econt m') (Fz_cont hgb₂ z'))]
    simp_rw [hcoef']
  change _ = ∫ x, F x * ∫ x', ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) * conj (F' x') ∂μ ∂μ
  simp_rw [hinner]
  have : ∀ x, F x * ∑ m, ∑ m', KernelFormMatrix μ e ε c m m' * conj (ε m x) * z' m' =
      ∑ m, ∑ m', (KernelFormMatrix μ e ε c m m' * z' m') * (F x * conj (ε m x)) := by
    intro x; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m' _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall this)]
  rw [int_sum (fun m x => ∑ m', (KernelFormMatrix μ e ε c m m' * z' m') * (F x * conj (ε m x)))
    (fun m => continuous_finsetSum _ fun m' _ => continuous_const.mul (continuous_mul_conj (Fz_cont hgb₂ z) (hgb₂.econt m)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [int_sum_mul (fun m' x => F x * conj (ε m x)) (fun m' => continuous_mul_conj (Fz_cont hgb₂ z) (hgb₂.econt m))]
  simp_rw [hcoef]
  exact Finset.sum_congr rfl fun m' _ => by rw [RCLike.star_def]; ring


omit hL hmul hcj hκ in
lemma parseval (y : Fin d₂ → ℂ) : ∫ x, ‖∑ m, y m * ε m x‖ ^ 2 ∂μ = ∑ m, ‖y m‖ ^ 2 := by
  set F : G → ℂ := fun x => ∑ m, y m * ε m x with hF
  have hFc : Continuous F := continuous_finsetSum _ fun m _ => continuous_const.mul (hgb₂.econt m)
  have hco : ∀ n, ∫ x, F x * conj (ε n x) ∂μ = y n := by
    intro n; have := hgb₂.coef y n
    have e : (∑ a, y a • ε a) = F := by funext x; simp [hF, Finset.sum_apply]
    rwa [e] at this
  have h1 : ∫ x, F x * conj (F x) ∂μ = ∑ n, ((‖y n‖ ^ 2 : ℝ) : ℂ) := by
    have : ∀ x, F x * conj (F x) = ∑ n, conj (y n) * (F x * conj (ε n x)) := by
      intro x; conv_lhs => rw [hF]
      simp only [map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall this),
      int_sum_mul (fun n x => F x * conj (ε n x)) (fun n => continuous_mul_conj hFc (hgb₂.econt n))]
    simp_rw [hco]; push_cast
    exact Finset.sum_congr rfl fun n _ => by rw [Complex.conj_mul']
  have h2 : ∀ x, F x * conj (F x) = ((‖F x‖ ^ 2 : ℝ) : ℂ) := fun x => by rw [Complex.mul_conj']; push_cast; rfl
  simp_rw [h2] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1

variable (hconv : ∀ k, ∀ f ∈ E k, (fun x => ∫ x', ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) * f x' ∂μ) ∈ E k)
include hconv

lemma HH_eq_zero_of_block_ne (m m' : Fin d₂) (hne : ι m ≠ ι m') : KernelFormMatrix μ e ε c m m' = 0 := by
  have key : ∀ m m' : Fin d₂, ι m' < ι m → KernelFormMatrix μ e ε c m m' = 0 := by
    intro m m' hlt
    have h := form_int hgb hgb₂ hL hmul hcj c κ hκ (Pi.single m 1) (Pi.single m' 1)
    have hl : (∑ a, ∑ a', star ((Pi.single m (1:ℂ) : Fin d₂ → ℂ) a) * KernelFormMatrix μ e ε c a a' *
        (Pi.single m' (1:ℂ) : Fin d₂ → ℂ) a') = KernelFormMatrix μ e ε c m m' := by
      rw [Finset.sum_eq_single m (by intro b _ hb; simp [hb]) (by simp)]
      rw [Finset.sum_eq_single m' (by intro b _ hb; simp [hb]) (by simp)]
      simp
    have hr : ∀ (n₀ : Fin d₂) (x : G), ∑ n, conj ((Pi.single n₀ (1:ℂ) : Fin d₂ → ℂ) n) * ε n x = ε n₀ x := by
      intro n₀ x; rw [Finset.sum_eq_single n₀ (by intro b _ hb; simp [hb]) (by simp)]; simp
    rw [hl] at h; simp_rw [hr] at h
    rw [h]
    set φ : G → ℂ := fun x => ∫ x', ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) * conj (ε m' x') ∂μ with hφ
    have hφE : φ ∈ E (ι m') := by
      have := hconv _ _ (hcj _ _ (hgb₂.deg m').2)
      simpa [hφ] using this
    have h0 := (hgb₂.expand (hgb₂.deg m').1 (hcj _ _ hφE)).2 m hlt
    have : ∫ x, ε m x * φ x ∂μ = conj (∫ x, star φ x * conj (ε m x) ∂μ) := by
      rw [← integral_conj]; congr 1; funext x; simp [mul_comm]
    rw [this, h0, map_zero]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← hermitian_star_HH_swap, key m' m h, star_zero]
  · exact key m m' h

lemma re_quadratic_form_HH_le (w : ℕ → ℝ) (hw : ∀ a, c a ^ 2 = w (j a)) (hzero : E 0 = Submodule.span ℂ {1}) (Λ : ℕ → ℝ)
    (hΛ0 : Λ 0 = ∑ a, c a ^ 2)
    (hbd : ∀ m, 0 < m → 0 < Λ m ∧ ∀ h : G → ℂ, Continuous h → (∀ f ∈ E (m - 1), ∫ x, h x * f x ∂μ = 0) →
      ∫ x, ‖∫ x', ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) * h x' ∂μ‖ ^ 2 ∂μ ≤ Λ m ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ)
    (m₀ : ℕ) (z : Fin d₂ → ℂ) (hz : ∀ a, ι a ≠ m₀ → z a = 0) :
    (∑ a, ∑ a', star (z a) * KernelFormMatrix μ e ε c a a' * z a').re ≤ Λ m₀ * ∑ a, ‖z a‖ ^ 2 := by
  rw [form_int hgb hgb₂ hL hmul hcj c κ hκ z z]
  set F : G → ℂ := fun x => ∑ m, conj (z m) * ε m x with hF
  change (∫ x, F x * ∫ x', ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) * conj (F x') ∂μ ∂μ).re ≤ _
  have hFc : Continuous F := Fz_cont hgb₂ z
  have hF2 : ∫ x, ‖F x‖ ^ 2 ∂μ = ∑ a, ‖z a‖ ^ 2 := by
    rw [hF, parseval hgb hgb₂ (fun m => conj (z m))]; simp
  have hFE : F ∈ E m₀ := by
    rw [hF, Fz_eq]
    refine Submodule.sum_mem _ fun m _ => ?_
    by_cases hm : ι m = m₀
    · exact Submodule.smul_mem _ _ (hm ▸ (hgb₂.deg m).2)
    · rw [hz m hm]; simp
  have hmass := mass hgb c κ hκ w hw
  rcases Nat.eq_zero_or_pos m₀ with rfl | hpos
  · rw [hzero] at hFE
    obtain ⟨c0, hc0⟩ := Submodule.mem_span_singleton.mp hFE
    have hFx : ∀ x, F x = c0 := fun x => by rw [← hc0]; simp
    simp_rw [hFx] at hF2 ⊢
    simp_rw [integral_mul_const, hmass, integral_const]
    simp only [measure_univ, ENNReal.toReal_one, one_smul, Measure.real, probReal_univ] at hF2 ⊢
    rw [hΛ0, ← hF2]
    have : c0 * (((∑ a, c a ^ 2 : ℝ) : ℂ) * conj c0) = (((∑ a, c a ^ 2) * ‖c0‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [mul_left_comm, Complex.mul_conj']; try ring
    rw [this, Complex.ofReal_re]
    simp
  · obtain ⟨hΛp, hb⟩ := hbd m₀ hpos
    set Ψ : G → ℂ := fun x => ∫ x', ((‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) * conj (F x') ∂μ with hΨ
    have hΨE : Ψ ∈ E m₀ := by
      have := hconv _ _ (hcj _ _ hFE); simpa [hΨ] using this
    have hΨc : Continuous Ψ := hgb₂.cont _ _ hΨE
    have horth : ∀ f ∈ E (m₀ - 1), ∫ x, conj (F x) * f x ∂μ = 0 := by
      intro f hf
      have hfc : Continuous f := hgb₂.cont _ _ hf
      have : ∀ x, conj (F x) * f x = ∑ m, z m * (f x * conj (ε m x)) := by
        intro x; rw [hF]; simp only [map_sum, map_mul, Complex.conj_conj, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [integral_congr_ae (Filter.Eventually.of_forall this),
        int_sum_mul (fun m x => f x * conj (ε m x)) (fun m => continuous_mul_conj hfc (hgb₂.econt m))]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : ι m = m₀
      · have hle := (hgb₂.deg m).1
        rw [(hgb₂.expand (k := m₀ - 1) (by omega) hf).2 m (by omega), mul_zero]
      · rw [hz m hm, zero_mul]
    have hbb := hb (fun x => conj (F x)) (Complex.continuous_conj.comp hFc) horth
    have hnc : ∀ x, ‖conj (F x)‖ = ‖F x‖ := fun x => Complex.norm_conj _
    simp_rw [hnc] at hbb
    have := norm_integral_mul_le_mul_integral_norm_sq F Ψ hFc hΨc (Λ m₀) hΛp hbb
    rw [← hF2]
    exact (Complex.re_le_norm _).trans this

end tloc
end ArtinGaloisProofs.A6Kern

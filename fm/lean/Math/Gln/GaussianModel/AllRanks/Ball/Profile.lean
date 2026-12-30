import Gln.GaussianModel.AllRanks.Ball.Addition
import Gln.GaussianModel.AllRanks.TestFunctions.Ideles

noncomputable section
namespace Grand.Ball
open Filter Topology Set MeasureTheory
open scoped CompactlySupported Pointwise

abbrev CompactlySupportedFunctions (n : ℕ) := C_c(Fin n → 𝔸, ℝ)

namespace CompactlySupportedFunctions
variable {n : ℕ} {φ ψ : CompactlySupportedFunctions n}

def Nonneg (φ : CompactlySupportedFunctions n) : Prop := ∀ u, 0 ≤ φ u

def cv (φ ψ : CompactlySupportedFunctions n) : CompactlySupportedFunctions n :=
  ⟨⟨fun u => ∫ v, φ v * ψ (u - v), ψ.2.continuous_convolution_right (.mul ℝ ℝ) φ.integrable.locallyIntegrable ψ.1.2⟩, φ.2.convolution (.mul ℝ ℝ) ψ.2⟩
def tr (v : Fin n → 𝔸) (φ : CompactlySupportedFunctions n) : CompactlySupportedFunctions n := ⟨⟨fun u => φ (u - v), by fun_prop⟩, φ.2.comp_homeomorph (.subRight v)⟩
def sc (k : ℚˣ) (φ : CompactlySupportedFunctions n) : CompactlySupportedFunctions n := ⟨⟨fun u => φ ((k : ℚ) • u), by fun_prop⟩, φ.2.comp_homeomorph (.smulOfNeZero (k : ℚ) k.ne_zero)⟩
def cor (φ ψ : CompactlySupportedFunctions n) : CompactlySupportedFunctions n := cv φ (sc (-1) ψ)

theorem compactConvolution_apply (φ ψ : CompactlySupportedFunctions n) (u) : cv φ ψ u = ∫ v, φ v * ψ (u - v) := rfl
@[simp] theorem tr_apply (v) (φ : CompactlySupportedFunctions n) (u) : tr v φ u = φ (u - v) := rfl
@[simp] theorem sc_apply (k) (φ : CompactlySupportedFunctions n) (u) : sc k φ u = φ ((k : ℚ) • u) := rfl
theorem cor_apply (φ ψ : CompactlySupportedFunctions n) (u) : cor φ ψ u = ∫ v, φ (u + v) * ψ v := by rw [cor, compactConvolution_apply, ← integral_add_left_eq_self _ u]; simp
theorem Nonneg.cv (a : φ.Nonneg) (b : ψ.Nonneg) : (cv φ ψ).Nonneg := fun _ => integral_nonneg fun _ => mul_nonneg (a _) (b _)
theorem Nonneg.cor (a : φ.Nonneg) (b : ψ.Nonneg) : (cor φ ψ).Nonneg := a.cv fun _ => b _

theorem integrable_mul (φ : CompactlySupportedFunctions n) {f : (Fin n → 𝔸) → ℝ} (c : Continuous f) : Integrable fun u => φ u * f u :=
  (φ.1.2.mul c).integrable_of_hasCompactSupport φ.2.mul_right

theorem integral_mul_pos (p : φ.Nonneg) {f : (Fin n → 𝔸) → ℝ} (c : Continuous f) (q : ∀ u, 0 ≤ f u) {u} (z : φ u * f u ≠ 0) : 0 < ∫ u, φ u * f u :=
  (φ.1.2.mul c).integral_pos_of_hasCompactSupport_nonneg_nonzero φ.2.mul_right (fun _ => mul_nonneg (p _) (q _)) z

theorem cor_pos (p : φ.Nonneg) (z : φ 0 ≠ 0) : 0 < cor φ φ 0 := integral_mul_pos p (by fun_prop) (fun _ => p _) (u := 0) (by simpa)

theorem exists_cor_ne {u} (z : cor φ ψ u ≠ 0) : ∃ v, φ (u + v) ≠ 0 ∧ ψ v ≠ 0 :=
  (exists_ne_zero_of_integral_ne_zero (cor_apply φ ψ u ▸ z)).imp fun _ h => ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

theorem exists_one {K U : Set (Fin n → 𝔸)} (c : IsCompact K) (o : IsOpen U) (s : K ⊆ U) : ∃ φ : CompactlySupportedFunctions n, φ.Nonneg ∧ (∀ u ∈ K, φ u = 1) ∧ (∀ u, φ u ≠ 0 → u ∈ U) ∧ ∀ u, φ u ≤ 1 :=
  let ⟨f, a, b, k, l⟩ := exists_continuous_one_zero_of_isCompact c o.isClosed_compl (disjoint_compl_right_iff_subset.2 s)
  ⟨⟨f, k⟩, fun u => (l u).1, a, fun _ => Not.imp_symm (b ·), fun u => (l u).2⟩

theorem exists_small {U : Set (Fin n → 𝔸)} (m : U ∈ 𝓝 0) : ∃ φ : CompactlySupportedFunctions n, φ.Nonneg ∧ φ 0 ≠ 0 ∧ ∫ u, φ u = 1 ∧ ∀ u, φ u ≠ 0 → u ∈ U := by
  obtain ⟨φ, p, o, s, -⟩ := exists_one isCompact_singleton isOpen_interior (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 m))
  have : 0 < ∫ u, φ u := by simpa using integral_mul_pos p (f := 1) continuous_const (by simp) (u := 0) (by simp [o 0 rfl])
  exact ⟨(∫ u, φ u)⁻¹ • φ, fun u => mul_nonneg (by positivity) (p u), by simp [o 0 rfl, this.ne'], by simp [integral_const_mul, this.ne'],
    fun u z => interior_subset (s u (right_ne_zero_of_mul z))⟩

theorem exists_small_cor {U : Set (Fin n → 𝔸)} (m : U ∈ 𝓝 0) : ∃ φ : CompactlySupportedFunctions n, φ.Nonneg ∧ φ 0 ≠ 0 ∧ ∀ u, cor φ φ u ≠ 0 → u ∈ U := by
  obtain ⟨W, w, s⟩ := exists_nhds_half_neg m
  obtain ⟨φ, p, z, -, k⟩ := exists_small w
  exact ⟨φ, p, z, fun u z => let ⟨v, a, b⟩ := exists_cor_ne z; by simpa using s _ (k _ a) _ (k _ b)⟩

theorem exists_bound (φ : CompactlySupportedFunctions n) : ∃ M > 0, ∀ u, |φ u| ≤ M := by simpa using (φ.2.isCompact_range φ.1.2).isBounded.exists_pos_norm_le

theorem exists_dominate (p : φ.Nonneg) (z : φ 0 ≠ 0) (ψ : CompactlySupportedFunctions n) : ∃ Φ : CompactlySupportedFunctions n, Φ.Nonneg ∧ ∀ u, |ψ u| ≤ cv Φ φ u := by
  obtain ⟨Φ, q, o, -⟩ := exists_one ψ.2 isOpen_univ (subset_univ _)
  obtain ⟨c, pos, l⟩ := IsCompact.exists_forall_le' ψ.2 (cv Φ φ).1.2.continuousOn (a := 0) fun u m =>
    integral_mul_pos q (f := fun v => φ (u - v)) (by fun_prop) (fun _ => p _) (u := u) (by simpa [o u m])
  obtain ⟨M, m, b⟩ := exists_bound ψ
  refine ⟨(M / c) • Φ, fun u => mul_nonneg (by positivity) (q u), fun u => ?_⟩
  rw [show cv ((M / c) • Φ) φ u = M / c * cv Φ φ u by simp [compactConvolution_apply, mul_assoc, integral_const_mul]]
  by_cases e : ψ u = 0
  · rw [e, abs_zero]; exact mul_nonneg (by positivity) (q.cv p u)
  · exact (b u).trans ((div_mul_cancel₀ M pos.ne').ge.trans (by gcongr; exact l u (subset_tsupport _ e)))

theorem exists_approx (φ : CompactlySupportedFunctions n) : ∃ Φ : CompactlySupportedFunctions n, ∀ ε > 0, ∃ ψ : CompactlySupportedFunctions n, ∀ u, |cv ψ φ u - φ u| ≤ ε * Φ u := by
  obtain ⟨K, c, m⟩ := exists_compact_mem_nhds (0 : Fin n → 𝔸)
  have k : IsCompact (tsupport φ + K) := IsCompact.add φ.2 c
  obtain ⟨Φ, q, o, -⟩ := exists_one k isOpen_univ (subset_univ _)
  refine ⟨Φ, fun ε e => ?_⟩
  have : ∀ᶠ v in 𝓝 0, ∀ u, |φ (u - v) - φ u| ≤ ε * Φ u := by
    filter_upwards [m, k.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun v u => |φ (u - v) - φ u| ≤ ε) fun u _ =>
      (Continuous.tendsto' (by fun_prop) (0, u) 0 (by simp)).eventually_le_const e] with v a b u
    by_cases i : u ∈ tsupport φ + K
    · simpa [o u i] using b u i
    · rw [image_eq_zero_of_notMem_tsupport fun h => i ⟨u - v, h, v, a, by simp⟩, image_eq_zero_of_notMem_tsupport fun h => i ⟨u, h, 0, mem_of_mem_nhds m, by simp⟩]
      simpa using mul_nonneg e.le (q u)
  obtain ⟨ψ, p, -, one, s⟩ := exists_small this
  refine ⟨ψ, fun u => ?_⟩
  have := norm_integral_le_of_norm_le (μ := volume) (f := fun v => ψ v * φ (u - v) - ψ v * φ u) (ψ.integrable.mul_const (ε * Φ u)) (.of_forall fun v => by
    by_cases z : ψ v = 0
    · simp [z]
    · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (p v)]; exact mul_le_mul_of_nonneg_left (s v z u) (p v))
  rwa [integral_sub (integrable_mul ψ (by fun_prop)) (integrable_mul ψ (by fun_prop)), integral_mul_const, integral_mul_const, one, one_mul, one_mul] at this

end CompactlySupportedFunctions
open CompactlySupportedFunctions

variable {X : Type*} [Space X]

section Density
variable {Y : Type*} [MeasureSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y] {π : Y → X} {φ : Y → ℝ}

theorem integrable_dens (c : Continuous π) (i : Integrable φ) (h : C(X, ℝ)) : Integrable fun y => φ y * h (π y) :=
  i.mul_bdd (h.2.comp c).aestronglyMeasurable (.of_forall fun _ => h.norm_coe_le_norm _)

theorem abs_dens_le (i : Integrable φ) (h : C(X, ℝ)) : |∫ y, φ y * h (π y)| ≤ (∫ y, |φ y|) * ‖h‖ :=
  (norm_integral_le_of_norm_le (f := fun y => φ y * h (π y)) (i.abs.mul_const ‖h‖) (.of_forall fun _ => norm_mul_le_of_le le_rfl (h.norm_coe_le_norm _))).trans_eq (integral_mul_const ..)

def dens (c : Continuous π) (i : Integrable φ) : Meas X := LinearMap.mkContinuous (𝕜 := ℝ) (σ := .id ℝ) (E := C(X, ℝ))
  ⟨⟨fun h => ∫ y, φ y * h (π y), fun g h => by simp [mul_add, integral_add, integrable_dens c i]⟩, fun t h => by simp [mul_left_comm _ t, integral_const_mul]⟩ _ (abs_dens_le i)

theorem dens_apply (c : Continuous π) (i : Integrable φ) (h) : dens c i h = ∫ y, φ y * h (π y) := rfl

end Density

def avg : CompactlySupportedFunctions (Space.n X) →ₗ[ℝ] Meas X where
  toFun φ := dens continuous_tor φ.integrable
  map_add' φ ψ := by ext h; simp [dens_apply, add_mul, integral_add, integrable_dens (X := X) continuous_tor, φ.integrable, ψ.integrable]
  map_smul' t φ := by ext h; simp [dens_apply, mul_assoc, integral_const_mul]

variable (φ ψ : CompactlySupportedFunctions (Space.n X))

theorem avg_apply (h) : avg φ h = ∫ u, φ u * h (tor u) := rfl
theorem avg_one : avg φ 1 = ∫ u, φ u := by simp [avg_apply]
theorem norm_avg_le : ‖avg φ‖ ≤ ∫ u, |φ u| := ContinuousLinearMap.opNorm_le_bound _ (by positivity) (abs_dens_le φ.integrable)

theorem avg_tr (v) : avg (tr v φ) = dirac (tor v) ⊚ avg φ := by
  ext h; rw [avg_apply, ← integral_add_left_eq_self _ v]; simp [conv_apply, avg_apply]

theorem avg_sc (k) : avg (sc k φ) = push k⁻¹ (avg φ) := by
  ext h; rw [push_apply, avg_apply φ, ← 𝔸.integral_rat_smul k.ne_zero]; simp [avg_apply, ← smul_tor]

theorem avg_compactConvolution : avg (cv φ ψ) = avg φ ⊚ avg ψ := by
  ext h
  simp only [mul_apply, avg_apply, compactConvolution_apply, ← integral_mul_const]
  rw [integral_integral_swap]
  · congr 1; ext v; simp only [mul_assoc, integral_const_mul]; exact congr(_ * $(avg_tr ψ v) h)
  · exact (φ.integrable.convolution_integrand (.mul ℝ ℝ) ψ.integrable).mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun p => h.norm_coe_le_norm (tor p.1))

theorem avg_cor : avg (cor φ ψ) = avg φ ⊚ rev (avg ψ) := by simp [cor, avg_compactConvolution, avg_sc]

variable {φ ψ}

theorem CompactlySupportedFunctions.Nonneg.avg (p : φ.Nonneg) : Pos (avg φ) := fun _ l => integral_nonneg fun _ => mul_nonneg (p _) (l _)

theorem avg_mono (l : ∀ u, φ u ≤ ψ u) {h : C(X, ℝ)} (p : ∀ x, 0 ≤ h x) : avg φ h ≤ avg ψ h := by
  simpa using Nonneg.avg (φ := ψ - φ) (fun u => sub_nonneg.2 (l u)) p

theorem avg_eq_zero {h : C(X, ℝ)} (z : ∀ u, φ u ≠ 0 → h (tor u) = 0) : avg φ h = 0 :=
  integral_eq_zero_of_ae (.of_forall fun u => mul_eq_zero_of_ne_zero_imp_eq_zero (z u))

end Grand.Ball

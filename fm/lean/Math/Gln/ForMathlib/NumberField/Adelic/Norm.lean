import Gln.ForMathlib.Height.House
import Gln.ForMathlib.NumberField.Discriminant.Basic

open Module Real Function Filter IsDedekindDomain

theorem Filter.Eventually.finite_range {α β : Type*} {f : α → β} {b : β}
    (eq : ∀ᶠ a in cofinite, f a = b) :
    (Set.range f).Finite :=
  ((Set.Finite.image f eq).insert b).subset
    (Set.range_subset_iff.2 fun a ↦ or_iff_not_imp_left.2 (⟨a, ·, rfl⟩))

namespace NumberField

variable {K V W ι : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

section Radii

variable {r : Place K → ℝ}

theorem placeAverage_nonneg_of_abs_le {c : K} (hc : c ≠ 0) (le : ∀ w, w.abs c ≤ exp (r w))
    (hr : r.HasFiniteSupport := by fun_prop) : 0 ≤ placeAverage r :=
  (placeAverage_log_abs c).ge.trans <|
    placeAverage_mono fun w ↦ (log_le_iff_le_exp (w.abs.pos hc)).2 (le w)

theorem exists_forall_eq_mul_valueGroupStep (hr : r.HasFiniteSupport)
    (mem : ∀ w, r w ∈ w.valueGroup) :
    ∃ n : HeightOneSpectrum (𝓞 K) → ℤ, n.HasFiniteSupport ∧
      ∀ v, r (.finite v) = n v * (Place.finite v).valueGroupStep := by
  choose n hn using fun v ↦ AddSubgroup.mem_zmultiples_iff.1 (mem (.finite v))
  refine ⟨n, (Place.hasFiniteSupport_iff_comp_finite.1 hr).subset fun v ↦ ?_, by simp [← hn]⟩
  simp [← hn, (Place.valueGroupStep_finite_pos v).ne']

end Radii

variable (K V ι) in
structure AdelicNorm where
  forms : Place K → V →ₗ[K] ι → K
  side : Place K → ι → ℝ
  injective : ∀ w, Injective (forms w)
  finite_range : (Set.range forms).Finite
  hasFiniteSupport_side : HasFiniteSupport side
  side_mem : ∀ w i, side w i ∈ w.valueGroup

namespace AdelicNorm

variable (N : AdelicNorm K V ι)

@[coe] noncomputable def toFun (w : Place K) (x : V) : ℝ :=
  ⨆ i, exp (-N.side w i) * w.abs (N.forms w x i)

noncomputable instance : CoeFun (AdelicNorm K V ι) fun _ ↦ Place K → V → ℝ := ⟨toFun⟩

theorem nonneg (w : Place K) (x : V) : 0 ≤ N w x := iSup_nonneg fun _ ↦ by positivity

theorem smul_eq (w : Place K) (c : K) (x : V) : N w (c • x) = w.abs c * N w x := by
  simp [toFun, mul_iSup_of_nonneg (w.abs.nonneg c), mul_left_comm]

@[simp] theorem apply_zero (w : Place K) : N w 0 = 0 := by simp [toFun]

@[simp] theorem apply_neg (w : Place K) (x : V) : N w (-x) = N w x := by simp [toFun]

def comap (f : W →ₗ[K] V) (hf : Injective f) : AdelicNorm K W ι :=
  { N with
    forms w := N.forms w ∘ₗ f
    injective w := (N.injective w).comp hf
    finite_range := by simpa only [← Set.range_comp'] using N.finite_range.image (· ∘ₗ f) }

abbrev restrict (U : Submodule K V) : AdelicNorm K U ι := N.comap U.subtype U.injective_subtype

@[simp] theorem comap_apply {f : W →ₗ[K] V} (hf : Injective f) (w : Place K) (x : W) :
    N.comap f hf w x = N w (f x) := rfl

def IsShort (t : ℝ) (x : V) : Prop := ∀ w, N w x ≤ exp (w.arch * t)

def IsShortForm (U : Submodule K V) (s : ℝ) (φ : Dual K V) : Prop :=
  ∃ β, HasFiniteSupport β ∧ placeAverage β ≤ s ∧ ∀ w, ∀ x ∈ U, w.abs (φ x) ≤ exp (β w) * N w x

def MeanLogDistLE (U : Submodule K V) (t : ℝ) (x : V) : Prop :=
  ∃ μ, HasFiniteSupport μ ∧ placeAverage μ ≤ t ∧ ∀ w, ∃ z ∈ U, N w (x + z) ≤ exp (μ w)

section

variable {N} {U U' : Submodule K V} {s t : ℝ} {x : V} {β : Place K → ℝ}

theorem IsShort.mono (hx : N.IsShort s x) (hst : s ≤ t) : N.IsShort t x :=
  fun w ↦ (hx w).trans (by gcongr)

theorem IsShortForm.mono {φ : Dual K V} (short : N.IsShortForm U' s φ) (le : U ≤ U')
    (hst : s ≤ t := by rfl) : N.IsShortForm U t φ :=
  have ⟨β, finite, average, bounded⟩ := short
  ⟨β, finite, average.trans hst, fun w x hx ↦ bounded w x (le hx)⟩

theorem meanLogDistLE_of_mem (hx : x ∈ U) : N.MeanLogDistLE U t x :=
  ⟨(·.arch * t), by fun_prop, by simp, fun _ ↦ ⟨_, neg_mem hx, by simp [exp_nonneg]⟩⟩

namespace MeanLogDistLE

variable (h : N.MeanLogDistLE U s x)
include h

theorem mono (hst : s ≤ t) (le : U ≤ U' := by rfl) : N.MeanLogDistLE U' t x :=
  h.imp fun _ ⟨finite, average, near⟩ ↦ ⟨finite, average.trans hst,
    fun w ↦ (near w).imp fun _ ↦ .imp_left (@le _)⟩

theorem map {κ : Type*} {N' : AdelicNorm K W κ} {φ : V →ₗ[K] W} {T : Submodule K W}
    (le : U ≤ T.comap φ) (hβ : HasFiniteSupport β)
    (bounded : ∀ w, ∀ z ∈ U, ∃ y ∈ T, N' w (φ (x + z) + y) ≤ exp (β w) * N w (x + z)) :
    N'.MeanLogDistLE T (placeAverage β + s) (φ x) := by
  obtain ⟨μ, _, average, near⟩ := h
  refine ⟨fun w ↦ β w + μ w, by fun_prop, by grw [placeAverage_add, average], fun w ↦ ?_⟩
  obtain ⟨z, hz, norm_le⟩ := near w
  obtain ⟨y, hy, image_le⟩ := bounded w z hz
  exact ⟨φ z + y, add_mem (le hz) hy, by grw [← add_assoc, ← map_add, image_le, norm_le, exp_add]⟩

end MeanLogDistLE

theorem IsShortForm.add_nonneg {φ : Dual K V} (short : N.IsShortForm U' s φ)
    (near : N.MeanLogDistLE U t x) (le : U ≤ U' ⊓ φ.ker) (hx : x ∈ U') (ne : φ x ≠ 0) :
    0 ≤ s + t := by
  obtain ⟨β, _, β_le, bounded⟩ := short
  obtain ⟨μ, _, μ_le, near⟩ := near
  have value_le (w : Place K) : w.abs (φ x) ≤ exp (β w + μ w) := by
    obtain ⟨z, hz, norm_le⟩ := near w
    calc w.abs (φ x) = w.abs (φ (x + z)) := by simp [φ.mem_ker.1 (le hz).2]
      _ ≤ exp (β w + μ w) := by grw [bounded w _ (add_mem hx (le hz).1), norm_le, exp_add]
  grw [placeAverage_nonneg_of_abs_le ne value_le, placeAverage_add, β_le, μ_le]

theorem IsShortForm.absLogHeight_le {α : Type*} [Finite α] {φ : Dual K V} {r : α → V}
    {μ : Place K → ℝ} (short : N.IsShortForm U s φ) (mem : ∀ i, r i ∈ U)
    (le : ∀ w i, N w (r i) ≤ exp (μ w)) (ne : φ ∘ r ≠ 0) (hμ : HasFiniteSupport μ := by fun_prop) :
    absLogHeight (φ ∘ r) ≤ s + placeAverage μ := by
  obtain ⟨β, _, average, bounded⟩ := short
  have value_le (w : Place K) (i) : w.abs (φ (r i)) ≤ exp (β w + μ w) := by
    grw [bounded w _ (mem i), le, exp_add]
  grw [absLogHeight_le_placeAverage ne value_le, placeAverage_add, average]

end

variable [Finite ι] {w : Place K} {x : V} {r t : ℝ}

theorem le_iff (hr : 0 ≤ r) : N w x ≤ r ↔ ∀ i, w.abs (N.forms w x i) ≤ exp (N.side w i) * r := by
  simp only [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
  exact ⟨fun le i ↦ (Finite.le_ciSup _ i).trans le, (Real.iSup_le · hr)⟩

theorem abs_forms_le (i : ι) : w.abs (N.forms w x i) ≤ exp (N.side w i) * N w x :=
  (N.le_iff (N.nonneg w x)).1 le_rfl i

theorem isShort_iff : N.IsShort t x ↔ ∀ w i, w.abs (N.forms w x i) ≤
    exp (N.side w i + w.arch * t) := by
  simp only [IsShort, N.le_iff (exp_nonneg _), exp_add]

variable (w) in
theorem pos (hx : x ≠ 0) : 0 < N w x :=
  have ⟨i, ne⟩ := ne_iff.1 ((map_ne_zero_iff _ (N.injective w)).2 hx)
  pos_of_mul_pos_right ((w.abs.pos ne).trans_le (N.abs_forms_le i)) (exp_nonneg _)

theorem exists_forms_eq (pos : 0 < N w x) :
    ∃ i, N.forms w x i ≠ 0 ∧ exp (-N.side w i) * w.abs (N.forms w x i) = N w x := by
  cases isEmpty_or_nonempty ι
  · simp [toFun] at pos
  obtain ⟨i, eq : _ = N w x⟩ :=
    exists_eq_ciSup_of_finite (f := fun i ↦ exp (-N.side w i) * w.abs (N.forms w x i))
  exact ⟨i, fun zero ↦ by simp [← eq, zero] at pos, eq⟩

variable (w) in
theorem log_mem_valueGroup (hx : x ≠ 0) : log (N w x) ∈ w.valueGroup := by
  obtain ⟨i, ne, eq⟩ := N.exists_forms_eq (N.pos w hx)
  simp [← eq, ne, log_mul, add_mem, N.side_mem]

@[fun_prop] theorem hasFiniteSupport_log (x : V) : HasFiniteSupport fun w ↦ log (N w x) := by
  let S (φ : V →ₗ[K] ι → K) := support fun w : Place K ↦ log (⨆ i, w.abs (φ x i))
  have finite (φ) : (S φ).Finite := show HasFiniteSupport _ by fun_prop
  have subset : support (fun w ↦ log (N w x)) ⊆ support N.side ∪ ⋃ φ ∈ Set.range N.forms, S φ := by
    intro w ne
    by_cases zero : N.side w = 0
    · exact .inr (Set.mem_biUnion (Set.mem_range_self w) (by simpa [S, toFun, zero] using ne))
    · exact .inl zero
  exact (N.hasFiniteSupport_side.union (N.finite_range.biUnion fun φ _ ↦ finite φ)).subset subset

omit [Finite ι]

variable (K ι) in
def supNorm : AdelicNorm K (ι → K) ι where
  forms _ := .id
  side := 0
  injective _ := injective_id
  finite_range := Set.finite_range_const
  hasFiniteSupport_side := by simp [HasFiniteSupport]
  side_mem _ _ := zero_mem _

theorem supNorm_apply (w : Place K) (x : ι → K) : supNorm K ι w x = ⨆ i, w.abs (x i) := by
  simp [supNorm, toFun]

theorem supNorm_apply_le_iff [Finite ι] {x : ι → K} (hr : 0 ≤ r) :
    supNorm K ι w x ≤ r ↔ ∀ i, w.abs (x i) ≤ r := by
  simp [le_iff _ hr, supNorm]

end AdelicNorm

end NumberField

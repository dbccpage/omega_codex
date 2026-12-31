import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.StableLattice.IntegerEmbedding

set_option linter.unusedSectionVars false

noncomputable section

namespace PadicSections
namespace G
namespace ColumnSpanLattice

open FunctionFieldLFunctionRoots PadicIntegerEmbedding

attribute [local instance] CoefficientRingDVR.padicIntAlgebra₃

variable {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  {G : Type} [Group G] {m : Type} [Fintype m] [DecidableEq m]

theorem bound [TopologicalSpace G] [CompactSpace G] (W : G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))
    (hc : ∀ i k, Continuous fun g => (W g).val i k) :
    ∃ N : ℕ, ∀ g i k, ‖((l : ℕ) : EllAdicAlgClosure l) ^ N * (W g).val i k‖ ≤ 1 := by
  have hf : Continuous fun g => ∑ i, ∑ k, ‖(W g).val i k‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => (hc i k).norm
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).bddAbove
  have h0 := norm_prime_Om_pos l
  have h1 := norm_prime_Om_lt_one l
  have hgt : 1 < ‖((l : ℕ) : EllAdicAlgClosure l)‖⁻¹ := one_lt_inv₀ h0 |>.mpr h1
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C hgt
  refine ⟨N, fun g i k => ?_⟩
  have hle : ‖(W g).val i k‖ ≤ C := by
    have hs : ∑ i, ∑ k, ‖(W g).val i k‖ ≤ C := hC ⟨g, Set.mem_univ _, rfl⟩
    have hi : ∑ k, ‖(W g).val i k‖ ≤ ∑ i, ∑ k, ‖(W g).val i k‖ :=
      Finset.single_le_sum (f := fun i => ∑ k, ‖(W g).val i k‖)
        (fun i _ => Finset.sum_nonneg fun k _ => norm_nonneg _) (Finset.mem_univ i)
    have hk : ‖(W g).val i k‖ ≤ ∑ k, ‖(W g).val i k‖ :=
      Finset.single_le_sum (f := fun k => ‖(W g).val i k‖) (fun k _ => norm_nonneg _) (Finset.mem_univ k)
    linarith
  rw [norm_mul, norm_pow]
  have hpN : 0 < ‖((l : ℕ) : EllAdicAlgClosure l)‖ ^ N := by positivity
  calc ‖((l : ℕ) : EllAdicAlgClosure l)‖ ^ N * ‖(W g).val i k‖ ≤ ‖((l : ℕ) : EllAdicAlgClosure l)‖ ^ N * C :=
        mul_le_mul_of_nonneg_left hle hpN.le
    _ ≤ ‖((l : ℕ) : EllAdicAlgClosure l)‖ ^ N * (‖((l : ℕ) : EllAdicAlgClosure l)‖⁻¹) ^ N :=
        mul_le_mul_of_nonneg_left hN.le hpN.le
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow]

def cols (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (N : ℕ) :
    Set (m → integralClosure ℤ_[l] E) :=
  {x | ∃ g i, ∀ k, integersEmbedding₂ j (x k) = ((l : ℕ) : EllAdicAlgClosure l) ^ N * (W g).val k i}

def lat (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (N : ℕ) :
    Submodule (integralClosure ℤ_[l] E) (m → integralClosure ℤ_[l] E) :=
  Submodule.span _ (cols j W N)

theorem col_ex (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))
    (hE : ∀ g i k, ∃ x : E, j x = (W g).val i k) (N : ℕ)
    (hN : ∀ g i k, ‖((l : ℕ) : EllAdicAlgClosure l) ^ N * (W g).val i k‖ ≤ 1) (g : G) (i : m) :
    ∃ x : m → integralClosure ℤ_[l] E, ∀ k, integersEmbedding₂ j (x k) = ((l : ℕ) : EllAdicAlgClosure l) ^ N * (W g).val k i := by
  choose y hy using fun k => hE g k i
  have hm : ∀ k, ((l : ℕ) : E) ^ N * y k ∈ integralClosure ℤ_[l] E := fun k =>
    mem_of j _ (by rw [map_mul, map_pow, map_natCast, hy]; exact hN g k i)
  refine ⟨fun k => ⟨_, hm k⟩, fun k => ?_⟩
  rw [integersEmbedding_apply]
  show j (((l : ℕ) : E) ^ N * y k) = _
  rw [map_mul, map_pow, map_natCast, hy]

theorem stable (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))
    (hE : ∀ g i k, ∃ x : E, j x = (W g).val i k) (N : ℕ)
    (hN : ∀ g i k, ‖((l : ℕ) : EllAdicAlgClosure l) ^ N * (W g).val i k‖ ≤ 1) (g : G) :
    ∀ x ∈ lat j W N, ∃ y ∈ lat j W N, ∀ k, integersEmbedding₂ j (y k) = ∑ k', (W g).val k k' * integersEmbedding₂ j (x k') := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g', i, hg'⟩ := hx
    obtain ⟨y, hy⟩ := col_ex j W hE N hN (g * g') i
    refine ⟨y, Submodule.subset_span ⟨g * g', i, hy⟩, fun k => ?_⟩
    rw [hy, map_mul, Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [hg']; ring
  | zero => exact ⟨0, Submodule.zero_mem _, fun k => by simp⟩
  | add x x' _ _ h h' =>
    obtain ⟨y, hy, e⟩ := h
    obtain ⟨y', hy', e'⟩ := h'
    refine ⟨y + y', Submodule.add_mem _ hy hy', fun k => ?_⟩
    simp only [Pi.add_apply, map_add, e, e', mul_add, Finset.sum_add_distrib]
  | smul a x _ h =>
    obtain ⟨y, hy, e⟩ := h
    refine ⟨a • y, Submodule.smul_mem _ a hy, fun k => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    ring

theorem ev_mem (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (N : ℕ) (i : m) :
    (Pi.single i (((l : ℕ) : integralClosure ℤ_[l] E) ^ N) : m → _) ∈ lat j W N := by
  refine Submodule.subset_span ⟨1, i, fun k => ?_⟩
  rw [map_one, Units.val_one]
  by_cases h : k = i
  · subst h; simp
  · simp [h, Matrix.one_apply_ne h]

end ColumnSpanLattice
end G
end PadicSections

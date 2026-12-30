import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.SurjectivityStatement
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FreeProLCocycles.AdicModules

set_option linter.unusedSectionVars false

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace LatticeNormIdeal

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums Classical

variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {m : Type} [Fintype m] [DecidableEq m]

theorem norm_prime_lt_one_of_mem_span_iff (j : O →+* EllAdicAlgClosure l) (hj : ∀ (o : O) (c : ℕ), o ∈ Ideal.span {(l : O) ^ c} ↔ ‖j o‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c) :
    ‖(l : EllAdicAlgClosure l)‖ < 1 := by
  by_contra h'
  have h := not_lt.mp h'
  have h1 : (1 : O) ∈ Ideal.span {(l : O) ^ 1} := (hj 1 1).mpr (by simpa using h)
  rw [pow_one, Ideal.mem_span_singleton'] at h1
  obtain ⟨a, ha⟩ := h1
  exact AdicFiniteModuleBasics.not_isUnit l O (isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm]; exact ha⟩)

theorem norm_map_le_one_of_mem_span_iff (j : O →+* EllAdicAlgClosure l) (hj : ∀ (o : O) (c : ℕ), o ∈ Ideal.span {(l : O) ^ c} ↔ ‖j o‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c)
    (o : O) : ‖j o‖ ≤ 1 := by
  have := (hj o 0).mp (by simp)
  simpa using this

theorem norm_prime_pos₉ : 0 < ‖(l : EllAdicAlgClosure l)‖ := by
  have : (l : EllAdicAlgClosure l) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  exact norm_pos_iff.mpr this

theorem mulVec_norm (A : Matrix m m (EllAdicAlgClosure l)) (v : m → EllAdicAlgClosure l) :
    ‖A.mulVec v‖ ≤ (∑ i, ∑ k, ‖A i k‖) * ‖v‖ := by
  have hs : 0 ≤ ∑ i, ∑ k, ‖A i k‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hs (norm_nonneg _))).mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ k, A i k * v k‖ ≤ ∑ k, ‖A i k * v k‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖A i k‖ * ‖v‖ := Finset.sum_le_sum fun k _ =>
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (norm_nonneg _))
    _ = (∑ k, ‖A i k‖) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ (∑ i, ∑ k, ‖A i k‖) * ‖v‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ k, ‖A i k‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)) (norm_nonneg _)

theorem mem_J_iff (c : ℕ) (h : Module.Dual O (m → O)) :
    h ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Module.Dual O (m → O))) ↔
      ∀ i, h (Pi.single i 1) ∈ Ideal.span {(l : O) ^ c} := by
  constructor
  · intro hh i
    refine Submodule.smul_induction_on hh ?_ ?_
    · intro a ha f _
      simpa using (Ideal.span {(l : O) ^ c}).mul_mem_right (f (Pi.single i 1)) ha
    · intro f g hf hg
      simpa using (Ideal.span {(l : O) ^ c}).add_mem hf hg
  · intro hh
    choose a ha using fun i => Ideal.mem_span_singleton'.mp (hh i)
    have e : h = ∑ i, (a i * (l : O) ^ c) • (LinearMap.proj i : (m → O) →ₗ[O] O) := by
      apply LinearMap.pi_ext
      intro i x
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb.symm]) (fun h => absurd (Finset.mem_univ i) h)]
      have : h (Pi.single i x) = x * h (Pi.single i 1) := by
        rw [← smul_eq_mul, ← map_smul]; congr 1; ext k; by_cases hk : k = i <;> simp [Pi.single_apply, hk]
      rw [this, ha i]; simp; ring
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)

end LatticeNormIdeal
end AffineCurveCorrespondences
end G
end PadicSections

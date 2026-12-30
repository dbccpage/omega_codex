import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.SplitSequenceTrace

noncomputable section

namespace PadicSections
namespace G
namespace PermutationTraceSumZero

open SplitExactTrace

variable {R : Type} [CommRing R]

theorem trace_perm {ι : Type} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι) :
    LinearMap.trace R (ι → R) (LinearMap.funLeft R R π) =
      (Fintype.card {i // π i = i} : R) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R ι), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    LinearMap.funLeft_apply]
  simp only [Pi.single_apply]
  rw [Finset.sum_boole, Fintype.card_subtype]

def sumZ (ι R : Type) [CommRing R] [Fintype ι] : Submodule R (ι → R) :=
  LinearMap.ker (∑ i : ι, LinearMap.proj i : (ι → R) →ₗ[R] R)

theorem mem_sumZero_iff_sum_eq_zero {ι : Type} [Fintype ι] (v : ι → R) : v ∈ sumZ ι R ↔ ∑ i, v i = 0 := by
  simp [sumZ]

def sumZEquiv {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) :
    sumZ ι R ≃ₗ[R] ({i // i ≠ i0} → R) where
  toFun v j := (v : ι → R) j
  map_add' v w := by ext j; simp
  map_smul' c v := by ext j; simp
  invFun w := ⟨fun i => if h : i = i0 then -∑ j, w j else w ⟨i, h⟩, by
    rw [mem_sumZero_iff_sum_eq_zero, Fintype.sum_eq_add_sum_subtype_ne _ i0, dif_pos rfl]
    have e : ∀ x : {i // i ≠ i0},
        (if h : (x : ι) = i0 then -∑ j, w j else w ⟨x, h⟩) = w x := fun x => by
      rw [dif_neg x.2]
    simp only [e]; ring⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases h : i = i0
    · subst h
      have hv := (mem_sumZero_iff_sum_eq_zero (v : ι → R)).1 v.2
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at hv
      show (if h : i = i then -∑ j : {j // j ≠ i}, (v : ι → R) j else (v : ι → R) i) =
        (v : ι → R) i
      rw [dif_pos rfl]; linear_combination -hv
    · simp [h]
  right_inv w := by
    funext j
    simp [j.2]

theorem sumZero_free_and_finite {ι : Type} [Fintype ι] [Nonempty ι] :
    Module.Free R (sumZ ι R) ∧ Module.Finite R (sumZ ι R) := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
  exact ⟨Module.Free.of_equiv (sumZEquiv i0).symm, Module.Finite.equiv (sumZEquiv i0).symm⟩

theorem funLeft_mem_sumZero {ι : Type} [Fintype ι] (π : Equiv.Perm ι) (v : ι → R)
    (hv : v ∈ sumZ ι R) : LinearMap.funLeft R R π v ∈ sumZ ι R := by
  rw [mem_sumZero_iff_sum_eq_zero] at *
  simp only [LinearMap.funLeft_apply]
  rw [Equiv.sum_comp π v]
  exact hv

def permOnSumZero {ι : Type} [Fintype ι] (π : Equiv.Perm ι) : sumZ ι R →ₗ[R] sumZ ι R :=
  (LinearMap.funLeft R R π).restrict (fun v hv => funLeft_mem_sumZero π v hv)

theorem trace_permOnSumZero [Nontrivial R] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (π : Equiv.Perm ι) :
    have := (sumZero_free_and_finite (R := R) (ι := ι)).1
    have := (sumZero_free_and_finite (R := R) (ι := ι)).2
    LinearMap.trace R (sumZ ι R) (permOnSumZero π) = (Fintype.card {i // π i = i} : R) - 1 := by
  classical
  have := (sumZero_free_and_finite (R := R) (ι := ι)).1
  have := (sumZero_free_and_finite (R := R) (ι := ι)).2
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hsurj : Function.Surjective (∑ i : ι, LinearMap.proj i : (ι → R) →ₗ[R] R) := by
    intro a
    refine ⟨Pi.single i0 a, ?_⟩
    simp [LinearMap.sum_apply, Finset.sum_pi_single']
  have h := (trace_add_of_shortExact (sumZ ι R).subtype (∑ i : ι, LinearMap.proj i : (ι → R) →ₗ[R] R)
    Subtype.val_injective hsurj (fun y => by
      constructor
      · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
      · rintro ⟨x, rfl⟩; exact x.2)
    (permOnSumZero π) (LinearMap.funLeft R R π) LinearMap.id (fun x => rfl) (fun y => by
      simp only [LinearMap.sum_apply, LinearMap.proj_apply, LinearMap.funLeft_apply,
        LinearMap.id_apply]
      exact Equiv.sum_comp π y)).2.2
  rw [trace_perm, LinearMap.trace_id, Module.finrank_self] at h
  rw [h]; push_cast; ring

end PermutationTraceSumZero
end G
end PadicSections

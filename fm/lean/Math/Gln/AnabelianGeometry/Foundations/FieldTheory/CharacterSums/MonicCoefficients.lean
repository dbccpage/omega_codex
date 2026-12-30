import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace QuadraticPolyCharacterCoeff

variable {F : Type} [Field F]

def phi (n : ℕ) (c : Fin n → F) : F[X] := X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

lemma phi_monic (n : ℕ) (c : Fin n → F) : (phi n c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt c)

lemma phi_natDegree (n : ℕ) (c : Fin n → F) : (phi n c).natDegree = n := by
  unfold phi
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using degree_sum_fin_lt c), natDegree_X_pow]

lemma phi_coeff (n : ℕ) (c : Fin n → F) (k : Fin n) : (phi n c).coeff k = c k := by
  unfold phi
  rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma phi_inj (n : ℕ) : Function.Injective (phi (F := F) n) := by
  intro c d h
  funext k
  rw [← phi_coeff n c k, ← phi_coeff n d k, h]

lemma phi_range (n : ℕ) : {f : F[X] | f.Monic ∧ f.natDegree = n} = Set.range (phi n) := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨hf, hn⟩
    refine ⟨fun i => f.coeff i, ?_⟩
    conv_rhs => rw [hf.as_sum, hn]
    unfold phi
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i) n)
  · rintro ⟨c, rfl⟩
    exact ⟨phi_monic n c, phi_natDegree n c⟩

lemma sum_eq {R : Type} [AddCommMonoid R] (g : F[X] → R) [Fintype F] (n : ℕ) :
    ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree = n}, g f = ∑ c : Fin n → F, g (phi n c) := by
  classical
  rw [phi_range, finsum_mem_range (phi_inj n), finsum_eq_sum_of_fintype]

lemma lam_phi (ψ χ : F → AlgebraicClosure ℚ) (t₀ : F) (n : ℕ) (hn : 2 ≤ n) (c : Fin n → F) :
    QuadraticPolyCharacter ψ χ t₀ (phi n c) =
      ψ (c ⟨n - 1, by omega⟩ ^ 2 - 2 * c ⟨n - 2, by omega⟩ - t₀ * c ⟨n - 1, by omega⟩) *
        χ ((-1) ^ n * c ⟨0, by omega⟩) := by
  unfold QuadraticPolyCharacter
  dsimp only
  rw [phi_natDegree, if_pos (by omega), if_pos hn]
  have e1 := phi_coeff n c ⟨n - 1, by omega⟩
  have e2 := phi_coeff n c ⟨n - 2, by omega⟩
  have e0 := phi_coeff n c ⟨0, by omega⟩
  simp only at e1 e2 e0
  rw [e1, e2, e0]

lemma quadraticPolyCharacter_phi_one (ψ χ : F → AlgebraicClosure ℚ) (t₀ : F) (c : Fin 1 → F) :
    QuadraticPolyCharacter ψ χ t₀ (phi 1 c) = ψ (c 0 ^ 2 - t₀ * c 0) * χ (-(c 0)) := by
  unfold QuadraticPolyCharacter
  dsimp only
  rw [phi_natDegree, if_pos le_rfl, if_neg (by omega)]
  have e0 := phi_coeff 1 c 0
  simp only [Fin.val_zero] at e0
  rw [e0]
  congr 2 <;> ring

end QuadraticPolyCharacterCoeff
end G
end PadicSections

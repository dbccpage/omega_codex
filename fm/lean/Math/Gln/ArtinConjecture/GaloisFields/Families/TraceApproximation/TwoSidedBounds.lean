import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.BoundedPowerSums
set_option autoImplicit false
open Finset Filter
noncomputable section
namespace ArtinGaloisProofs.NewtonPowerSumBound
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {K : Type} [NormedField K] [CharZero K]

def PermutedMonomial {N : ℕ} (α : Fin N → K) (σ : Equiv.Perm (Fin N)) (m : Fin N → ℤ) : K := ∏ j, α (σ j) ^ m j

def mr {N : ℕ} (m : Fin N → ℤ) : Fin N → ℤ := fun k => -m (Fin.rev k)

lemma strictAnti_mr {N : ℕ} {m : Fin N → ℤ} (hm : StrictAnti m) : StrictAnti (mr m) := by
  intro a b hab
  have : m (Fin.rev a) < m (Fin.rev b) := hm (Fin.rev_lt_rev.2 hab)
  show -m (Fin.rev b) < -m (Fin.rev a)
  linarith

lemma Pm_mul_Pm_mr_eq_one_or_exists_eq_zero {N : ℕ} (α : Fin N → K) (m : Fin N → ℤ) :
    PermutedMonomial α 1 m * PermutedMonomial α Fin.revPerm (mr m) = 1 ∧ PermutedMonomial α 1 m ≠ 0 ∨ ∃ j, α j = 0 := by
  by_cases h0 : ∃ j, α j = 0
  · exact Or.inr h0
  push Not at h0
  left
  have e : PermutedMonomial α Fin.revPerm (mr m) = ∏ j, (α j ^ m j)⁻¹ := by
    unfold PermutedMonomial mr
    rw [← Equiv.prod_comp Fin.revPerm (fun j => (α j ^ m j)⁻¹)]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [zpow_neg]
  have hne : PermutedMonomial α 1 m ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (h0 _)
  refine ⟨?_, hne⟩
  rw [e, Finset.prod_inv_distrib]
  unfold PermutedMonomial
  simp only [Equiv.Perm.coe_one, id_eq]
  exact mul_inv_cancel₀ (by simpa [PermutedMonomial] using hne)

lemma permutedMonomial_add_single {N : ℕ} (α : Fin N → K) (h0 : ∀ j, α j ≠ 0) (m : Fin N → ℤ) (i : Fin N) :
    PermutedMonomial α 1 (m + Pi.single i 1) = PermutedMonomial α 1 m * α i := by
  unfold PermutedMonomial
  simp only [Equiv.Perm.coe_one, id_eq, Pi.add_apply]
  have : ∀ j, α j ^ (m j + (Pi.single i (1 : ℤ) : Fin N → ℤ) j) = α j ^ m j * α j ^ ((Pi.single i (1 : ℤ) : Fin N → ℤ) j) :=
    fun j => zpow_add₀ (h0 j) _ _
  simp_rw [this, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
  simp

def m0 (N : ℕ) : Fin N → ℤ := fun j => -2 * (j : ℤ)

lemma m0_anti (N : ℕ) : StrictAnti (m0 N) := by
  intro a b hab
  have : (a : ℕ) < b := hab
  show -2 * ((b : ℕ) : ℤ) < -2 * ((a : ℕ) : ℤ)
  omega

lemma m0_single_anti (N : ℕ) (i : Fin N) : StrictAnti (m0 N + Pi.single i 1) := by
  intro a b hab
  have : (a : ℕ) < b := hab
  show -2 * ((b : ℕ) : ℤ) + (Pi.single i (1 : ℤ) : Fin N → ℤ) b < -2 * ((a : ℕ) : ℤ) + (Pi.single i (1 : ℤ) : Fin N → ℤ) a
  have h1 : ∀ j, (Pi.single i (1 : ℤ) : Fin N → ℤ) j = 0 ∨ (Pi.single i (1 : ℤ) : Fin N → ℤ) j = 1 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rcases h1 a with h | h <;> rcases h1 b with h' | h' <;> rw [h, h'] <;> omega

theorem two_sided {N : ℕ} (l : Filter ℕ) (α : ℕ → Fin N → K) (h0 : ∀ n j, α n j ≠ 0)
    (hP : ∀ σ : Equiv.Perm (Fin N), ∀ m : Fin N → ℤ, StrictAnti m → IsEventuallyNormBounded l (fun n => PermutedMonomial (α n) σ m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, ∀ j, C⁻¹ ≤ ‖α n j‖ ∧ ‖α n j‖ ≤ C := by
  have hinv : ∀ n m, PermutedMonomial (α n) 1 m * PermutedMonomial (α n) Fin.revPerm (mr m) = 1 ∧ PermutedMonomial (α n) 1 m ≠ 0 := by
    intro n m
    rcases Pm_mul_Pm_mr_eq_one_or_exists_eq_zero (α n) m with h | ⟨j, hj⟩
    · exact h
    · exact absurd hj (h0 n j)
  have up : ∀ i, IsEventuallyNormBounded l (fun n => α n i) := by
    intro i
    refine ((hP 1 _ (m0_single_anti N i)).mul (hP Fin.revPerm _ (strictAnti_mr (m0_anti N)))).congr fun n => ?_
    rw [permutedMonomial_add_single (α n) (h0 n) (m0 N) i]
    have := (hinv n (m0 N)).1
    calc PermutedMonomial (α n) 1 (m0 N) * α n i * PermutedMonomial (α n) Fin.revPerm (mr (m0 N))
        = α n i * (PermutedMonomial (α n) 1 (m0 N) * PermutedMonomial (α n) Fin.revPerm (mr (m0 N))) := by ring
      _ = α n i := by rw [this, mul_one]
  have dn : ∀ i, IsEventuallyNormBounded l (fun n => (α n i)⁻¹) := by
    intro i
    refine ((hP 1 _ (m0_anti N)).mul (hP Fin.revPerm _ (strictAnti_mr (m0_single_anti N i)))).congr fun n => ?_
    have h1 := hinv n (m0 N + Pi.single i 1)
    rw [permutedMonomial_add_single (α n) (h0 n) (m0 N) i] at h1
    have h2 := (hinv n (m0 N)).2
    have h3 := h0 n i
    field_simp
    linear_combination h1.1
  unfold IsEventuallyNormBounded at up dn
  choose A hA using up
  choose B hB using dn
  refine ⟨1 + ∑ i, (|A i| + |B i|), by positivity, ?_⟩
  have hs : ∀ i, |A i| + |B i| ≤ ∑ i, (|A i| + |B i|) :=
    fun i => single_le_sum (f := fun i => |A i| + |B i|) (fun k _ => by positivity) (mem_univ i)
  filter_upwards [eventually_all.2 hA, eventually_all.2 hB] with n hn hn'
  intro j
  have ha := hn j
  have hb := hn' j
  have hj := hs j
  have habs1 := le_abs_self (A j)
  have habs2 := le_abs_self (B j)
  have hpos : 0 < ‖α n j‖ := norm_pos_iff.2 (h0 n j)
  refine ⟨?_, by linarith [abs_nonneg (B j)]⟩
  rw [norm_inv] at hb
  exact inv_le_of_inv_le₀ hpos (by linarith [abs_nonneg (A j)])

end ArtinGaloisProofs.NewtonPowerSumBound

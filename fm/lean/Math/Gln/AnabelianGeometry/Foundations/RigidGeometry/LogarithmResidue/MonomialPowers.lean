import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmResidue.Coefficient
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section LtL_R1_Dsec
variable {r : ℕ} {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr r S K)

theorem laurentCoeff_single_neg_one (j : Fin (r + 1)) (z : S) :
    L.co (L.of (Pi.single j (Pi.single (-1 : ℤ) z))) = Pi.single j (Pi.single (-1 : ℤ) z) := by
  have hex : ∃ x, L.co x = Pi.single j (Pi.single (-1 : ℤ) z) := by
    refine (L.rg _).2 ⟨⟨‖z‖, fun j' i => ?_⟩, fun j' => ?_⟩
    · by_cases h : j' = j
      · subst h
        by_cases hi : i = -1
        · subst hi; simp
        · simp [hi]
      · simp [h]
    · apply tendsto_const_nhds.congr'
      rw [EventuallyEq, eventually_atBot]
      refine ⟨-2, fun i hi => ?_⟩
      have hne : i ≠ -1 := by omega
      by_cases h : j' = j
      · subst h; simp [hne]
      · simp [h]
  exact epsilon_spec hex

theorem laurentCoeff_single_neg_one_apply (j : Fin (r + 1)) (z : S) (j' : Fin (r + 1)) (n : ℤ) :
    L.co (L.of (Pi.single j (Pi.single (-1 : ℤ) z))) j' n = if j' = j ∧ n = -1 then z else 0 := by
  rw [laurentCoeff_single_neg_one]
  by_cases h : j' = j
  · subst h
    by_cases h2 : n = -1
    · subst h2; simp
    · simp [h2]
  · simp [h]

theorem laurentCoeff_single_neg_one_pow (j : Fin (r + 1)) (z : S) (m : ℕ) (j' : Fin (r + 1)) (n : ℤ) :
    L.co (L.of (Pi.single j (Pi.single (-1 : ℤ) z)) ^ (m + 1)) j' n = if j' = j ∧ n = -((m : ℤ) + 1) then z ^ (m + 1) else 0 := by
  set w := L.of (Pi.single j (Pi.single (-1 : ℤ) z)) with hw
  have hw1 : ∀ j' n, L.co w j' n = if j' = j ∧ n = -1 then z else 0 := fun j' n => laurentCoeff_single_neg_one_apply L j z j' n
  induction m generalizing n with
  | zero => rw [zero_add, pow_one, hw1]; simp
  | succ m ih =>
    have h := L.mu (w ^ (m + 1)) w j' n
    rw [← pow_succ] at h
    have h2 : HasSum (fun i => L.co (w ^ (m + 1)) j' i * L.co w j' (n - i)) (L.co (w ^ (m + 1)) j' (n + 1) * L.co w j' (-1)) := by
      have h3 := hasSum_single (f := fun i => L.co (w ^ (m + 1)) j' i * L.co w j' (n - i)) (n + 1)
        (fun i hi => by
          rw [hw1]
          have hne : n - i ≠ -1 := by omega
          simp [hne])
      simpa using h3
    rw [h.unique h2, ih, hw1]
    by_cases h4 : j' = j
    · by_cases h5 : n = -(((m + 1 : ℕ) : ℤ) + 1)
      · have h6 : n + 1 = -((m : ℤ) + 1) := by push_cast at h5; omega
        rw [if_pos ⟨h4, h6⟩, if_pos ⟨h4, rfl⟩, if_pos ⟨h4, h5⟩, ← pow_succ]
      · have h6 : ¬ (n + 1 = -((m : ℤ) + 1)) := by push_cast at h5; omega
        rw [if_neg (fun h7 => h6 h7.2), zero_mul, if_neg (fun h7 => h5 h7.2)]
    · rw [if_neg (fun h7 => h4 h7.1), zero_mul, if_neg (fun h7 => h4 h7.1)]
end LtL_R1_Dsec
end PadicSections.G.LocalCurveModels

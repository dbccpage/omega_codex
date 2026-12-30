import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.Statement

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r m : ℕ}

theorem con_sub_le {M : Type} [SeminormedAddCommGroup M] [IsUltrametricDist M] (a b : M) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; simpa using IsUltrametricDist.norm_add_le_max a (-b)

theorem con_tri {M : Type} [SeminormedAddCommGroup M] [IsUltrametricDist M] (a b c : M) (η : ℝ)
    (h1 : ‖a - b‖ ≤ η) (h2 : ‖b - c‖ ≤ η) : ‖a - c‖ ≤ η := by
  have : a - c = (a - b) + (b - c) := by abel
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

def con_z0 (n' : ℕ) : Ix m := ⟨n', ⊤, fun _ => Or.inl rfl⟩

theorem con_z0_a (n' : ℕ) : (con_z0 n' : Ix m).a = ⊤ := rfl

def con_top (z : Ix m) (i : Fin m) : Ix m :=
  ⟨z.n, Function.update z.a i ⊤, fun j => by
    by_cases h : j = i
    · subst h; left; simp
    · rw [Function.update_of_ne h]; exact z.ok j⟩

theorem con_top_adj (z : Ix m) (i : Fin m) : Adj i z (con_top z i) :=
  ⟨rfl, fun j hj => Function.update_of_ne hj _ _, by simp [con_top]⟩

theorem con_top_a (z : Ix m) (i : Fin m) : (con_top z i).a i = ⊤ := by simp [con_top]

theorem levelMultiIndex_ext {z z' : Ix m} (hn : z.n = z'.n) (ha : z.a = z'.a) : z = z' := by
  cases z; cases z'; cases hn; cases ha; rfl

theorem con_ind (Q : Ix m → Prop) (h0 : ∀ z : Ix m, z.a = ⊤ → Q z)
    (h1 : ∀ (z : Ix m) (i : Fin m), z.a i ≠ ⊤ → Q (con_top z i) → Q z) : ∀ z, Q z := by
  suffices H : ∀ (k : ℕ) (z : Ix m), (Finset.univ.filter (fun i => z.a i ≠ ⊤)).card = k → Q z from
    fun z => H _ z rfl
  intro k
  induction k with
  | zero =>
    intro z hz
    apply h0
    funext i
    by_contra h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
    exact hz (Finset.mem_univ i) h
  | succ k ih =>
    intro z hz
    obtain ⟨i, hi⟩ : ∃ i, z.a i ≠ ⊤ := by
      by_contra h
      simp only [not_exists, not_not] at h
      simp [h] at hz
    apply h1 z i hi
    apply ih
    have e1 : Finset.univ.filter (fun j => (con_top z i).a j ≠ ⊤) =
        (Finset.univ.filter (fun j => z.a j ≠ ⊤)).erase i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j = i
      · subst hj; simp [con_top]
      · simp [con_top, Function.update_of_ne hj, hj]
    rw [e1, Finset.card_erase_of_mem (by simpa using hi), hz]; simp

theorem con_walk (z' : Ix m) (Q : Ix m → Prop)
    (hs : ∀ (z z1 : Ix m) (i : Fin m), Adj i z z1 → z.a i ≠ ⊤ → z.a i < z1.a i → z1.a i = z'.a i →
      Q z → Q z1) :
    ∀ z : Ix m, z.n = z'.n → (∀ i, z.a i ≤ z'.a i) → Q z → Q z' := by
  suffices H : ∀ (k : ℕ) (z : Ix m), (Finset.univ.filter (fun i => z.a i ≠ z'.a i)).card = k →
      z.n = z'.n → (∀ i, z.a i ≤ z'.a i) → Q z → Q z' from fun z => H _ z rfl
  intro k
  induction k with
  | zero =>
    intro z hz hn _ hQ
    have ha : z.a = z'.a := by
      funext i; by_contra h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
      exact hz (Finset.mem_univ i) h
    rwa [← levelMultiIndex_ext hn ha]
  | succ k ih =>
    intro z hz hn hle hQ
    obtain ⟨i, hi⟩ : ∃ i, z.a i ≠ z'.a i := by
      by_contra h; simp only [not_exists, not_not] at h; simp [h] at hz
    have hlt : z.a i < z'.a i := lt_of_le_of_ne (hle i) hi
    have hfin : z.a i ≠ ⊤ := ne_top_of_lt hlt
    let z1 : Ix m := ⟨z.n, Function.update z.a i (z'.a i), fun j => by
      by_cases h : j = i
      · subst h; rw [Function.update_self, hn]; exact z'.ok j
      · rw [Function.update_of_ne h]; exact z.ok j⟩
    have hadj : Adj i z z1 := ⟨rfl, fun j hj => Function.update_of_ne hj _ _, by simp [z1, hle i]⟩
    apply ih z1 _ hn _ (hs z z1 i hadj hfin (by simpa [z1] using hlt) (by simp [z1]) hQ)
    · have e1 : Finset.univ.filter (fun j => z1.a j ≠ z'.a j) =
          (Finset.univ.filter (fun j => z.a j ≠ z'.a j)).erase i := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [z1]
        · simp [z1, Function.update_of_ne hj, hj]
      rw [e1, Finset.card_erase_of_mem (by simpa using hi), hz]; simp
    · intro j
      by_cases hj : j = i
      · subst hj; simp [z1]
      · simp [z1, Function.update_of_ne hj, hle j]

end
end AbsoluteGrothendieck.DifferentialModuleFamily

import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T

section
variable {n : ℕ}

private theorem adjacentSwap_val₂ (i : Fin n) (x : Fin (n + 1)) :
    (x.1 = i.1 ∧ (adjacentSwap₃ i x).1 = i.1 + 1) ∨ (x.1 = i.1 + 1 ∧ (adjacentSwap₃ i x).1 = i.1) ∨
      (x.1 ≠ i.1 ∧ x.1 ≠ i.1 + 1 ∧ (adjacentSwap₃ i x).1 = x.1) := by
  simp only [adjacentSwap₃, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp [*]

private def IsIntervalCycle (k d : ℕ) (c : PermutationsOfStrands n) : Prop := ∀ x : Fin (n + 1),
  ((x.1 < k ∨ k + d < x.1) ∧ (c x).1 = x.1) ∨ (k ≤ x.1 ∧ x.1 < k + d ∧ (c x).1 = x.1 + 1) ∨
    (x.1 = k + d ∧ (c x).1 = k)

private def IsIntervalCycleInv (k d : ℕ) (c : PermutationsOfStrands n) : Prop := ∀ x : Fin (n + 1),
  ((x.1 < k ∨ k + d < x.1) ∧ (c x).1 = x.1) ∨ (k < x.1 ∧ x.1 ≤ k + d ∧ (c x).1 + 1 = x.1) ∨
    (x.1 = k ∧ (c x).1 = k + d)

private def IsIntervalReversal (k d : ℕ) (c : PermutationsOfStrands n) : Prop := ∀ x : Fin (n + 1),
  ((x.1 < k ∨ k + d < x.1) ∧ (c x).1 = x.1) ∨
    (k ≤ x.1 ∧ x.1 ≤ k + d ∧ (c x).1 + x.1 = 2 * k + d)

private theorem ci_of {k d : ℕ} {c : PermutationsOfStrands n} (h : IsIntervalCycle k d c) : IsIntervalCycleInv k d c⁻¹ := fun x => by
  have := h (c⁻¹ x)
  have e : c (c⁻¹ x) = x := by simp
  rw [e] at this
  omega

private theorem pos_one {q : PermutationsOfStrands n → Br n} (hq : IsPos q) : q 1 = 1 := by
  have := hq.2 1 1 fun _ _ _ h => h
  rwa [mul_one, left_eq_mul] at this

private theorem exists_isIntervalCycle_eq_up_dn {q : PermutationsOfStrands n → Br n} (hq : IsPos q) (k d : ℕ) (h : k + d ≤ n) :
    ∃ c : PermutationsOfStrands n, IsIntervalCycle k d c ∧ q c = up n k d ∧ q c⁻¹ = dn n k d := by
  induction d with
  | zero =>
    refine ⟨1, fun x => ?_, pos_one hq, ?_⟩
    · rw [Equiv.Perm.one_apply]; omega
    · rw [inv_one]; exact pos_one hq
  | succ d ih =>
    obtain ⟨c, hc, h1, h2⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i.1 = k + d := ⟨⟨k + d, by omega⟩, rfl⟩
    have hs : sn n (k + d) = q (adjacentSwap₃ i) := by
      rw [hq.1, ← hi, sn, dif_pos i.2]
    have he := ci_of hc
    refine ⟨c * adjacentSwap₃ i, fun x => ?_, ?_, ?_⟩
    · have := adjacentSwap_val₂ i x
      have := hc (adjacentSwap₃ i x)
      rw [Equiv.Perm.mul_apply]; omega
    · rw [up, hs, ← h1]
      refine hq.2 _ _ fun a b hab h => ?_
      have := adjacentSwap_val₂ i a
      have := adjacentSwap_val₂ i b
      have := hc (adjacentSwap₃ i a)
      have := hc (adjacentSwap₃ i b)
      omega
    · have e : (c * adjacentSwap₃ i)⁻¹ = adjacentSwap₃ i * c⁻¹ := by simp [adjacentSwap₃]
      rw [dn, hs, ← h2, e]
      refine hq.2 _ _ fun a b hab h => ?_
      have := he a
      have := he b
      have := adjacentSwap_val₂ i (c⁻¹ a)
      have := adjacentSwap_val₂ i (c⁻¹ b)
      omega

private theorem mul_self_eq_om_of_isIntervalReversal {q : PermutationsOfStrands n → Br n} (hq : IsPos q) (k d : ℕ) (h : k + d ≤ n) (u : PermutationsOfStrands n)
    (hu : IsIntervalReversal k d u) : q u * q u = om n k d := by
  induction d generalizing u with
  | zero =>
    have : u = 1 := by
      ext x
      have := hu x
      rw [Equiv.Perm.one_apply]; omega
    rw [this, pos_one hq, mul_one, om]
  | succ d ih =>
    obtain ⟨c, hc, h1, h2⟩ := exists_isIntervalCycle_eq_up_dn hq k (d + 1) h
    have he := ci_of hc
    generalize c⁻¹ = e at he h2
    obtain ⟨r, hr⟩ : ∃ r : PermutationsOfStrands n, IsIntervalReversal k d r := ⟨u * c, fun x => by
      have := hc x
      have := hu (c x)
      rw [Equiv.Perm.mul_apply]; omega⟩
    obtain ⟨t, ht⟩ : ∃ t : PermutationsOfStrands n, IsIntervalReversal (k + 1) d t := ⟨c * u, fun x => by
      have := hu x
      have := hc (u x)
      rw [Equiv.Perm.mul_apply]; omega⟩
    have e1 : q u = q e * q t := by
      rw [← hq.2 e t fun a b hab h => by
        have := ht a
        have := ht b
        have := he (t a)
        have := he (t b)
        omega]
      congr 1
      ext x
      have := hu x
      have := ht x
      have := he (t x)
      rw [Equiv.Perm.mul_apply]; omega
    have e2 : q u = q t * q c := by
      rw [← hq.2 t c fun a b hab h => by
        have := hc a
        have := hc b
        have := ht (c a)
        have := ht (c b)
        omega]
      congr 1
      ext x
      have := hu x
      have := hc x
      have := ht (c x)
      rw [Equiv.Perm.mul_apply]; omega
    have e3 : q u = q c * q r := by
      rw [← hq.2 c r fun a b hab h => by
        have := hr a
        have := hr b
        have := hc (r a)
        have := hc (r b)
        omega]
      congr 1
      ext x
      have := hu x
      have := hr x
      have := hc (r x)
      rw [Equiv.Perm.mul_apply]; omega
    rw [om, ← h1, ← h2, ← ih (by omega) r hr]
    calc q u * q u = q e * q t * (q c * q r) := by rw [← e1, ← e3]
      _ = q e * (q t * q c) * q r := by simp only [mul_assoc]
      _ = _ := by rw [← e2, e3]; simp only [mul_assoc]

end

theorem positivity_of_permutation (hPos : Pos) (braidPermutation₂ : BraidPermutationStatement) :
    PosV := by
  intro n k d u h ho
  refine ⟨fun hu => mul_self_eq_om_of_isIntervalReversal (hPos n).1 k d h u fun x => ?_, fun hu => ?_⟩
  · by_cases hx : x.1 < k ∨ k + d < x.1
    · exact Or.inl ⟨hx, congrArg Fin.val (ho x hx)⟩
    · exact Or.inr ⟨by omega, by omega, hu x (by omega) (by omega)⟩
  · obtain ⟨c, hc, h1⟩ := exists_isIntervalCycle_eq_up_dn (hPos n).1 k d h
    have a : ∀ x : Fin (n + 1), x.1 ≠ k + d → u x = c x := fun x hx => by
      apply Fin.ext
      rcases hc x with ⟨p, e⟩ | ⟨p, p', e⟩ | ⟨p, -⟩
      · rw [e, ho x p]
      · rw [e, hu x p p']
      · exact (hx p).elim
    have : u = c := by
      refine Equiv.ext fun x => ?_
      by_cases hx : x.1 = k + d
      · obtain ⟨y, hy⟩ := c.surjective (u x)
        by_cases hy' : y.1 = k + d
        · rw [← hy, Fin.ext (hx.trans hy'.symm)]
        · have := u.injective ((a y hy').trans hy)
          exact (hy' (this ▸ hx)).elim
      · exact a x hx
    rwa [this]

end PadicSections.GrothendieckTeichmullerTheory.T

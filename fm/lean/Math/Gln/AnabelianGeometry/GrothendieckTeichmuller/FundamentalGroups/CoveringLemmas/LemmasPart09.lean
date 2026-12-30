import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem commute_up_dn_om {n k : ℕ} {g : Br n} : ∀ d, (∀ i, k ≤ i → i < k + d → Commute g (sn n i)) →
    Commute g (up n k d) ∧ Commute g (dn n k d) ∧ Commute g (om n k d)
  | 0, _ => ⟨Commute.one_right _, Commute.one_right _, Commute.one_right _⟩
  | d + 1, h => by
    obtain ⟨h1, h2, h3⟩ := commute_up_dn_om d fun i a b => h i a (by omega)
    have h4 := h (k + d) (by omega) (by omega)
    have a1 : Commute g (up n k (d + 1)) := h1.mul_right h4
    have a2 : Commute g (dn n k (d + 1)) := h4.mul_right h2
    exact ⟨a1, a2, (a2.mul_right a1).mul_right h3⟩

theorem up_add_eq_mul (n k d : ℕ) : ∀ f, up n k (d + f) = up n k d * up n (k + d) f
  | 0 => by simp [up]
  | f + 1 => by
    rw [← add_assoc, up, up, up_add_eq_mul n k d f, mul_assoc, add_assoc]

theorem dn_add_eq_mul (n k d : ℕ) : ∀ f, dn n k (d + f) = dn n (k + d) f * dn n k d
  | 0 => by simp [dn]
  | f + 1 => by
    rw [← add_assoc, dn, dn, dn_add_eq_mul n k d f, mul_assoc, add_assoc]

def IntervalTwist (n b c : ℕ) : Br n := om n b (c - b - 1)
def InitialLoopBraid (n i : ℕ) : Br n := IntervalTwist n i (n + 1) * (IntervalTwist n i n)⁻¹

theorem initialLoopBraid_eq (n i : ℕ) : InitialLoopBraid n i = dn n i (n - i) * up n i (n - i) := by
  have : n + 1 - i - 1 = n - i := by omega
  rw [InitialLoopBraid, IntervalTwist, IntervalTwist, this]
  rcases h : n - i with _ | d
  · simp [om, dn, up]
  · simp [om]

theorem initialLoopBraid_mul_inv_eq_conj {n b c : ℕ} (h : b ≤ c) (hc : c ≤ n) : InitialLoopBraid n b * (InitialLoopBraid n c)⁻¹ =
    dn n c (n - c) * (dn n b (c - b) * up n b (c - b)) * (dn n c (n - c))⁻¹ := by
  have h1 : n - b = (c - b) + (n - c) := by omega
  have h2 : b + (c - b) = c := by omega
  rw [initialLoopBraid_eq, initialLoopBraid_eq, h1, up_add_eq_mul, dn_add_eq_mul, h2]; group

theorem initialLoopBraid_mul_inv_eq_conj_intervalTwist {n i : ℕ} (h : i < n) : InitialLoopBraid n i * (InitialLoopBraid n (i + 1))⁻¹ =
    dn n (i + 1) (n - (i + 1)) * IntervalTwist n i (i + 2) * (dn n (i + 1) (n - (i + 1)))⁻¹ := by
  rw [initialLoopBraid_mul_inv_eq_conj (by omega) h]
  simp [IntervalTwist, om]

theorem initialLoopBraid_mul_inv_eq_xl {n i : ℕ} (h : i < n) : InitialLoopBraid n i * (InitialLoopBraid n (i + 1))⁻¹ = xl n i := by
  have h1 : n - i = 1 + (n - (i + 1)) := by omega
  rw [initialLoopBraid_mul_inv_eq_conj_intervalTwist h, xl, h1, dn_add_eq_mul]
  simp [IntervalTwist, om, dn, up, mul_assoc]

theorem commute_intervalTwist_mul_loop (hO : OmC) {n b c i : ℕ} (h1 : b ≤ i) (h2 : i < c) (h3 : c ≤ n) :
    Commute (IntervalTwist n b c * (InitialLoopBraid n b * (InitialLoopBraid n c)⁻¹)) (InitialLoopBraid n i * (InitialLoopBraid n (i + 1))⁻¹) := by
  have e1 : InitialLoopBraid n i * (InitialLoopBraid n (i + 1))⁻¹ =
      (InitialLoopBraid n i * (InitialLoopBraid n c)⁻¹) * (InitialLoopBraid n (i + 1) * (InitialLoopBraid n c)⁻¹)⁻¹ := by group
  obtain ⟨d, rfl⟩ : ∃ d, c = b + (d + 1) := ⟨c - b - 1, by omega⟩
  have key : ∀ k f, b ≤ k → k + f ≤ b + (d + 1) → _ := fun k f hk hf =>
    commute_up_dn_om (g := om n b (d + 1)) (k := k) f fun j _ _ => hO n b (d + 1) j h3 (by omega) (by omega)
  have c1 : Commute (om n b d) (dn n (b + (d + 1)) (n - (b + (d + 1)))) :=
    (commute_up_dn_om _ fun j _ _ => hO n b d j (by omega) (by omega) (by omega)).2.1
  have c2 : om n b d * (dn n b (d + 1) * up n b (d + 1)) = om n b (d + 1) := by
    have := (key b d le_rfl (by omega)).2.2.eq
    apply mul_right_cancel (b := om n b d)
    rw [this, mul_assoc]; rfl
  have e2 : IntervalTwist n b (b + (d + 1)) * (InitialLoopBraid n b * (InitialLoopBraid n (b + (d + 1)))⁻¹) =
      MulAut.conj (dn n (b + (d + 1)) (n - (b + (d + 1)))) (om n b (d + 1)) := by
    rw [initialLoopBraid_mul_inv_eq_conj (by omega) h3, IntervalTwist, Nat.add_sub_cancel_left, Nat.add_sub_cancel, ← c2,
      MulAut.conj_apply, ← mul_assoc, ← mul_assoc, c1.eq]
    group
  have e3 : ∀ k, b ≤ k → k ≤ b + (d + 1) → Commute
      (MulAut.conj (dn n (b + (d + 1)) (n - (b + (d + 1)))) (om n b (d + 1)))
      (InitialLoopBraid n k * (InitialLoopBraid n (b + (d + 1)))⁻¹) := fun k hk hk' => by
    rw [initialLoopBraid_mul_inv_eq_conj hk' h3, ← MulAut.conj_apply]
    have := key k (b + (d + 1) - k) hk (by omega)
    exact (this.2.1.mul_right this.1).map _
  rw [e1, e2]
  exact (e3 i h1 h2.le).mul_right (e3 (i + 1) (by omega) h2).inv_right

theorem commute_intervalTwist_of_nested_or_disjoint (hO : OmC) {n b c b' c' : ℕ} (hb : b < c) (hc : c ≤ n + 1)
    (h : (b ≤ b' ∧ c' ≤ c) ∨ c ≤ b' ∨ c' ≤ b) : Commute (IntervalTwist n b c) (IntervalTwist n b' c') :=
  (commute_up_dn_om _ fun j _ _ => hO n b _ j (by omega) (by omega) (by omega)).2.2

theorem seg_mul_inv_telescope {H : Type} [Group H] (y : ℕ → H) (b c : ℕ) (h : b ≤ c) :
    seg (fun i => y i * (y (i + 1))⁻¹) b c = y b * (y c)⁻¹ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [seg, Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range'_concat, List.map_append, List.prod_append, ih (by omega)]
    simp [add_assoc]

theorem prm_dn_apply (hP : BraidPermutationStatement) {n k : ℕ} : ∀ d, k + d ≤ n → ∀ j : Fin (n + 1),
    (j.1 < k → braidPermutation n (dn n k d) j = j) ∧ (j.1 = k → (braidPermutation n (dn n k d) j).1 = k + d)
  | 0, _, j => by simp [dn]
  | d + 1, h, j => by
    obtain ⟨h1, h2⟩ := prm_dn_apply (k := k) hP d (by omega) j
    have hh : k + d < n := by omega
    rw [dn, map_mul, sn, dif_pos hh, hP, Equiv.Perm.mul_apply, adjacentSwap₃]
    constructor
    · intro a
      rw [h1 a]
      apply Equiv.swap_apply_of_ne_of_ne <;> intro b <;> have := congrArg Fin.val b <;>
        simp at this <;> omega
    · intro a
      have : braidPermutation n (dn n k d) j = (⟨k + d, hh⟩ : Fin n).castSucc := Fin.ext (h2 a)
      rw [this, Equiv.swap_apply_left]; rfl

end PadicSections.GrothendieckTeichmullerTheory.T

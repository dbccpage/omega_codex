import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T

private theorem adjacentSwap_val₂ {n : ℕ} (i : Fin n) (k : Fin (n + 1)) :
    (adjacentSwap₃ i k).1 = if k.1 = i.1 then i.1 + 1 else if k.1 = i.1 + 1 then i.1 else k.1 := by
  simp only [adjacentSwap₃, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp

private theorem succAbove_val_eq_ite {n : ℕ} (k : Fin (n + 1)) (i : Fin n) :
    (k.succAbove i).1 = if i.1 < k.1 then i.1 else i.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

private theorem braid_group_induction {n : ℕ} (P : Br n → Prop) (h0 : ∀ i, P (PresentedGroup.of i)) (h1 : P 1)
    (hm : ∀ g h, P g → P h → P (g * h)) (hi : ∀ g, P g → P g⁻¹) (g : Br n) : P g := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin n → Br n)) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h0 i
  | one => exact h1
  | mul x y _ _ a b => exact hm x y a b
  | inv x _ a => exact hi x a

private theorem strandErasure_one {n : ℕ} {e : Br (n + 1) → Fin (n + 2) → Br n} (h : IsStrandErasure e) (k) :
    e 1 k = 1 := by
  have := h.1 1 1 k
  simpa using this

private theorem strandErasure_unique {n : ℕ} {e e' : Br (n + 1) → Fin (n + 2) → Br n} (h : IsStrandErasure e)
    (h' : IsStrandErasure e') (g : Br (n + 1)) : ∀ k, e g k = e' g k := by
  induction g using braid_group_induction with
  | h0 i => intro k; rw [h.2, h'.2]
  | h1 => intro k; rw [strandErasure_one h, strandErasure_one h']
  | hm a b ha hb => intro k; rw [h.1, h'.1, ha, hb]
  | hi a ha =>
    intro k
    have e1 := h.1 a a⁻¹ k
    have e2 := h'.1 a a⁻¹ k
    rw [mul_inv_cancel, strandErasure_one h, ha] at e1
    rw [mul_inv_cancel, strandErasure_one h'] at e2
    exact mul_left_cancel (e1.symm.trans e2)

private theorem del_ex {n : ℕ} (u : PermutationsOfStrands (n + 1)) (k : Fin (n + 2)) :
    ∃ u' : PermutationsOfStrands n, ∀ i, u (k.succAbove i) = (u k).succAbove (u' i) := by
  have h : ∀ i, ∃ j, (u k).succAbove j = u (k.succAbove i) := fun i =>
    Fin.exists_succAbove_eq fun e => k.succAbove_ne i (u.injective e)
  choose f hf using h
  have hi : Function.Injective f := fun a b e =>
    Fin.succAbove_right_injective (u.injective (by rw [← hf, ← hf, e]))
  exact ⟨Equiv.ofBijective f hi.bijective_of_finite, fun i => (hf i).symm⟩

theorem strand_erasure_of (hPosU : PosU) (hPos : Pos) (braidPermutation₂ : BraidPermutationStatement) :
    ErasingStatement := by
  intro n
  choose d hd using del_ex (n := n)
  have du : ∀ (u : PermutationsOfStrands (n + 1)) (u' : PermutationsOfStrands n) (k : Fin (n + 2)),
      (∀ i, u (k.succAbove i) = (u k).succAbove (u' i)) → d u k = u' := fun u u' k h =>
    Equiv.ext fun i => Fin.succAbove_right_injective ((hd u k i).symm.trans (h i))
  have p1 : pos n 1 = 1 := by
    have := (hPos n).1.2 1 1 fun _ _ _ h => h
    rwa [mul_one, left_eq_mul] at this
  let q : PermutationsOfStrands (n + 1) → Equiv.Perm (Fin (n + 2) × Br n) := fun u =>
    Equiv.prodShear u fun k => Equiv.mulLeft (pos n (d u k))
  have hq : ∀ u k b, q u (k, b) = (u k, pos n (d u k) * b) := fun _ _ _ => rfl
  obtain ⟨ρ, hρ⟩ := hPosU (n + 1) _ q (fun v u hr => by
    refine Equiv.ext fun ⟨k, b⟩ => ?_
    rw [Equiv.Perm.mul_apply, hq, hq, hq, du (v * u) (d v (u k) * d u k) k
      (fun i => by rw [Equiv.Perm.mul_apply, hd u, hd v]; rfl), (hPos n).1.2, mul_assoc]
    · rfl
    · intro i j hij h
      have := hr (k.succAbove i) (k.succAbove j) (Fin.succAbove_lt_succAbove_iff.2 hij)
        (by rw [hd, hd]; exact Fin.succAbove_lt_succAbove_iff.2 h)
      simp only [hd] at this
      exact Fin.succAbove_lt_succAbove_iff.1 this)
  have hf : ∀ g : Br (n + 1), ∃ f : Fin (n + 2) → Br n,
      ∀ k b, ρ g (k, b) = (braidPermutation _ g k, f k * b) := by
    intro g
    induction g using braid_group_induction with
    | h0 i => exact ⟨_, fun k b => by rw [braidPermutation₂, ← (hPos _).1.1, hρ, hq]⟩
    | h1 => exact ⟨1, fun k b => by simp⟩
    | hm a c ha hc =>
      obtain ⟨f, hf⟩ := ha
      obtain ⟨f', hf'⟩ := hc
      exact ⟨fun k => f (braidPermutation _ c k) * f' k, fun k b => by
        simp only [map_mul, Equiv.Perm.mul_apply, hf, hf', mul_assoc]⟩
    | hi a ha =>
      obtain ⟨f, hf⟩ := ha
      refine ⟨fun k => (f (braidPermutation _ a⁻¹ k))⁻¹, fun k b => (ρ a).injective ?_⟩
      rw [hf (braidPermutation _ a⁻¹ k)]
      simp
  choose e he using hf
  have ep : ∀ u k, e (pos _ u) k = pos n (d u k) := fun u k => by
    have := he (pos _ u) k 1
    rw [hρ, hq] at this
    simpa using (congrArg Prod.snd this).symm
  have hE : IsStrandErasure e := by
    refine ⟨fun g h k => ?_, fun i k => ?_⟩
    · have := he (g * h) k 1
      rw [map_mul, Equiv.Perm.mul_apply, he h, he g] at this
      simpa using (congrArg Prod.snd this).symm
    · rw [← (hPos _).1.1, ep]
      have hi := i.2
      have hk := k.2
      split_ifs with h1 h2
      · have l : i.1 - 1 < n := by omega
        rw [sn, dif_pos l, ← (hPos _).1.1, du _ (adjacentSwap₃ ⟨_, l⟩)]
        intro j
        simp only [Fin.ext_iff, adjacentSwap_val₂, succAbove_val_eq_ite]
        split_ifs <;> omega
      · have l : i.1 < n := by omega
        rw [sn, dif_pos l, ← (hPos _).1.1, du _ (adjacentSwap₃ ⟨_, l⟩)]
        intro j
        simp only [Fin.ext_iff, adjacentSwap_val₂, succAbove_val_eq_ite]
        split_ifs <;> omega
      · rw [du _ 1, p1]
        intro j
        simp only [Fin.ext_iff, adjacentSwap_val₂, succAbove_val_eq_ite, Equiv.Perm.one_apply]
        split_ifs <;> omega
  have hE' : IsStrandErasure (er n) := Classical.epsilon_spec ⟨e, hE⟩
  exact ⟨hE', fun u u' k h => by rw [strandErasure_unique hE' hE, ep, du u u' k h]⟩

end PadicSections.GrothendieckTeichmullerTheory.T

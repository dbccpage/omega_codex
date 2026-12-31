import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidRelations.Kernel

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

theorem cos_t {G K : Type} [Group G] [Group K] (n : ℕ) (σ : ℕ → G) (τ : ℕ → K)
    (b : SatisfiesBraidRelations (n + 1) σ) (D : Subgroup (G × K)) (d1 : ∀ i < n, (σ i, τ i) ∈ D)
    (d2 : (σ n ^ 2, (1 : K)) ∈ D) :
    ∃ t : ℕ → G, t (n + 1) = 1 ∧ (∀ k ≤ n, t k = σ k * t (k + 1)) ∧
      (∀ i k, k ≤ n + 1 → i + 1 < k → σ i * t k = t k * σ i) ∧
      (∀ j k, k ≤ j → j < n → σ (j + 1) * t k = t k * σ j) ∧
      ∀ k ≤ n, ((t (k + 1))⁻¹ * σ k ^ 2 * t (k + 1), (1 : K)) ∈ D := by
  obtain ⟨t, t0, t1⟩ : ∃ t : ℕ → G, t (n + 1) = 1 ∧ ∀ k ≤ n, t k = σ k * t (k + 1) := by
    refine ⟨fun k => Nat.rec (motive := fun _ => G) 1 (fun d x => σ (n - d) * x) (n + 1 - k),
      by simp, fun k hk => ?_⟩
    have e1 : n + 1 - k = (n - k) + 1 := by omega
    have e2 : n + 1 - (k + 1) = n - k := by omega
    have e3 : n - (n - k) = k := by omega
    simp only [e1, e2, e3]
  have A : ∀ i k, k ≤ n + 1 → i + 1 < k → Commute (σ i) (t k) := by
    intro i k hk
    induction hk using Nat.decreasingInduction with
    | self => intro _; rw [t0]; exact Commute.one_right _
    | of_succ k hk ih =>
      intro h
      rw [t1 k (by omega)]
      exact (b.2 i k h hk).mul_right (ih (by omega))
  refine ⟨t, t0, t1, A, fun j k hk hj => ?_, fun k hk => ?_⟩
  · induction hk using Nat.decreasingInduction with
    | self =>
      rw [t1 j (by omega), t1 (j + 1) (by omega), ← mul_assoc, ← mul_assoc, ← b.1 j (by omega),
        mul_assoc, (A j (j + 1 + 1) (by omega) (by omega)).eq]
      simp only [mul_assoc]
    | of_succ k hk ih =>
      rw [t1 k (by omega), ← mul_assoc, ← (b.2 k (j + 1) (by omega) (by omega)).eq, mul_assoc, ih,
        mul_assoc]
  · induction hk using Nat.decreasingInduction with
    | self => simpa [t0] using d2
    | of_succ k hk ih =>
      have h := D.mul_mem (D.mul_mem (d1 k hk) ih) (D.inv_mem (d1 k hk))
      have c := A k (k + 1 + 1) (by omega) (by omega)
      have r := b.1 k (by omega)
      rw [t1 (k + 1) (by omega)]
      generalize t (k + 1 + 1) = u at *
      generalize σ (k + 1) = y at *
      generalize σ k = x at *
      have r2 : x ^ 2 * y * x = y * x * y ^ 2 := by
        calc x ^ 2 * y * x = x * (x * y * x) := by simp only [pow_two, mul_assoc]
          _ = (x * y * x) * y := by rw [r, ← mul_assoc, ← mul_assoc, r]
          _ = _ := by rw [r]; simp only [pow_two, mul_assoc]
      have e : (y * u)⁻¹ * x ^ 2 * (y * u) = x * (u⁻¹ * y ^ 2 * u) * x⁻¹ := by
        calc (y * u)⁻¹ * x ^ 2 * (y * u) = u⁻¹ * y⁻¹ * (x ^ 2 * y * x) * (x⁻¹ * u) := by group
          _ = (u⁻¹ * x) * y ^ 2 * (x⁻¹ * u) := by rw [r2]; group
          _ = _ := by rw [← c.inv_right.eq, c.inv_left.eq]; group
      rw [e]
      simpa using h

theorem artinCoxeter_cos : CosOf := by
  intro p e n g hg
  obtain ⟨h1, h2⟩ := (e n).1
  generalize hD : Subgroup.closure
    ({x | ∃ i < n, x = (sd (n + 1) i, sd n i)} ∪ {(sd (n + 1) n ^ 2, 1)}) = D
  have d1 : ∀ i < n, (sd (n + 1) i, sd n i) ∈ D := fun i hi =>
    hD ▸ Subgroup.subset_closure (Or.inl ⟨i, hi, rfl⟩)
  obtain ⟨t, t0, t1, A, B, C⟩ := cos_t n _ _ (BT_sd _) D d1
    (hD ▸ Subgroup.subset_closure (Or.inr rfl))
  have h0 : ∀ k, T.er n 1 k = 1 := fun k => by
    have := h1 1 1 k
    simpa using this
  let S : Subgroup (Br (n + 1)) :=
    { carrier := {g | ∀ k : Fin (n + 2), ((t (T.braidPermutation _ g k).1)⁻¹ * g * t k.1, T.er n g k) ∈ D}
      one_mem' := fun k => by
        rw [h0, map_one, Equiv.Perm.one_apply, mul_one, inv_mul_cancel]; exact D.one_mem
      mul_mem' := fun {a b} ha hb k => by
        have := D.mul_mem (ha (T.braidPermutation _ b k)) (hb k)
        simpa [h1, mul_assoc] using this
      inv_mem' := fun {a} ha k => by
        have := D.inv_mem (ha (T.braidPermutation _ a⁻¹ k))
        have q := h1 a a⁻¹ k
        rw [mul_inv_cancel, h0] at q
        rw [eq_inv_of_mul_eq_one_right q.symm]
        simpa [mul_assoc] using this }
  have hS : g ∈ S := by
    refine PresentedGroup.generated_by _ S (fun i k => ?_) g
    have hs : sd (n + 1) i = PresentedGroup.of i := dif_pos i.2
    have hi := i.2
    have hk := k.2
    rw [p, h2, ← hs, T.adjacentSwap₃]
    split_ifs with c1 c2
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)]
      have := B (i.1 - 1) k.1 (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      rw [mul_assoc, this, inv_mul_cancel_left]
      exact d1 _ (by omega)
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega), mul_assoc, A _ _ (by omega) c2, inv_mul_cancel_left]
      exact d1 _ (by omega)
    · have : k = i.castSucc ∨ k = i.succ := by simp [Fin.ext_iff]; omega
      rcases this with rfl | rfl
      · rw [Equiv.swap_apply_left, Fin.val_succ, Fin.val_castSucc, t1 i.1 (by omega)]
        simpa [pow_two, mul_assoc] using C i.1 (by omega)
      · rw [Equiv.swap_apply_right, Fin.val_succ, Fin.val_castSucc, mul_assoc,
          ← t1 i.1 (by omega), inv_mul_cancel]
        exact D.one_mem
  have := hS (Fin.last _)
  rw [hg, Fin.val_last, t0] at this
  simpa using this

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

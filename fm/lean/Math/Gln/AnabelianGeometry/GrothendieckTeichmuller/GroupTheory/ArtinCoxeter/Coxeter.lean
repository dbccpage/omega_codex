import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

theorem sw_lt_sw_of_lt {n : ℕ} (i : Fin n) (a b : Fin (n + 1)) (h : a < b)
    (h' : ¬(a = i.castSucc ∧ b = i.succ)) : T.adjacentSwap₃ i a < T.adjacentSwap₃ i b := by
  simp only [T.adjacentSwap₃, Equiv.swap_apply_def]
  split_ifs <;>
    simp only [Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at * <;> omega

theorem red_sw_or_red_sw_mul {n : ℕ} (i : Fin n) (u : T.PermutationsOfStrands n) :
    T.Red (T.adjacentSwap₃ i) u ∨ T.Red (T.adjacentSwap₃ i) (T.adjacentSwap₃ i * u) := by
  by_cases h : ∃ a b, a < b ∧ u b = i.castSucc ∧ u a = i.succ
  · obtain ⟨a, b, ab, hb, ha⟩ := h
    refine Or.inr fun c d cd h => sw_lt_sw_of_lt i _ _ h fun ⟨h1, h2⟩ => ?_
    rw [Equiv.Perm.mul_apply, T.adjacentSwap₃, Equiv.swap_apply_eq_iff] at h1 h2
    rw [Equiv.swap_apply_left, ← ha] at h1
    rw [Equiv.swap_apply_right, ← hb] at h2
    rw [u.injective h1, u.injective h2] at cd
    exact lt_asymm ab cd
  · exact Or.inl fun a b ab h' => sw_lt_sw_of_lt i _ _ h' fun h2 => h ⟨a, b, ab, h2⟩

theorem map_eq_one_of_prm_eq_one_of_sq (p : T.BraidPermutationStatement) (q : T.Pos) (n : ℕ) {Q : Type} [Group Q] (φ : Br n →* Q)
    (h : ∀ i, φ (PresentedGroup.of i) ^ 2 = 1) (g : Br n) (hg : T.braidPermutation n g = 1) : φ g = 1 := by
  obtain ⟨q1, q2⟩ := (q n).1
  let S : Subgroup (Br n) :=
    { carrier := {g | ∀ u, φ (T.pos n (T.braidPermutation n g * u)) = φ g * φ (T.pos n u)}
      one_mem' := fun u => by simp
      mul_mem' := fun {a b} ha hb u => by
        rw [map_mul, mul_assoc, ha, hb, map_mul, mul_assoc]
      inv_mem' := fun {a} ha u => by
        have := ha ((T.braidPermutation n a)⁻¹ * u)
        rw [mul_inv_cancel_left] at this
        rw [map_inv, map_inv, this, inv_mul_cancel_left] }
  have hS : g ∈ S := by
    refine PresentedGroup.generated_by _ S (fun i u => ?_) g
    rw [p]
    rcases red_sw_or_red_sw_mul i u with r | r
    · rw [q2 _ _ r, q1, map_mul]
    · have e := q2 _ _ r
      have e2 : T.adjacentSwap₃ i * (T.adjacentSwap₃ i * u) = u := by
        rw [← mul_assoc, T.adjacentSwap₃, Equiv.swap_mul_self, one_mul]
      rw [e2] at e
      rw [e, q1, map_mul, ← mul_assoc, ← pow_two, h, one_mul]
  have := hS 1
  rw [hg, mul_one] at this
  exact mul_eq_right.1 this.symm

theorem coxeterOf_holds : CoxeterOf := by
  intro p q r n g
  constructor
  · intro hg
    have h : g ∈ (Hat.map (T.braidPermutation n)).toMonoidHom.ker := hg
    rw [(r _ _ (T.braidPermutation n) fun u => ⟨_, (q n).2 u⟩).2] at h
    refine Subgroup.topologicalClosure_mono ((Subgroup.closure_le _).2 ?_) h
    rintro _ ⟨x, hx, rfl⟩
    have := map_eq_one_of_prm_eq_one_of_sq p q n ((QuotientGroup.mk'
      (Subgroup.normalClosure (Set.range fun i => sb n i ^ 2))).comp Hat.of) (fun i => by
        rw [MonoidHom.comp_apply, ← map_pow]
        refine (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨i.1, ?_⟩)
        have hs : sd n i = PresentedGroup.of i := dif_pos i.2
        simp only [sb, hs]) x hx
    exact (QuotientGroup.eq_one_iff _).1 this
  · intro hg
    have : PureBraidSubgroup (sb n) ≤ (Hat.map (T.braidPermutation n)).toMonoidHom.ker := by
      refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_)
        (isClosed_eq (Hat.map (T.braidPermutation n)).continuous continuous_const)
      rintro _ ⟨i, rfl⟩
      change Hat.map (T.braidPermutation n) (sb n i ^ 2) = 1
      rw [map_pow, sb, Hat.map, Hat.lift_of, MonoidHom.comp_apply, ← map_pow, sd]
      split_ifs
      · rw [p, pow_two, T.adjacentSwap₃, Equiv.swap_mul_self, map_one]
      · simp
    exact this hg

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

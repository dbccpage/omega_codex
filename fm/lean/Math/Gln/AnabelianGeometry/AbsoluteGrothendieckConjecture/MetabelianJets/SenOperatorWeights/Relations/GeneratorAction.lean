import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.CrossedHomomorphisms

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
noncomputable section
variable {A M G : Type} [Ring A] [AddCommGroup M] [Module A M] [Group G]

theorem gen_mem_quotientTrivialSubgroup {g : ℕ} (gen : Fin g × Fin 2 → G) (ρ : G →* Module.End A M) (N : Submodule A M)
    (H : ∀ (j : Fin g × Fin 2) (n : M), ∃ Φ : G → M, (∀ y z, Φ (y * z) = Φ y + ρ y (Φ z)) ∧ Φ (gen j) = n ∧
      (∀ j', j' ≠ j → Φ (gen j') = 0) ∧
      Φ ((List.finRange g).map fun i => gen (i, 0) * gen (i, 1) * (gen (i, 0))⁻¹ * (gen (i, 1))⁻¹).prod ∈ N)
    (j : Fin g × Fin 2) : gen j ∈ quotientTrivialSubgroup ρ N := by
  let c : Fin g → G := fun i => gen (i, 0) * gen (i, 1) * (gen (i, 0))⁻¹ * (gen (i, 1))⁻¹
  have key : ∀ L1 : List (Fin g), ∀ L2, L1 ++ L2 = List.finRange g →
      ∀ i ∈ L1, gen (i, 0) ∈ quotientTrivialSubgroup ρ N ∧ gen (i, 1) ∈ quotientTrivialSubgroup ρ N := by
    intro L1
    induction L1 using List.reverseRecOn with
    | nil => intro _ _ i hi; simp at hi
    | append_singleton L i ih =>
      intro L2 hL
      rw [List.append_assoc, List.singleton_append] at hL
      have ih' := ih _ hL
      have hnd : (L ++ i :: L2).Nodup := hL ▸ List.nodup_finRange g
      have hi : i ∉ L ++ L2 := (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
      have hP : (L.map c).prod ∈ quotientTrivialSubgroup ρ N := Subgroup.list_prod_mem _ fun y hy => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
        exact mul_mem (mul_mem (mul_mem (ih' l hl).1 (ih' l hl).2) (inv_mem (ih' l hl).1)) (inv_mem (ih' l hl).2)
      have main : ∀ (t : Fin 2) (n : M), ∃ Φ : G → M, (∀ y z, Φ (y * z) = Φ y + ρ y (Φ z)) ∧
          Φ (gen (i, t)) = n ∧ (∀ t', t' ≠ t → Φ (gen (i, t')) = 0) ∧ Φ (c i) ∈ N := by
        intro t n
        obtain ⟨Φ, h1, h2, h3, h4⟩ := H (i, t) n
        refine ⟨Φ, h1, h2, fun t' ht => h3 _ fun e => ht (congrArg Prod.snd e), ?_⟩
        have h0 : ∀ l ∈ L ++ L2, Φ (c l) = 0 := fun l hl => by
          have hne : ∀ t', (l, t') ≠ (i, t) := fun t' e => hi (by
            obtain rfl : l = i := congrArg Prod.fst e
            exact hl)
          show Φ (_ * _ * _ * _) = 0
          rw [crossedHom_commutator_of_right_eq_zero h1 (h3 _ (hne 1)), h3 _ (hne 0), map_zero, sub_zero]
        rw [← hL] at h4
        change Φ ((L ++ i :: L2).map c).prod ∈ N at h4
        rw [List.map_append, List.map_cons, crossedHom_prod_append_cons h1] at h4
        · exact mem_of_apply_mem_of_mem_quotientTrivialSubgroup hP h4
        · intro y hy
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
          exact h0 l (List.mem_append_left _ hl)
        · intro y hy
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
          exact h0 l (List.mem_append_right _ hl)
      have s1 : gen (i, 0) * gen (i, 1) * (gen (i, 0))⁻¹ ∈ quotientTrivialSubgroup ρ N := fun n => by
        obtain ⟨Φ, h1, h2, h3, h4⟩ := main 0 n
        have := crossedHom_commutator_of_right_eq_zero h1 (a := gen (i, 0)) (h3 1 (by decide))
        rw [h2] at this
        exact this ▸ h4
      have s2 : gen (i, 0) * gen (i, 1) * (gen (i, 0))⁻¹ * (gen (i, 1))⁻¹ * (gen (i, 0))⁻¹ ∈ quotientTrivialSubgroup ρ N :=
        fun n => by
        obtain ⟨Φ, h1, h2, h3, h4⟩ := main 1 (ρ (gen (i, 0))⁻¹ n)
        have := crossedHom_commutator_of_left_eq_zero h1 (b := gen (i, 1)) (h3 0 (by decide))
        rw [h2, ← Module.End.mul_apply (ρ (gen (i, 0))), ← map_mul, mul_inv_cancel, map_one,
          Module.End.one_apply] at this
        exact this ▸ h4
      have s3 : gen (i, 0) ∈ quotientTrivialSubgroup ρ N := by
        have := mul_mem (inv_mem s1) (mul_mem (inv_mem s2) s1)
        convert this using 1
        group
      have s4 : gen (i, 1) ∈ quotientTrivialSubgroup ρ N := by
        have := mul_mem (mul_mem (inv_mem s3) s1) s3
        convert this using 1
        group
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact ih' l hl
      · rw [List.mem_singleton.mp hl]
        exact ⟨s3, s4⟩
  obtain ⟨i, t⟩ := j
  have := key _ [] (List.append_nil _) i (List.mem_finRange i)
  fin_cases t
  · exact this.1
  · exact this.2

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel

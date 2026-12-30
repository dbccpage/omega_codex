import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.GroupsHermitianForms

open NumberField Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassGramSchmidt
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalMaassForms

theorem main : AnisotropicHermitianFiniteDim := by
  intro E _ _ b N₀ hadd hsmul hconj hdef hbd
  let B : E → E →ₗ[ℂ] ℂ := fun z =>
    { toFun := fun x => b x z, map_add' := fun x y => hadd x y z, map_smul' := fun c x => by simpa using hsmul c x z }
  have hB : ∀ x z, b x z = B z x := fun _ _ => rfl
  let Good : Finset E → Prop := fun s => (∀ x ∈ s, x ≠ 0) ∧ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → b x y = 0)
  let P : ℕ → Prop := fun k => ∃ s, Good s ∧ s.card = k
  have hP0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨s, hs, hk⟩ : P (Nat.findGreatest P N₀) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ t, Good t → t.card ≤ s.card := fun t ht => by
    rw [hk]; exact Nat.le_findGreatest (hbd t ht.1 ht.2) ⟨t, ht, rfl⟩
  refine Module.finite_def.2 ⟨s, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hw : ∑ e ∈ s, (b x e / b e e) • e ∈ Submodule.span ℂ (s : Set E) :=
    Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (Submodule.subset_span he)
  generalize hwd : ∑ e ∈ s, (b x e / b e e) • e = w at hw
  have horth : ∀ e' ∈ s, b (x - w) e' = 0 := by
    intro e' he'
    rw [hB, map_sub, ← hwd, map_sum, Finset.sum_eq_single e']
    · rw [map_smul, smul_eq_mul]
      show b x e' - b x e' / b e' e' * b e' e' = 0
      rw [div_mul_cancel₀ _ (fun h => hs.1 e' he' (hdef _ h)), sub_self]
    · intro e he hne
      rw [map_smul]
      show _ • b e e' = 0
      rw [hs.2 e he e' he' hne, smul_zero]
    · intro h
      exact absurd he' h
  by_cases hy : x - w = 0
  · rw [sub_eq_zero.1 hy]; exact hw
  · exfalso
    have hns : x - w ∉ s := fun h => hy (hdef _ (horth _ h))
    have hG : Good (insert (x - w) s) := by
      constructor
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact hy
        · exact hs.1 u hu
      · intro u hu u' hu' hne
        rcases Finset.mem_insert.1 hu with rfl | hu <;> rcases Finset.mem_insert.1 hu' with rfl | hu'
        · exact absurd rfl hne
        · exact horth u' hu'
        · rw [hconj, horth u hu, map_zero]
        · exact hs.2 u hu u' hu' hne
    have := hmax _ hG
    rw [Finset.card_insert_of_notMem hns] at this
    omega

end GeneralLinearForms.Proofs₂.MaassGramSchmidt

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement

namespace AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
open Module
noncomputable section

theorem exists_coordinates_finrank_add_le {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite ι]
    (W0 W : Submodule K V) (hW : W0 ≤ W) (φ : ι → V →ₗ[K] K) (hφ : ∀ i, ∀ w ∈ W0, φ i w = 0) :
    ∃ (n : ℕ) (a : Fin n → ι), finrank K W0 + n ≤ finrank K W ∧
      ∀ w ∈ W, (∀ k, φ (a k) w = 0) → ∀ i, φ i w = 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K (fun i => ((φ i).comp W.subtype : Dual K W))
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  refine ⟨Fintype.card κ, a ∘ (Fintype.equivFin κ).symm, ?_, ?_⟩
  · have h1 : finrank K (W0.comap W.subtype) + finrank K (W0.comap W.subtype).dualAnnihilator = finrank K W :=
      Subspace.finrank_add_finrank_dualAnnihilator_eq (W0.comap W.subtype)
    have h2 : finrank K (W0.comap W.subtype) = finrank K W0 := (Submodule.comapSubtypeEquivOfLe hW).finrank_eq
    have h3 := finrank_span_eq_card hli
    have h4 : Submodule.span K (Set.range ((fun i => ((φ i).comp W.subtype : Dual K W)) ∘ a)) ≤
        (W0.comap W.subtype).dualAnnihilator := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
      intro w hw
      exact hφ _ _ hw
    exact (Nat.add_le_add h2.ge (h3.ge.trans (Submodule.finrank_mono h4))).trans h1.le
  · intro w hw h0 i
    have h4 : Submodule.span K (Set.range ((fun i => ((φ i).comp W.subtype : Dual K W)) ∘ a)) ≤
        (Submodule.span K {(⟨w, hw⟩ : W)}).dualAnnihilator := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have := h0 (Fintype.equivFin κ k)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      simp [this]
    rw [hsp] at h4
    have h5 := h4 (Submodule.subset_span ⟨i, rfl⟩)
    rw [Submodule.mem_dualAnnihilator] at h5
    exact h5 ⟨w, hw⟩ (Submodule.mem_span_singleton_self _)

theorem exists_independent_generators_mod_submodule {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite ι]
    (W0 : Submodule K V) (v : ι → V) (A : Set ι) :
    ∃ (n : ℕ) (a : Fin n → ι), (∀ k, a k ∈ A) ∧
      finrank K (W0 ⊔ Submodule.span K (v '' A) : Submodule K V) ≤ finrank K W0 + n ∧
      ∀ c : Fin n → K, ∑ k, c k • v (a k) ∈ W0 → ∀ k, c k = 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K (fun i : A => W0.mkQ (v i))
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun k => a (e k), fun k => (a (e k)).2, ?_, ?_⟩
  · have h1 : W0 ⊔ Submodule.span K (v '' A) ≤ W0 ⊔ Submodule.span K (Set.range fun k => v (a k)) := by
      refine sup_le le_sup_left ?_
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have h2 : W0.mkQ (v i) ∈ Submodule.span K (Set.range ((fun i : A => W0.mkQ (v i)) ∘ a)) := by
        rw [hsp]; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have h3 : Submodule.span K (Set.range ((fun i : A => W0.mkQ (v i)) ∘ a)) =
          (Submodule.span K (Set.range fun k => v (a k))).map W0.mkQ := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [h3, ← Submodule.mem_comap, Submodule.comap_map_mkQ] at h2
      exact h2
    have h2 := Submodule.finrank_mono h1
    have h3 := Submodule.finrank_add_le_finrank_add_finrank W0 (Submodule.span K (Set.range fun k => v (a k)))
    have h4 : finrank K (Submodule.span K (Set.range fun k => v (a k))) ≤ Fintype.card κ :=
      finrank_range_le_card (fun k => v (a k))
    omega
  · intro c hc
    have h1 := (hli.comp e e.injective)
    rw [Fintype.linearIndependent_iff] at h1
    refine h1 c ?_
    have h2 : W0.mkQ (∑ k, c k • v (a (e k))) = 0 := (Submodule.Quotient.mk_eq_zero W0).mpr hc
    simpa only [map_sum, map_smul, Function.comp_apply] using h2

theorem exists_finset_representatives {α : Type} (N : α → α → Prop) (hr : ∀ x, N x x) (hs : ∀ x y, N x y → N y x) (x : α)
    (T : Finset α) : ∃ XX : Finset α, x ∈ XX ∧ (∀ y ∈ XX, ∀ y' ∈ XX, N y y' → y = y') ∧
      ∀ t ∈ T, ∃ y ∈ XX, N y t := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨{x}, by simp, by simp +contextual, by simp⟩
  | insert t T _ ih =>
    obtain ⟨XX, h1, h2, h3⟩ := ih
    by_cases h : ∃ y ∈ XX, N y t
    · refine ⟨XX, h1, h2, fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      exacts [h, h3 u hu]
    · refine ⟨insert t XX, Finset.mem_insert_of_mem h1, fun y hy y' hy' hN => ?_, fun u hu => ?_⟩
      · rcases Finset.mem_insert.mp hy with e | hy <;> rcases Finset.mem_insert.mp hy' with e' | hy'
        · rw [e, e']
        · exact absurd ⟨y', hy', e ▸ hs _ _ hN⟩ h
        · exact absurd ⟨y, hy, e' ▸ hN⟩ h
        · exact h2 y hy y' hy' hN
      · rcases Finset.mem_insert.mp hu with rfl | hu
        · exact ⟨u, Finset.mem_insert_self _ _, hr u⟩
        · obtain ⟨y, hy, hN⟩ := h3 u hu
          exact ⟨y, Finset.mem_insert_of_mem hy, hN⟩

theorem exists_nontrivial_relation_of_card_lt {P α ι : Type} [CommRing P] [Nontrivial P] [Fintype α] [Fintype ι]
    (hc : Fintype.card ι < Fintype.card α) (x : α → ι → P) :
    ∃ c : α → P, (∃ a, c a ≠ 0) ∧ ∀ i, ∑ a, c a * x a i = 0 := by
  have h : ¬ LinearIndependent P x := fun hl => by
    have := hl.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  rw [Fintype.not_linearIndependent_iff] at h
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨c, h2, fun i => ?_⟩
  have := congrFun h1 i
  simpa [Finset.sum_apply] using this

end
end AbsoluteGrothendieck.DiscClassDeformation.PartDimensions

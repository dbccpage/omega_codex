import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem abelianSimpleLengthExtension_of_comap_of_map (h1 : HilbertianFields.AbelianSimpleQuotientComap) (h2 : HilbertianFields.GeneralizedDerivedSubgroupMap) (h3 : HilbertianFields.GeneralizedDerivedSubgroupNormal) : HilbertianFields.AbelianSimpleLengthExtension := by
  have le : ∀ (G H : Type) [Group G] [Group H] (φ : G →* H) (B : Subgroup G) (B' : Subgroup H), B.map φ ≤ B' → NormalizesSubgroup₃ B' (B.map φ) →
      (generalizedDerivedSubgroup B).map φ ≤ generalizedDerivedSubgroup B' := by
    intro G H _ _ φ B B' hB hN
    refine le_sInf fun U hU => ?_
    rw [Subgroup.map_le_iff_le_comap]
    exact (sInf_le (show B ⊓ U.comap φ ∈ {U | IsAbelianSimpleQuotient B U} from h1 G H φ B B' U hB hN hU)).trans inf_le_right
  have mp : ∀ (G H : Type) [Group G] [Finite G] [Group H] (φ : G →* H) (i : ℕ) (B : Subgroup G),
      (generalizedDerivedSubgroup^[i] B).map φ = generalizedDerivedSubgroup^[i] (B.map φ) := by
    intro G H _ _ _ φ i
    induction i with
    | zero => intro B; rfl
    | succ i ih =>
      intro B
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      congr 1
      exact le_antisymm (le G H φ B _ le_rfl fun b hb u hu => mul_mem (mul_mem hb hu) (inv_mem hb)) (h2 G H φ B)
  have mono : ∀ (G : Type) [Group G] (i : ℕ) (A B : Subgroup G), A.Normal → A ≤ B → (generalizedDerivedSubgroup^[i] A).Normal ∧ generalizedDerivedSubgroup^[i] A ≤ generalizedDerivedSubgroup^[i] B := by
    intro G _ i
    induction i with
    | zero => intro A B hA hAB; exact ⟨hA, hAB⟩
    | succ i ih =>
      intro A B hA hAB
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      refine ih _ _ ((h3.1 G A).2 hA) ?_
      have := le G G (MonoidHom.id G) A B (by rwa [Subgroup.map_id]) (by
        rw [Subgroup.map_id]
        exact fun b _ u hu => hA.conj_mem u hu b)
      rwa [Subgroup.map_id] at this
  intro G H _ _ _ φ m n hr hm hn
  unfold AbelianSimpleLengthLE at hm hn ⊢
  have a1 : generalizedDerivedSubgroup^[m] (⊤ : Subgroup G) ≤ φ.ker := by
    rw [← Subgroup.map_eq_bot_iff, mp, ← MonoidHom.range_eq_map, eq_bot_iff, ← hm]
    exact (mono H m _ ⊤ hr le_top).2
  have a2 : generalizedDerivedSubgroup^[n] φ.ker = ⊥ := by
    have := mp φ.ker G φ.ker.subtype n ⊤
    rw [hn, Subgroup.map_bot, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at this
    exact this.symm
  rw [add_comm, Function.iterate_add_apply, eq_bot_iff, ← a2]
  exact (mono G n _ _ (mono G m ⊤ ⊤ inferInstance le_rfl).1 a1).2

end HilbertianFields.HilbertianProofs

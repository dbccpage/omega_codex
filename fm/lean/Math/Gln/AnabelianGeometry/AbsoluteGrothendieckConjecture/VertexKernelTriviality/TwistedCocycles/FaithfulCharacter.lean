import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements

namespace AbsoluteGrothendieck.VertexKernelTriviality.TwistedCocycles₂
noncomputable section

theorem exists_injective_hom_galoisField_units (p l a : ℕ) [Fact p.Prime] [Fact l.Prime] (hl : l ≠ p) (C : Type) [Group C] [IsCyclic C]
    (hC : Nat.card C = p ^ a) : ∃ m : ℕ, m ≠ 0 ∧ ∃ j : C →* (GaloisField l m)ˣ, Function.Injective j := by
  have hp : p.Prime := Fact.out
  have hm : Nat.totient (p ^ a) ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  refine ⟨Nat.totient (p ^ a), hm, ?_⟩
  have hco : Nat.Coprime l (p ^ a) := Nat.Coprime.pow_right a ((Nat.coprime_primes Fact.out hp).2 hl)
  have h1 := Nat.ModEq.pow_totient hco
  have hd : p ^ a ∣ Nat.card (GaloisField l (Nat.totient (p ^ a)))ˣ := by
    rw [Nat.card_units, GaloisField.card l _ hm]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Fact.out : l.Prime).pos)).1 h1.symm
  obtain ⟨B, hB⟩ := Sylow.exists_subgroup_card_pow_prime p hd
  let φ : C ≃* B := mulEquivOfCyclicCardEq (hC.trans hB.symm)
  exact ⟨B.subtype.comp φ.toMonoidHom, B.subtype_injective.comp φ.injective⟩

theorem exists_galoisField_character_with_kernel (p l a : ℕ) [Fact p.Prime] [Fact l.Prime] (hl : l ≠ p) {F : Type} [Group F] (N N1 : Subgroup F)
    (h1 : N1 ≤ N) (h2 : N ≤ SubgroupNormaliser N1) (ha : N1.relIndex N = p ^ a) (c : F) (hc : Subgroup.zpowers c ⊔ N1 = N) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ t : N →* (GaloisField l m)ˣ, ∀ u : N, t u = 1 ↔ (u : F) ∈ N1 := by
  have : (N1.subgroupOf N).Normal := Subgroup.normal_subgroupOf_of_le_normalizer h2
  have hcN : c ∈ N := by rw [← hc]; exact Subgroup.mem_sup_left (Subgroup.mem_zpowers c)
  have : IsCyclic (N ⧸ N1.subgroupOf N) := by
    refine ⟨⟨QuotientGroup.mk' _ ⟨c, hcN⟩, fun x => ?_⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    have hle : N ≤ ((Subgroup.zpowers (QuotientGroup.mk' (N1.subgroupOf N) ⟨c, hcN⟩)).comap
        (QuotientGroup.mk' (N1.subgroupOf N))).map N.subtype := by
      refine hc.symm.le.trans (sup_le ?_ fun s hs => ?_)
      · rw [Subgroup.zpowers_le]
        exact ⟨⟨c, hcN⟩, Subgroup.mem_zpowers _, rfl⟩
      · refine ⟨⟨s, h1 hs⟩, ?_, rfl⟩
        have : QuotientGroup.mk' (N1.subgroupOf N) ⟨s, h1 hs⟩ = 1 := (QuotientGroup.eq_one_iff _).2 hs
        show QuotientGroup.mk' (N1.subgroupOf N) ⟨s, h1 hs⟩ ∈ Subgroup.zpowers _
        rw [this]; exact Subgroup.one_mem _
    obtain ⟨u, hu, hue⟩ := hle g.2
    have : u = g := Subtype.ext hue
    subst this
    exact hu
  obtain ⟨m, hm, j, hj⟩ := exists_injective_hom_galoisField_units p l a hl (N ⧸ N1.subgroupOf N) ha
  refine ⟨m, hm, j.comp (QuotientGroup.mk' _), fun u => ?_⟩
  rw [MonoidHom.comp_apply, map_eq_one_iff j hj]
  exact QuotientGroup.eq_one_iff _

end
end AbsoluteGrothendieck.VertexKernelTriviality.TwistedCocycles₂

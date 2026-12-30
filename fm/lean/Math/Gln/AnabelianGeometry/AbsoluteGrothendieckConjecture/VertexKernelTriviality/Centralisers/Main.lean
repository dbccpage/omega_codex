import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.CharacterLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.TwoGeneratorCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.HeisenbergGroup

namespace AbsoluteGrothendieck.VertexKernelTriviality.CharacterCentralisers
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F] {l : ℕ} [Fact l.Prime]

theorem zpow_or_zpow_of_commute_mod {r : ℕ} {e : Fin (r + 1) → F} (he : ProfiniteSurfaceGroupLocal.FreeAll e) {N A M : OpenSubgroup F} (hA : Nle A N)
    (hM : Lam l N A M) : ∃ M' : OpenSubgroup F, Lam l N A M' ∧ M' ≤ M ∧ ∀ c ∈ A, ∀ d ∈ A, c * d * c⁻¹ * d⁻¹ ∈ M' →
      (∃ i : ℤ, (d ^ i)⁻¹ * c ∈ M) ∨ ∃ i : ℤ, (c ^ i)⁻¹ * d ∈ M := by
  obtain ⟨Q, _, _, q, hQ, hq⟩ := exists_finite_isPGroup_quotient hA hM
  have key : ∀ t : Q × Q, ∃ M' : OpenSubgroup F, Lam l N A M' ∧ M' ≤ M ∧ ∀ c d : (A : Subgroup F), q c = t.1 →
      q d = t.2 → (c : F) * d * (c : F)⁻¹ * (d : F)⁻¹ ∈ M' → t.1 ∈ Subgroup.zpowers t.2 ∨ t.2 ∈ Subgroup.zpowers t.1 := by
    rintro ⟨a, b⟩
    by_cases h : a ∈ Subgroup.zpowers b ∨ b ∈ Subgroup.zpowers a
    · exact ⟨M, hM, le_rfl, fun _ _ _ _ _ => h⟩
    obtain ⟨H, ha, hb, χ, h1, h2⟩ := exists_character_pair_on_two_generators hQ a b (not_or.1 h).1 (not_or.1 h).2
    obtain ⟨M', V, s, hM', hle, hs, hV⟩ := exists_lift_character_openSubgroup he hA hM q (fun u hu => (hq u).2 hu) H χ heisenbergAbelianization heisenberg_proj_surjective heisenberg_isPGroup
    refine ⟨M', hM', hle, fun c d hc hd hcd => ?_⟩
    dsimp only at hc hd
    subst hc hd
    obtain ⟨hc, h3⟩ := hV c ha
    obtain ⟨hd, h4⟩ := hV d hb
    have h5 := hs (⟨c, hc⟩ * ⟨d, hd⟩ * ⟨c, hc⟩⁻¹ * ⟨d, hd⟩⁻¹) hcd
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h5
    exact absurd h5 (heisenberg_mul_ne_mul_of_proj_eq_basis _ _ (h3.trans h1) (h4.trans h2))
  choose f hf using key
  obtain ⟨M', hM', hle⟩ := levelRelation_lam_fin hA f fun t => (hf t).1
  have aux : ∀ c d : (A : Subgroup F), q c ∈ Subgroup.zpowers (q d) → ∃ i : ℤ, ((d : F) ^ i)⁻¹ * c ∈ M := by
    rintro c d ⟨i, hi⟩
    refine ⟨i, (hq ((d ^ i)⁻¹ * c)).1 ?_⟩
    rw [map_mul, map_inv, map_zpow, ← hi, inv_mul_cancel]
  refine ⟨M', hM', le_trans (hle (1, 1)) (hf _).2.1, fun c hc d hd hcd => ?_⟩
  exact ((hf (q ⟨c, hc⟩, q ⟨d, hd⟩)).2.2 ⟨c, hc⟩ ⟨d, hd⟩ rfl rfl (hle _ hcd)).imp (aux _ _) (aux _ _)

theorem root_unique_mod {r : ℕ} {e : Fin (r + 1) → F} (he : ProfiniteSurfaceGroupLocal.FreeAll e) {N A M : OpenSubgroup F} (hA : Nle A N)
    (hM : Lam l N A M) : ∃ M' : OpenSubgroup F, Lam l N A M' ∧ M' ≤ M ∧ ∀ c ∈ A, ∀ d ∈ A, ∀ i : ℤ,
      (c ^ i)⁻¹ * d ^ i ∈ M' → c ^ i ∉ M → c⁻¹ * d ∈ M := by
  obtain ⟨Q, _, _, q, hQ, hq⟩ := exists_finite_isPGroup_quotient hA hM
  obtain ⟨v, hv⟩ := IsPGroup.iff_card.1 hQ
  have key : ∀ t : Q × Q, ∃ M' : OpenSubgroup F, Lam l N A M' ∧ M' ≤ M ∧ ∀ c d : (A : Subgroup F), q c = t.1 →
      q d = t.2 → ∀ i : ℤ, ((c : F) ^ i)⁻¹ * (d : F) ^ i ∈ M' → ¬ ((l : ℤ) ^ v ∣ i) → t.1 = t.2 := by
    rintro ⟨a, b⟩
    obtain ⟨H, ha, hb, n, j, χ, rfl, h1⟩ := exists_character_separating_two hQ a b
    have hP : IsPGroup l (Multiplicative (ZMod (l ^ (j + v)))) :=
      IsPGroup.of_card (n := j + v) (Nat.card_zmod _)
    obtain ⟨M', V, s, hM', hle, hs, hV⟩ := exists_lift_character_openSubgroup he hA hM q (fun u hu => (hq u).2 hu) H χ
      (zmodReductionHom (pow_dvd_pow l (Nat.le_add_right j v))) (zmodReductionHom_surjective _) hP
    refine ⟨M', hM', hle, fun c d hc hd i hcd hi => ?_⟩
    dsimp only at hc hd
    subst hc hd
    obtain ⟨hc, h3⟩ := hV c ha
    obtain ⟨hd, h4⟩ := hV d hb
    have h5 := hs ((⟨c, hc⟩ ^ i)⁻¹ * ⟨d, hd⟩ ^ i) hcd
    rw [map_mul, map_inv, map_zpow, map_zpow, inv_mul_eq_one] at h5
    exact h1 (h3.symm.trans ((zmodReductionHom_eq_of_zpow_eq j v _ _ i h5 hi).trans h4))
  choose f hf using key
  obtain ⟨M', hM', hle⟩ := levelRelation_lam_fin hA f fun t => (hf t).1
  refine ⟨M', hM', le_trans (hle (1, 1)) (hf _).2.1, fun c hc d hd i hcd hi => ?_⟩
  have h := (hf (q ⟨c, hc⟩, q ⟨d, hd⟩)).2.2 ⟨c, hc⟩ ⟨d, hd⟩ rfl rfl i (hle _ hcd) (by
    rintro ⟨m, rfl⟩
    refine hi ((hq (⟨c, hc⟩ ^ ((l : ℤ) ^ v * m))).1 ?_)
    rw [map_zpow, zpow_mul, ← Nat.cast_pow, zpow_natCast, ← hv, pow_card_eq_one', one_zpow])
  refine (hq ((⟨c, hc⟩)⁻¹ * ⟨d, hd⟩)).1 ?_
  rw [map_mul, map_inv, inv_mul_eq_one]
  exact h

theorem centraliserTheorem_holds₄ : CentraliserTheorem := by
  intro l _ F _ _ _ _ _ _ r e N A M0 he hA h0
  obtain ⟨M2, h2, h20, hu⟩ := root_unique_mod he hA h0
  obtain ⟨M3, h3, h32, hc⟩ := zpow_or_zpow_of_commute_mod he hA h2
  refine ⟨M3, h3, le_trans h32 h20, fun y hy k hk z hz hk0 hky hkz => ?_⟩
  rcases hc k hk z hz hkz with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hz' : y * z * y⁻¹ ∈ A := conj_mem_of_mem_normaliser₃ (hA.2 hy) hz
    have h4 : z ^ i ∉ M0 := fun h => hk0 (by simpa using M0.toSubgroup.mul_mem h (h20 hi))
    have h5 : (z ^ i)⁻¹ * (y * z * y⁻¹) ^ i ∈ M2 := by
      have := M2.toSubgroup.mul_mem (M2.toSubgroup.mul_mem hi
        (conj_mem_of_mem_normaliser₃ (h2.1.2 (N.toSubgroup.inv_mem (hA.1 hk))) (M2.toSubgroup.inv_mem (h32 hky))))
        (conj_mem_of_mem_normaliser₃ (h2.1.2 hy) (M2.toSubgroup.inv_mem hi))
      rw [conj_zpow]
      convert this using 1
      group
      exact Iff.rfl
    have := conj_mem_of_mem_normaliser₃ (h0.1.2 (hA.1 hz)) (M0.toSubgroup.inv_mem (hu z hz _ hz' i h5 h4))
    convert this using 1
    group
    exact Iff.rfl
  · have hn : ((M0 : Subgroup F).subgroupOf N).Normal := ⟨fun u hu g => by
      rw [Subgroup.mem_subgroupOf] at hu ⊢
      exact conj_mem_of_mem_normaliser₃ (h0.1.2 g.2) hu⟩
    let φ := QuotientGroup.mk' ((M0 : Subgroup F).subgroupOf N)
    have hφ : ∀ u : (N : Subgroup F), φ u = 1 ↔ (u : F) ∈ M0 := fun u => QuotientGroup.eq_one_iff u
    have h4 := (hφ (⟨k, hA.1 hk⟩ * ⟨y, hy⟩ * ⟨k, hA.1 hk⟩⁻¹ * ⟨y, hy⟩⁻¹)).2 (h20 (h32 hky))
    have h5 := (hφ ((⟨k, hA.1 hk⟩ ^ i)⁻¹ * ⟨z, hA.1 hz⟩)).2 (h20 hi)
    refine (hφ (⟨z, hA.1 hz⟩ * ⟨y, hy⟩ * ⟨z, hA.1 hz⟩⁻¹ * ⟨y, hy⟩⁻¹)).1 ?_
    rw [map_mul, map_inv, map_zpow, inv_mul_eq_one] at h5
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h4 ⊢
    rw [← h5]
    exact (Commute.zpow_left h4 i : _)

end
end AbsoluteGrothendieck.VertexKernelTriviality.CharacterCentralisers

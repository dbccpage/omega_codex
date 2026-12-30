import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.CharacterSurjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.RankLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.ProPAutomorphisms.FrattiniAutomorphisms

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem natCard_multiplicative_zmod : Nat.card (Multiplicative (ZMod p)) = p :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
theorem exists_points_separating_characters {I : Type} [Group I] (ρ : ℕ) : ∀ X : Subgroup (I →* Multiplicative (ZMod p)), Finite X →
    Nat.card X ≤ p ^ ρ → ∃ y : Fin ρ → I, ∀ χ ∈ X, (∀ k : Fin ρ, χ (y k) = 1) → χ = 1 := by
  induction ρ with
  | zero =>
    intro X _ h
    exact ⟨Fin.elim0, fun χ hχ _ => by rwa [X.eq_bot_of_card_le (by simpa using h), Subgroup.mem_bot] at hχ⟩
  | succ ρ ih =>
    intro X _ h
    by_cases h0 : ∃ χ ∈ X, ∃ y : I, χ y ≠ 1
    · obtain ⟨χ0, h0, y0, h1⟩ := h0
      let e : X →* Multiplicative (ZMod p) := MonoidHom.mk' (fun χ => χ.1 y0) fun _ _ => rfl
      have h2 : Nat.card e.range = p := by
        have hd := e.range.card_subgroup_dvd_card
        rw [natCard_multiplicative_zmod] at hd
        refine ((Nat.dvd_prime Fact.out).1 hd).resolve_left fun h => h1 ?_
        have : e ⟨χ0, h0⟩ ∈ e.range := ⟨_, rfl⟩
        rwa [Subgroup.card_eq_one.1 h, Subgroup.mem_bot] at this
      have h3 := e.ker.card_mul_index
      rw [Subgroup.index_ker, h2] at h3
      have h4 : Nat.card (e.ker.map X.subtype) = Nat.card e.ker := Subgroup.card_map_of_injective X.subtype_injective
      obtain ⟨y, hy⟩ := ih (e.ker.map X.subtype) (Nat.finite_of_card_ne_zero (h4 ▸ Nat.card_pos.ne')) (by
        rw [← h3, pow_succ] at h
        exact h4 ▸ Nat.le_of_mul_le_mul_right h (Fact.out : p.Prime).pos)
      exact ⟨Fin.cons y0 y, fun χ hχ k => hy χ ⟨⟨χ, hχ⟩, k 0, rfl⟩ fun j => k j.succ⟩
    · push Not at h0
      exact ⟨fun _ => 1, fun χ hχ _ => MonoidHom.ext (h0 χ hχ)⟩
theorem eq_top_of_isPGroup_of_characters_trivial_via_frattini {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q) {H : Subgroup Q}
    (h : ∀ χ : Q →* Multiplicative (ZMod p), (∀ s ∈ H, χ s = 1) → ∀ s : Q, χ s = 1) : H = ⊤ := by
  by_contra hne
  have : Finite (Subgroup Q) := Finite.of_injective (fun H : Subgroup Q => (H : Set Q)) SetLike.coe_injective
  obtain ⟨K, hK, hGK⟩ := (eq_top_or_exists_le_coatom H).resolve_left hne
  have := hQ.isNilpotent
  have hKn : K.Normal := Subgroup.NormalizerCondition.normal_of_coatom K Group.normalizerCondition_of_isNilpotent hK
  let e := mulEquivOfPrimeCardEq (AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms.card_quotient_eq_of_isCoatom p hQ K hK) (natCard_multiplicative_zmod (p := p))
  refine hK.1 (eq_top_iff.2 fun s _ => (QuotientGroup.eq_one_iff s).1 (e.injective ?_))
  rw [map_one]
  exact h (e.toMonoidHom.comp (QuotientGroup.mk' K)) (fun s hs => by
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff s).2 (hGK hs), map_one]) s
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem exists_generators_of_hasCharacterRank {O I : Subgroup G} (hO : ∀ W : Subgroup G, Fam p W → O ≤ W) {ρ : ℕ} (h : HasCharacterRank p O I ρ) :
    ∃ y : Fin ρ → G, ∀ H W : Subgroup G, Fam p W → W ≤ H → (∀ k : Fin ρ, y k ∈ H) → I ≤ H := by
  have h' : Nat.card (charactersKilling p O I) = p ^ ρ := h
  obtain ⟨y, hy⟩ := exists_points_separating_characters ρ (charactersKilling p O I)
    (Nat.finite_of_card_ne_zero (h' ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) h'.le
  refine ⟨fun k => y k, fun H W hW hWH hH s hs => ?_⟩
  obtain ⟨l, hl⟩ := fam_pow hW
  have := hW.1
  have : W.FiniteIndex := ⟨by obtain ⟨b, hb⟩ := hW.2.2; rw [hb]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hQ : IsPGroup p (I ⧸ W.subgroupOf I) := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨l + 0, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 (hl g 0)⟩
  have : DiscreteTopology (I ⧸ W.subgroupOf I) :=
    QuotientGroup.discreteTopology (hW.2.1.preimage continuous_subtype_val)
  have hq : IsLocallyConstant (fun v : I => (QuotientGroup.mk v : I ⧸ W.subgroupOf I)) :=
    (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have k := eq_top_of_isPGroup_of_characters_trivial_via_frattini hQ (H := (H.subgroupOf I).map (QuotientGroup.mk' _)) fun χ hχ q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact DFunLike.congr_fun (hy (χ.comp (QuotientGroup.mk' _)) ⟨hq.comp χ, fun d hd => by
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff d).2 (hO W hW hd), map_one]⟩
      fun k => hχ _ ⟨y k, hH k, rfl⟩) g
  obtain ⟨u, hu, e⟩ : QuotientGroup.mk' _ ⟨s, hs⟩ ∈ (H.subgroupOf I).map (QuotientGroup.mk' (W.subgroupOf I)) :=
    k ▸ Subgroup.mem_top _
  have e1 : u⁻¹ * ⟨s, hs⟩ ∈ W.subgroupOf I := QuotientGroup.eq.1 e
  have e2 : (u : G)⁻¹ * s ∈ W := e1
  simpa using H.mul_mem hu (hWH e2)
theorem exists_family_member_large_index [CompactSpace G] {b : ℕ} (R : Fin b → Subgroup G) (J : Finset (Fin b)) (m : ℕ)
    (h : ∀ j ∈ J, ∃ c ∈ R j, ∃ W : Subgroup G, Fam p W ∧ c ^ p ^ m ∉ W) :
    ∃ U : Subgroup G, Fam p U ∧ ∀ j ∈ J, (U ⊔ R j).index * (m + 1) ≤ U.index := by
  have k : ∃ U : Subgroup G, Fam p U ∧ ∀ j ∈ J, ∃ c ∈ R j, c ^ p ^ m ∉ U := by
    induction J using Finset.induction_on with
    | empty => exact ⟨⊤, ⟨inferInstance, isOpen_univ, 0, by simp⟩, by simp⟩
    | insert j J _ ih =>
      obtain ⟨U, hU, k⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      obtain ⟨c, hc, W, hW, k2⟩ := h j (Finset.mem_insert_self _ _)
      refine ⟨U ⊓ W, openNormalFamily_inf hU hW, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨c, hc, fun e => k2 e.2⟩
      · exact (k i hi).imp fun c hc => ⟨hc.1, fun e => hc.2 e.1⟩
  obtain ⟨U, hU, k⟩ := k
  refine ⟨U, hU, fun j hj => ?_⟩
  obtain ⟨c, hc, k⟩ := k j hj
  obtain ⟨_, -, l, hl⟩ := hU
  rw [← Subgroup.relIndex_mul_index (le_sup_left : U ≤ U ⊔ R j), mul_comm]
  refine Nat.mul_le_mul_right _ ?_
  have hd := Subgroup.relIndex_dvd_index_of_normal U (U ⊔ R j)
  rw [hl] at hd
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Fact.out).1 hd
  have h1 : c ^ p ^ e ∈ U := he ▸ (U.subgroupOf (U ⊔ R j)).pow_index_mem ⟨c, Subgroup.mem_sup_right hc⟩
  have h2 : m < e := by
    by_contra h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h2)
    exact k (by rw [pow_add, pow_mul]; exact U.pow_mem h1 _)
  rw [he]
  exact h2.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂

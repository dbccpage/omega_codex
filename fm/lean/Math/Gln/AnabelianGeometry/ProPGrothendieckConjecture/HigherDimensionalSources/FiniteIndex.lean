import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources

def FR' : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [TotallyDisconnectedSpace Q],
    (∀ U : Subgroup Q, IsOpen (U : Set Q) → ∃ k : ℕ, U.index = p ^ k) →
    ∀ (s : Finset Q), (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤ →
    ∀ D : Subgroup Q, IsOpen (D : Set Q) →
      ∃ H ∈ nhds (1 : Q), ∀ Z : Subgroup Q, IsClosed (Z : Set Q) → Z ≤ D →
        (∀ g ∈ D, ∃ z ∈ Z, z⁻¹ * g ∈ H) → Z = D

example : FR' ↔ FrattiniOfOpenIsOpen := by
  constructor
  · intro h p _ Q _ _ _ _ _ s D hU hs hD
    obtain ⟨H, hH, h⟩ := h p Q (fun U hUo => hU ⟨U, hUo⟩) s hs D hD
    exact ⟨H, hH, fun Z hZ hc hg => (h Z hc hZ hg).ge⟩
  · intro h p _ Q _ _ _ _ _ hU s hs D hD
    obtain ⟨H, hH, h⟩ := h p Q s D (fun U => hU U.toSubgroup U.isOpen) hs hD
    exact ⟨H, hH, fun Z hc hZ hg => le_antisymm hZ (h Z hZ hc hg)⟩

theorem fr_finite {Q F : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group F] [Finite F]
    (s : Finset Q) (hs : (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤) :
    {f : Q →* F | IsOpen (f.ker : Set Q)}.Finite := by
  refine Set.Finite.of_finite_image (f := fun (f : Q →* F) (x : s) => f x) (Set.toFinite _) ?_
  intro f hf g hg h
  have ho : IsOpen (f.eqLocus g : Set Q) := by
    refine Subgroup.isOpen_mono (H₁ := f.ker ⊓ g.ker) ?_ (IsOpen.inter hf hg)
    intro x hx
    exact (MonoidHom.mem_ker.1 hx.1).trans (MonoidHom.mem_ker.1 hx.2).symm
  have ht : (Subgroup.closure (s : Set Q)).topologicalClosure ≤ f.eqLocus g :=
    Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).2 fun x hx => congrFun h ⟨x, hx⟩) (Subgroup.isClosed_of_isOpen _ ho)
  ext x
  exact ht (hs ▸ Subgroup.mem_top x)

theorem fr_nhds {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (s : Finset Q) (hs : (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤) (n : ℕ) (hn : n ≠ 0) :
    ∃ H ∈ nhds (1 : Q), ∀ M : Subgroup Q, IsOpen (M : Set Q) → M.index = n → H ⊆ M := by
  refine ⟨⋂ f ∈ {f : Q →* Equiv.Perm (Fin n) | IsOpen (f.ker : Set Q)}, (f.ker : Set Q), ?_, ?_⟩
  · exact (Filter.biInter_mem (fr_finite s hs)).2 fun f hf => IsOpen.mem_nhds hf f.ker.one_mem
  · intro M hM hi
    have : M.FiniteIndex := ⟨hi ▸ hn⟩
    let e : (Q ⧸ M) ≃ Fin n := Finite.equivFinOfCardEq hi
    let f : Q →* Equiv.Perm (Fin n) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q (Q ⧸ M))
    have hk : f.ker = M.normalCore := by
      rw [Subgroup.normalCore_eq_ker]
      ext x
      simp only [f, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_eq_one_iff _ e.permCongrHom.injective]
    have ho : IsOpen (f.ker : Set Q) := by
      rw [hk]
      exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
        (M.normalCore_isClosed (Subgroup.isClosed_of_isOpen _ hM))
    intro x hx
    have hx' : x ∈ f.ker := Set.mem_iInter₂.1 hx f ho
    exact M.normalCore_le (hk ▸ hx')

theorem fr_index {G : Type} [Group G] [Finite G] {p e : ℕ} [hp : Fact p.Prime] (hG : Nat.card G ∣ p ^ e)
    (A : Subgroup G) (hA : A ≠ ⊤) : ∃ M : Subgroup G, A ≤ M ∧ M.index = p := by
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1 hG
  obtain ⟨n, hn, hA'⟩ := (Nat.dvd_prime_pow hp.out).1 (hm ▸ A.card_subgroup_dvd_card)
  have hne : n ≠ m := fun h => hA (Subgroup.eq_top_of_card_eq A (by rw [hA', hm, h]))
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨M, hM, hAM⟩ := Sylow.exists_subgroup_card_pow_prime_le p (m := k)
    (hm ▸ pow_dvd_pow p k.le_succ) A hA' (by omega)
  refine ⟨M, hAM, ?_⟩
  have h := M.card_mul_index
  rw [hM, hm, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos k) h

theorem fr : FrattiniOfOpenIsOpen := by
  intro p hp Q _ _ _ _ _ s D hU hs hD
  have hD0 : D.index ≠ 0 := by
    obtain ⟨e, he⟩ := hU ⟨D, hD⟩
    have he' : D.index = p ^ e := he
    rw [he']
    exact pow_ne_zero e hp.out.ne_zero
  obtain ⟨H, hH, h⟩ := fr_nhds s hs (p * D.index) (mul_ne_zero hp.out.ne_zero hD0)
  refine ⟨H, hH, fun Z hZ hc hg g hgD => ?_⟩
  by_contra hgZ
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (D : Set Q) ∩ (fun x => g * x) ⁻¹' (Z : Set Q)ᶜ)
    (hD.inter (hc.isOpen_compl.preimage (continuous_const.mul continuous_id)))
    ⟨D.one_mem, by simpa using hgZ⟩
  obtain ⟨e, he⟩ := hU N.toOpenSubgroup
  have : N.toSubgroup.FiniteIndex := ⟨he ▸ pow_ne_zero e hp.out.ne_zero⟩
  let φ : D →* Q ⧸ N.toSubgroup := (QuotientGroup.mk' N.toSubgroup).comp D.subtype
  have hψ := φ.rangeRestrict_surjective
  obtain ⟨M, hAM, hM⟩ := fr_index (G := φ.range) (p := p) (e := e)
    (he ▸ φ.range.card_subgroup_dvd_card) ((Z.subgroupOf D).map φ.rangeRestrict) (by
      intro ht
      obtain ⟨z, hz, hzg⟩ : φ.rangeRestrict ⟨g, hgD⟩ ∈ (Z.subgroupOf D).map φ.rangeRestrict :=
        ht ▸ Subgroup.mem_top _
      have h1 : ((g : Q) : Q ⧸ N.toSubgroup) = ((z : Q) : Q ⧸ N.toSubgroup) :=
        (congrArg Subtype.val hzg).symm
      have h2 := (hN (QuotientGroup.eq.1 h1)).2
      apply h2
      simpa using Subgroup.mem_subgroupOf.1 hz)
  let M' : Subgroup Q := (M.comap φ.rangeRestrict).map D.subtype
  have hi : M'.index = p * D.index := by
    rw [Subgroup.index_map_subtype, Subgroup.index_comap_of_surjective _ hψ, hM]
  have hNM : N.toSubgroup ≤ M' := by
    intro x hx
    refine ⟨⟨x, (hN hx).1⟩, ?_, rfl⟩
    have h1 : φ.rangeRestrict ⟨x, (hN hx).1⟩ = 1 :=
      Subtype.ext ((QuotientGroup.eq_one_iff x).2 hx)
    show φ.rangeRestrict ⟨x, (hN hx).1⟩ ∈ M
    rw [h1]
    exact M.one_mem
  have hHM := h M' (Subgroup.isOpen_mono hNM N.isOpen) hi
  have hDM : D ≤ M' := by
    intro d hd
    obtain ⟨z, hz, hzd⟩ := hg d hd
    have h1 : z ∈ M' := ⟨⟨z, hZ hz⟩, hAM ⟨⟨z, hZ hz⟩, hz, rfl⟩, rfl⟩
    simpa using M'.mul_mem h1 (hHM hzd)
  have hdv := Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) (hi ▸ Subgroup.index_dvd_of_le hDM)
  have h2 := hp.out.two_le
  have h3 := Nat.pos_of_ne_zero hD0
  nlinarith

end ProPGrothendieck.HigherDimensionalSources

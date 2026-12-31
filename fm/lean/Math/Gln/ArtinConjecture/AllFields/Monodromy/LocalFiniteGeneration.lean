import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
namespace ArtinAllFields.LocalFinite
open ArtinSoluble Filter
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G]

theorem exists_char [Finite G] [Nontrivial G] (h : IsPGroup p G) : ∃ f : G →* Multiplicative (ZMod p), Function.Surjective f := by
  obtain ⟨_ | n, hn, e⟩ := h.nontrivial_iff_card.1 ‹_›
  · omega
  obtain ⟨N, hN⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := n) (e ▸ pow_dvd_pow _ n.le_succ)
  have : Nat.card (G ⧸ N) = p := by
    have := N.card_mul_index
    rw [hN, e, pow_succ] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos n) this
  have i : G ⧸ N ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq this (by simp)
  exact ⟨i.toMonoidHom.comp (QuotientGroup.mk' N), i.surjective.comp (QuotientGroup.mk'_surjective N)⟩

theorem dense_of_chars [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (pro : ∀ (U : OpenSubgroup G) (g : G), ∃ n : ℕ, g ^ p ^ n ∈ U) (N : Subgroup G)
    (h : ∀ f : G →ₜ* Multiplicative (ZMod p), (∀ g ∈ N, f g = 1) → ∀ g, f g = 1) : Dense (N : Set G) := by
  suffices N.topologicalClosure = ⊤ from dense_iff_closure_eq.2 (congrArg SetLike.coe this)
  refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨_, Subgroup.isClosed_topologicalClosure _⟩).trans (sInf_eq_top.2 ?_)
  rintro U ⟨hU, hle⟩
  by_contra ne
  have := QuotientGroup.nontrivial_iff.2 ne
  have := U.quotient_finite_of_isOpen hU
  have := QuotientGroup.discreteTopology hU
  obtain ⟨f, hf⟩ := exists_char (p := p) (G := G ⧸ U) fun g =>
    QuotientGroup.induction_on g fun g => (pro ⟨U, hU⟩ g).imp fun _ h => (QuotientGroup.eq_one_iff _).2 h
  obtain ⟨g, hg⟩ := hf.comp (QuotientGroup.mk'_surjective U) (.ofAdd 1)
  have := h ⟨f.comp (QuotientGroup.mk' U), (continuous_of_discreteTopology (f := f)).comp QuotientGroup.continuous_mk⟩
    (fun g hg => (congrArg f ((QuotientGroup.eq_one_iff g).2 (hle (N.le_topologicalClosure hg)))).trans f.map_one) g
  exact one_ne_zero (α := ZMod p) (hg.symm.trans this)

theorem zpFinite_of_chars [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (pro : ∀ (U : OpenSubgroup G) (g : G), ∃ n : ℕ, g ^ p ^ n ∈ U) [Finite (G →ₜ* Multiplicative (ZMod p))] : IsFiniteZpModule p G := by
  have : ∀ f : G →ₜ* Multiplicative (ZMod p), ∃ a, f a = 1 → ∀ g, f g = 1 := fun f => forall_imp_iff_exists_imp.1 id
  choose a ha using this
  exact ⟨hp.out, ‹_›, ‹_›, ‹_›, pro, (Set.finite_range a).toFinset,
    dense_of_chars pro _ fun f h => ha f (h _ (Subgroup.subset_closure (by simp)))⟩

omit hp in
theorem exists_pow_mem {K : Subgroup (𝔾 p)} {S : Set (Place p)} [CompactSpace (Cl K S)] (U : OpenSubgroup (Cl K S)) :
    ∃ n : ℕ, ∀ a, a ^ p ^ n ∈ U := by
  have : ∀ᶠ n in atTop, ∀ b : Cl K S, b ^ p ^ n ∉ (U : Set (Cl K S))ᶜ := by
    refine U.isOpen.isClosed_compl.isCompact.induction_on (p := fun C => ∀ᶠ n : ℕ in atTop, ∀ b : Cl K S, b ^ p ^ n ∉ C)
      (by simp) (fun _ _ h e => e.mono fun _ e b hb => e b (h hb))
      (fun _ _ e e' => (e.and e').mono fun _ e b hb => hb.elim (e.1 b) (e.2 b)) fun a ha => ?_
    obtain ⟨V, hV, n, hn⟩ := Cl.residually_p _ _ a fun e => ha (e ▸ one_mem U)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (V.isClosed.compl_mem_nhds hV), (eventually_ge_atTop n).mono fun k hk b hb => hb ?_⟩
    rw [← pow_sub_mul_pow p hk, pow_mul]; exact hn _
  exact this.exists.imp fun n h a => not_not.1 (h a)

theorem finite_chars (K : LimitField p) (w : Place p) : Finite (↥(w.D ⊓ K.toSubgroup) →ₜ* Multiplicative (ZMod p)) := by
  classical
  obtain ⟨ρ', d⟩ := Dual.exists_dual (K := K) (ρ := Representation.trivial ℤ K.toSubgroup (ZMod p)) (n := 1)
    ⟨inferInstance, fun _ => ⟨default, fun _ _ => rfl⟩, 1, by simp⟩ (by simp)
  have := d.right.finite
  have fin := Nat.finite_of_card_ne_zero ((Dual.card_Z1_local_euler_characteristic d w).trans_ne (mul_pos (pow_pos Nat.card_pos _) Nat.card_pos).ne')
  let e (f : ↥(w.D ⊓ K.toSubgroup) →ₜ* Multiplicative (ZMod p)) (g : K.toSubgroup) : ZMod p :=
    if h : ↑g ∈ w.D then (f ⟨g, h, g.2⟩).toAdd else 0
  have e1 : ∀ f (g : K.toSubgroup) (h : ↑g ∈ w.D), e f g = (f ⟨g, h, g.2⟩).toAdd := fun f g h => dif_pos h
  have e2 : ∀ f (a b : K.toSubgroup), ↑a ∈ w.D → ↑b ∈ w.D → e f (a * b) = e f a + e f b := fun f a b ha hb => by
    rw [e1 f a ha, e1 f b hb, e1 f (a * b) (mul_mem ha hb)]
    exact map_mul f ⟨a, ha, a.2⟩ ⟨b, hb, b.2⟩
  refine @Finite.of_injective _ _ fin (fun f => ⟨e f, ⟨?_, e2 f⟩, fun g h => dif_neg h⟩) fun f f' h => ?_
  · obtain ⟨O, hO, h⟩ := isOpen_induced_iff.1 ((isOpen_discrete {1}).preimage (map_continuous f))
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO (h.ge (map_one f))
    refine ⟨U, fun a u ha hu hu' => ?_⟩
    rw [e2 f a u ha hu, e1 f u hu, add_eq_left]
    exact (Set.ext_iff.1 h ⟨u, hu, u.2⟩).1 (hU hu')
  · exact ContinuousMonoidHom.ext fun g =>
      (e1 f ⟨g, g.2.2⟩ g.2.1).symm.trans ((congrFun (congrArg Subtype.val h) _).trans (e1 f' ⟨g, g.2.2⟩ g.2.1))

theorem zpFinite (K : LimitField p) (w : Place p) (S : Set (Place p)) : IsFiniteZpModule p (Cl (w.D ⊓ K.toSubgroup) S) := by
  have : CompactSpace ↥(w.D ⊓ K.toSubgroup) := isCompact_iff_compactSpace.1 (w.isClosed_D.inter K.isClosed).isCompact
  have : CompactSpace (Cl (w.D ⊓ K.toSubgroup) S) := (toCl_surjective _ S).compactSpace (map_continuous _)
  have := finite_chars K w
  have : Finite (Cl (w.D ⊓ K.toSubgroup) S →ₜ* Multiplicative (ZMod p)) := .of_injective (fun f => f.comp (toCl _ S))
    fun f f' h => ContinuousMonoidHom.ext ((toCl_surjective _ S).forall.2 fun g => DFunLike.congr_fun h g)
  exact zpFinite_of_chars fun U g => (exists_pow_mem U).imp fun _ h => h g
end ArtinAllFields.LocalFinite

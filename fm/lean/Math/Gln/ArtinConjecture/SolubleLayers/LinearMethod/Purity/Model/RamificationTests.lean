import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Lemmas
namespace ArtinSoluble.L.Purity₂.Mod.RamificationTests
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G]

theorem exists_char {n} (card : Nat.card G = p ^ n) {H : Subgroup G} (ne : H ≠ ⊤) :
    ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ ∧ H ≤ χ.ker := by
  have := Nat.finite_of_card_ne_zero (card.trans_ne (NeZero.ne _))
  obtain ⟨k, le, e⟩ := (Nat.dvd_prime_pow hp.1).1 (card ▸ H.card_subgroup_dvd_card)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (le.lt_of_ne fun h => ne (H.eq_top_of_card_eq (by rw [e, h, card])))
  obtain ⟨M, c, le⟩ := Sylow.exists_subgroup_card_pow_prime_le p (m := k + d) ⟨p, card⟩ H e (by omega)
  have i : M.index = p := mul_left_cancel₀ (NeZero.ne (p ^ (k + d))) (by rw [← pow_succ, ← card, ← c, M.card_mul_index])
  have := M.normal_of_index_eq_minFac_card (by rw [i, card, hp.1.pow_minFac (by omega)])
  have e : G ⧸ M ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq i (by simp)
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), e.surjective.comp QuotientGroup.mk_surjective, fun g h => by simpa using le h⟩

theorem of_two [TopologicalSpace G] [IsTopologicalGroup G] (J : Subgroup G) (φ τ : G)
    (gen : ∀ H : Subgroup G, IsOpen (H : Set G) → J ≤ H → φ ∈ H → τ ∈ H → ∀ g, g ∈ H) :
    ∃ ρ : Fin p × Fin p → G →* Multiplicative (ZMod p), ∀ (N : Subgroup G) n, N.Normal → IsOpen (N : Set G) → N.index = p ^ n →
      (∀ i g, ∃ x ∈ N, ρ i x = ρ i g) → ∀ g, ∃ j ∈ J, j * g ∈ N := by
  have e : Multiplicative (ZMod p) ≃ Fin p := Fintype.equivFinOfCardEq (by simp)
  let P (i : Fin p × Fin p) (χ : G →* Multiplicative (ZMod p)) := IsOpen (χ.ker : Set G) ∧ J ≤ χ.ker ∧ e (χ φ) = i.1 ∧ e (χ τ) = i.2
  obtain ⟨ρ, hρ⟩ : ∃ ρ : _ → _, ∀ i χ, P i χ → P i (ρ i) := ⟨fun i => Classical.epsilon (P i), fun i χ h => Classical.epsilon_spec ⟨χ, h⟩⟩
  refine ⟨ρ, fun N n _ o card test g => ?_⟩
  suffices J.map (QuotientGroup.mk' N) = ⊤ from (this.ge (Subgroup.mem_top (g : G ⧸ N)⁻¹)).imp fun j k =>
    ⟨k.1, (QuotientGroup.eq_one_iff _).1 (mul_eq_one_iff_eq_inv.2 k.2)⟩
  by_contra ne
  obtain ⟨χ, s, a, b⟩ : ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ ∧ J ≤ χ.ker ∧ N ≤ χ.ker :=
    let ⟨χ, s, k⟩ := exists_char card ne
    ⟨χ.comp (QuotientGroup.mk' N), s.comp QuotientGroup.mk_surjective, fun g h => k ⟨g, h, rfl⟩, fun g h => by simp [(QuotientGroup.eq_one_iff g).2 h]⟩
  obtain ⟨o', a', c, d⟩ := hρ (e (χ φ), e (χ τ)) χ ⟨Subgroup.isOpen_mono b o, a, rfl, rfl⟩
  specialize test (e (χ φ), e (χ τ))
  generalize ρ _ = ψ at o' a' c d test
  obtain rfl : ψ = χ := MonoidHom.ext <| gen (ψ.eqLocus χ)
    (Subgroup.isOpen_mono (H₁ := ψ.ker ⊓ N) (fun g h => Eq.trans h.1 (b h.2).symm) (o'.inter o))
    (fun g h => Eq.trans (a' h) (a h).symm) (e.injective c) (e.injective d)
  obtain ⟨g, h⟩ := s (.ofAdd 1)
  obtain ⟨x, m, k⟩ := test g
  exact one_ne_zero (α := ZMod p) ((k.trans h).symm.trans (b m))

theorem exists_homs_detecting_total_ramification {k : Type} [Field k] {L : LimitField p} (ϰ : L.toSubgroup →* kˣ) (fin : (Set.range ϰ).Finite) (w : Place p) :
    ∃ ρ : Fin p × Fin p → 𝔾 p → ZMod p, (∀ i, ∀ a ∈ w.D ⊓ L, ∀ b ∈ w.D ⊓ L, ρ i (a * b) = ρ i a + ρ i b) ∧
      ∀ N : Subgroup (𝔾 p), IsOpen (N : Set (𝔾 p)) → Galois N L → (∃ n, N.relIndex L = p ^ n) →
        (∀ i, ∀ g ∈ w.D ⊓ L, ∃ x ∈ w.D, x ∈ N ∧ ρ i x = ρ i g) →
        ∀ u ∈ orb L.toSubgroup w, ∀ g ∈ u.D, g ∈ L → ∃ j, j.1 ∈ u.I ∧ ϰ j = 1 ∧ j * g ∈ N := by
  let D := w.D ⊓ L.toSubgroup
  let χ : D →* kˣ := ϰ.comp (Subgroup.inclusion inf_le_right)
  let I := w.I.subgroupOf D
  have : Finite (I.map χ) := fin.subset (t := I.map χ) fun _ ⟨_, _, e⟩ => ⟨_, e⟩
  have : CompactSpace D := isCompact_iff_compactSpace.1 (w.isClosed_D.inter L.isClosed).isCompact
  obtain ⟨⟨_, τ, τI, rfl⟩, hτ⟩ := IsCyclic.exists_generator (α := I.map χ)
  obtain ⟨φ, hφ⟩ := w.exists_isFrob L
  obtain ⟨ρ, hρ⟩ := of_two (p := p) (I ⊓ χ.ker) ⟨φ, hφ.mem_D, hφ.1⟩ τ fun H o le a b g => by
    refine (Subgroup.mem_map_iff_mem D.subtype_injective).1 (hφ.D_le (H := H.map D.subtype)
      ((H.isClosed_of_isOpen o).isCompact.image continuous_subtype_val).isClosed (fun x h => ?_) ⟨_, a, rfl⟩ g.2)
    lift x to D using ⟨w.I_le_D h.1, h.2⟩
    obtain ⟨n, e⟩ := hτ ⟨_, x, h.1, rfl⟩
    have e : χ τ ^ n = χ x := congrArg Subtype.val e
    exact ⟨x, by simpa using mul_mem (le ⟨I.div_mem (x := x) h.1 (I.zpow_mem τI n), by simp [e]⟩) (zpow_mem b n), rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : _ → 𝔾 p → ZMod p, ∀ i g h, r i g = (ρ i ⟨g, h⟩).toAdd :=
    open Classical in ⟨fun i g => if h : g ∈ D then (ρ i ⟨g, h⟩).toAdd else 0, fun _ _ h => dif_pos h⟩
  refine ⟨r, fun i a x b y => by rw [hr i a x, hr i b y, hr i _ (mul_mem x y), ← toAdd_mul, ← map_mul]; rfl, ?_⟩
  rintro N o gal ⟨n, card⟩ test _ ⟨l, hl, rfl⟩ g d m
  have : (N.subgroupOf L).Normal := ⟨fun x h g => gal.2 g g.2 x h⟩
  have dv := (N.subgroupOf L).relIndex_dvd_index_of_normal (D.subgroupOf L)
  rw [Subgroup.relIndex_subgroupOf inf_le_right] at dv
  obtain ⟨n, -, e⟩ := (Nat.dvd_prime_pow hp.1).1 (dv.trans card.dvd)
  obtain ⟨j, a, b⟩ := hρ (N.subgroupOf D) n ⟨fun x h g => gal.2 g g.2.2 x h⟩ (o.preimage continuous_subtype_val) e
    (fun i g => let ⟨x, a, b, e⟩ := test i g g.2; ⟨⟨x, a, gal.1 b⟩, b, (hr ..).symm.trans (e.trans (hr i g g.2))⟩)
    ⟨_, Place.mem_D_smul.1 d, L.toSubgroup.mul_mem (mul_mem (inv_mem hl) m) hl⟩
  exact ⟨⟨l, hl⟩ * ⟨j, j.2.2⟩ * ⟨l, hl⟩⁻¹, Place.conj_mem_I_smul.2 a.1, by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact a.2,
    by simpa [mul_assoc] using gal.2 l hl _ b⟩

end ArtinSoluble.L.Purity₂.Mod.RamificationTests

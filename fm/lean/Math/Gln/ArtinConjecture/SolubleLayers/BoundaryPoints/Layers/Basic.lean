import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData

noncomputable section
namespace ArtinSoluble.D.LayerAuxiliary
open PadicHodge (Qp)
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p} (L : D.TotallyRealLayer) {L' : D.TotallyRealLayer} {g : 𝔾 p}

theorem pow_mem : L.F ≤ D.F ∧ ∃ n : ℕ, ∀ g ∈ D.F, g ^ p ^ n ∈ L.F := by
  obtain ⟨F, h⟩ := L
  dsimp only
  induction h with
  | refl => exact ⟨le_rfl, 0, by simp⟩
  | @tail F F' _ s ih =>
    obtain ⟨l, n, hn⟩ := ih
    have : (F'.toSubgroup.subgroupOf F).Normal := ⟨fun x hx g => s.galois.conj_mem g g.2 x hx⟩
    refine ⟨le_trans s.galois.le l, n + 1, fun g hg => ?_⟩
    have := (F'.toSubgroup.subgroupOf F).pow_index_mem ⟨_, hn g hg⟩
    rw [show Subgroup.index _ = p from s.degree] at this
    rwa [pow_succ, pow_mul]

theorem mem_K (h : g ∈ D.K) (k : g ∈ D.Ω) : g ∈ L.K := ⟨h, D.Ω_le _ L.reach k⟩

variable (D) in
theorem isConj : IsConj D.K D.g₀ := by
  have f : D.g₀ ∈ D.F := D.Ω_galois.le D.g₀_mem
  refine ⟨fun x => ⟨fun h => by simpa [mul_assoc] using D.conj_mem_K (inv_mem f) h, D.conj_mem_K f⟩,
    fun h => ?_, D.g₀_good.1, D.eps_g₀⟩
  have : Fact (2 < p) := ⟨by have := D.seven_le; omega⟩
  exact ZMod.neg_one_ne_one (n := p) (by simpa [D.eps_g₀] using D.eps_K _ h)

theorem eps_eq_one_of_toGQ_eq_one (h : toAbsoluteGalois p g = 1) : eps p g = 1 := by
  rw [eps, ContinuousMonoidHom.comp_toFun, h, map_one]

omit hp in
theorem exists_field {K : LimitField p} (U : Subgroup K.toSubgroup) (h : IsOpen (U : Set K.toSubgroup)) :
    ∃ M : LimitField p, ∀ g : K.toSubgroup, ↑g ∈ M ↔ g ∈ U :=
  ⟨⟨U.map (Subgroup.subtype _), K.isOpen.isOpenMap_subtype_val _ h⟩, fun _ => Subtype.val_injective.mem_set_image⟩

theorem toΓ_eq_one {g : D.GK} (h : toAbsoluteGalois p g = 1) : D.toΓ g = 1 := by
  suffices toCl D.K.toSubgroup (pPlaces p) g = 1 by rw [← D.clToΓ_toCl subset_rfl, this, map_one]
  by_contra ne
  obtain ⟨U, u, -⟩ := Cl.residually_p _ _ _ ne
  obtain ⟨M, hM⟩ := exists_field (K := D.K) (U.toSubgroup.comap (toCl _ (pPlaces p)).toMonoidHom)
    (U.isOpen.preimage (toCl _ _).continuous)
  refine u ((hM g).1 (isFixedField_of_unramOutside D.K_fixed (isLevel_pPlaces _).1 (fun w h => ⟨p, h⟩) (L := M)
    (fun w hw x hx => (hM ⟨x, hx.2⟩).2 ?_) _ h))
  change toCl _ _ _ ∈ U
  rw [toCl_inertia hw hx.1]; exact one_mem _

variable {L}

theorem exists_gal (h : L.Abelian L') : ∃ (Δ : Type) (_ : CommGroup Δ) (_ : Fintype Δ) (π : L.G →* Δ),
    Function.Surjective π ∧ (∀ g, π g = 1 ↔ ↑g ∈ L'.K) ∧ Nat.card Δ = L'.K.toSubgroup.relIndex L.K := by
  let N := L'.K.toSubgroup.subgroupOf L.K
  have : N.Normal := ⟨fun x hx g => by
    have := mul_mem (h.comm g g.2 x x.2) (show ↑x ∈ L'.K from hx)
    rwa [inv_mul_cancel_right] at this⟩
  exact ⟨L.G ⧸ N, { (inferInstance : Group (L.G ⧸ N)) with
      mul_comm := QuotientGroup.forall_mk.2 fun a => QuotientGroup.forall_mk.2 fun b =>
        commutatorElement_eq_one_iff_mul_comm.1 ((QuotientGroup.eq_one_iff (a * b * a⁻¹ * b⁻¹)).2 (h.comm a a.2 b b.2)) },
    .ofFinite _, QuotientGroup.mk' N, QuotientGroup.mk'_surjective N, QuotientGroup.eq_one_iff, rfl⟩

theorem ncard (h : L.Abelian L') : (L.chars L').ncard = L'.K.toSubgroup.relIndex L.K := by
  obtain ⟨Δ, _, _, π, o, k, c⟩ := exists_gal h
  have : L.chars L' = Set.range fun η : Δ →* (Qp p)ˣ => η.comp π := by
    refine Set.ext fun η => ⟨fun e => ⟨π.liftOfSurjective o ⟨η, fun g hg => e g ((k g).1 hg)⟩,
      MonoidHom.liftOfRightInverse_comp ..⟩, ?_⟩
    rintro ⟨η, rfl⟩ g hg; simp [(k g).2 hg]
  rw [this, Set.ncard_range_of_injective fun _ _ => (MonoidHom.cancel_right o).1, ← c]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Δ (Qp p)

variable (L L') in
theorem relIndex_ne : L'.K.toSubgroup.relIndex L.K ≠ 0 :=
  Subgroup.FiniteIndex.index_ne_zero (H := L'.K.toSubgroup.subgroupOf L.K)

theorem finite (h : L.Abelian L') : (L.chars L').Finite := Set.finite_of_ncard_ne_zero (ncard h ▸ relIndex_ne L L')

variable (L) in
theorem exists_ker {A : Type} [CommGroup A] [IsCyclic A] (n : ℕ) (χ : 𝔾 p →* A) (o : IsOpen (χ.ker : Set (𝔾 p)))
    (f : IsFixedField χ.ker) (h : ∀ g, χ g ^ p ^ n = 1) : ∃ L' : D.TotallyRealLayer, ∀ g, g ∈ L'.F ↔ g ∈ L.F ∧ χ g = 1 := by
  induction n generalizing χ with
  | zero => exact ⟨L, fun g => (and_iff_left (by simpa using h g)).symm⟩
  | succ n ih =>
    have le : χ.ker ≤ (χ ^ p).ker := fun g (e : χ g = 1) => by simp [e]
    obtain ⟨M, hM⟩ := ih (χ ^ p) (Subgroup.isOpen_mono le o) (fun g e => le (f g e))
      fun g => by rw [MonoidHom.pow_apply, ← pow_mul, ← pow_succ', h]
    refine ⟨⟨M.F ⊓ ⟨χ.ker, o⟩, ?_⟩, fun g => ⟨fun e => ⟨((hM g).1 e.1).1, e.2⟩, fun e => ⟨(hM g).2 ⟨e.1, le e.2⟩, e.2⟩⟩⟩
    have : χ.ker.relIndex M.F ∣ p := by
      rw [Subgroup.relIndex_ker, ← IsCyclic.exponent_eq_card]
      refine Monoid.exponent_dvd_of_forall_pow_eq_one ?_
      rintro ⟨_, g, hg, rfl⟩
      exact Subtype.ext ((hM g).1 hg).2
    rcases (Nat.dvd_prime hp.out).1 this with e | e
    · rw [inf_of_le_left (a := M.F) (b := ⟨χ.ker, o⟩) (Subgroup.relIndex_eq_one.1 e)]; exact M.reach
    · exact M.reach.tail ⟨⟨fun _ h => h.1, fun g hg x hx => ⟨M.F.mul_mem (M.F.mul_mem hg hx.1) (inv_mem hg),
        χ.normal_ker.conj_mem x hx.2 g⟩⟩, (Subgroup.inf_relIndex_left _ _).trans e,
        fun g e => ⟨D.Ω_le _ M.reach (D.Ω_fixed g e), f g e⟩⟩

open Polynomial in
theorem prod_roots {K X : Type} [Field K] [IsAlgClosed K] [CharZero K] [DecidableEq X] (s : Finset X) (f : X → K)
    (i : Set.InjOn f s) (h : ∀ x ∈ s, f x ^ s.card = 1) {o} (ho : o ∈ s) (e : f o = 1) :
    ∏ x ∈ s.erase o, (1 - f x) = s.card := by
  classical
  have n := Finset.card_pos.2 ⟨o, ho⟩
  have : NeZero s.card := ⟨n.ne'⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K s.card
  have k := X_pow_sub_one_eq_prod n z
  rw [← Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun x hx => (mem_nthRootsFinset n _).2 (h x hx))
    (by rw [z.card_nthRootsFinset, Finset.card_image_of_injOn i]), Finset.prod_image i,
    ← Finset.prod_erase_mul _ _ ho, ← geom_sum_mul, e] at k
  simpa [eval_prod] using (congrArg (eval 1) (mul_right_cancel₀ (X_sub_C_ne_zero (1 : K)) k)).symm

variable (L) in
theorem exists_cyc (m : ℕ) : ∃ L', L.Abelian L' ∧ (∀ g, g ∈ L'.K ↔ g ∈ L.K ∧ (p : ℤ_[p]) ^ m ∣ eps p g - 1) ∧
    UnramOutside L.K L'.K (pPlaces p) ∧
    ∃ γ : L.G, ∏ᶠ η ∈ L.chars L' \ {1}, (1 - (η γ : Qp p) ^ 2) = (L'.K.toSubgroup.relIndex L.K : Qp p) := by
  classical
  have := ZMod.isCyclic_units_of_prime_pow p hp.out D.p_ne_two m
  obtain ⟨ψ, o, hψ⟩ : ∃ ψ : 𝔾 p →* (ZMod (p ^ m))ˣ, IsOpen (ψ.ker : Set (𝔾 p)) ∧
      ∀ g, ψ g = 1 ↔ (p : ℤ_[p]) ^ m ∣ eps p g - 1 := by
    refine ⟨(Units.map (PadicInt.toZModPow m).toMonoidHom).comp (eps p).toMonoidHom, ?_, fun g => ?_⟩
    · convert ((Qb.isLocallyConstant_toZModPow (p := p) m).comp_continuous
        (Units.continuous_val.comp (eps p).continuous)).isOpen_fiber 1
      exact Set.ext fun _ => Units.ext_iff
    · rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_one]
      exact Units.ext_iff
  have pw : ∀ g ∈ D.K, ψ g ^ p ^ m = 1 := fun g hg => by
    have : (p : ℤ_[p]) ∣ eps p g - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
      simp [D.eps_K g hg]
    rw [← map_pow, hψ]
    simpa using (pow_dvd_pow _ m.le_succ).trans (dvd_sub_pow_of_dvd_sub this m)
  have le : ψ.ker ≤ (ψ ^ (p - 1)).ker := fun g (e : ψ g = 1) => by simp [e]
  obtain ⟨M, hM⟩ := exists_ker L m (ψ ^ (p - 1)) (Subgroup.isOpen_mono le o)
    (fun g e => le ((hψ g).2 (by simp [eps_eq_one_of_toGQ_eq_one e]))) fun g => by
      obtain ⟨c, hc⟩ := Nat.totient_dvd_of_dvd (pow_dvd_pow p (Nat.le_add_right m 1))
      rw [MonoidHom.pow_apply, ← pow_mul', ← Nat.totient_prime_pow_succ hp.out, hc, pow_mul, ZMod.pow_totient, one_pow]
  have mem : ∀ g, g ∈ M.K ↔ g ∈ L.K ∧ ψ g = 1 := fun g =>
    ⟨fun e => ⟨⟨e.1, ((hM g).1 e.2).1⟩, (pow_eq_one_iff_of_coprime
      (((Nat.coprime_self_sub_left hp.out.one_le).2 (Nat.coprime_one_left p)).pow_right m)).1 ⟨((hM g).1 e.2).2, pw g e.1⟩⟩,
      fun e => ⟨e.1.1, (hM g).2 ⟨e.1.2, le e.2⟩⟩⟩
  have ab : L.Abelian M := ⟨fun g e => ((hM g).1 e).1, fun a ha b hb =>
    (mem _).2 ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb), by simp⟩⟩
  refine ⟨M, ab, fun g => by rw [mem, hψ],
    fun w hw g hg => (mem g).2 ⟨hg.2, (hψ g).2 (by simp [Place.eps_eq_one_of_mem_I hw hg.1])⟩, ?_⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : L.G, ∀ g : L.G, ∃ k : ℤ, ↑((γ ^ 2) ^ k * g⁻¹) ∈ M.K := by
    obtain ⟨⟨_, δ, hδ, rfl⟩, gen⟩ := IsCyclic.exists_generator (α := L.K.toSubgroup.map ψ)
    obtain ⟨c, hc⟩ := D.p_odd.pow (n := m)
    refine ⟨⟨δ, hδ⟩ ^ (c + 1), fun g => (gen ⟨_, g, g.2, rfl⟩).imp fun k e => (mem _).2 ⟨Subtype.prop _, ?_⟩⟩
    have e : ψ δ ^ k = ψ g := congrArg Subtype.val e
    rw [← pow_mul, show (c + 1) * 2 = p ^ m + 1 by omega]
    simp [pow_succ, pw δ hδ.1, e]
  obtain ⟨s, hs⟩ := (finite ab).exists_finset_coe
  have c := ncard ab
  rw [← hs, Set.ncard_coe_finset] at c
  refine ⟨γ, ?_⟩
  rw [← hs, ← Finset.coe_erase, finprod_mem_coe_finset, ← c]
  refine prod_roots s _ (fun a ha b hb e => MonoidHom.ext fun g => ?_) (fun a ha => ?_) (hs.ge fun _ _ => rfl) (by simp)
  · obtain ⟨k, hk⟩ := hγ g
    have e : a γ ^ 2 = b γ ^ 2 := Units.ext e
    simpa [e] using (hs.le ha _ hk).trans (hs.le hb _ hk).symm
  · obtain ⟨Δ, _, _, π, -, k, d⟩ := exists_gal ab
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← a.map_pow, ← a.map_pow]
    exact congrArg Units.val
      (hs.le ha ((γ ^ 2) ^ s.card) ((k _).1 (by rw [map_pow, c, ← d, pow_card_eq_one'])))

end ArtinSoluble.D.LayerAuxiliary

import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.QuadraticGenerator
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.HomomorphismsFromLimitFields
noncomputable section
open scoped Classical
open ArtinSoluble NumberField Function Filter
open ArtinSoluble.C.Zeta (pl grp place_eq_iff_exists_smul)
namespace ArtinAllFields.StageFunctoriality
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ Qb) [NumberField K] (u : QPlace)

theorem mem_grp_adjoin (T : Set Qb) (g : GQ) : g ∈ (IntermediateField.adjoin ℚ T).fixingSubgroup ↔ ∀ x ∈ T, g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).trans (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ g)

theorem place_mem_wild_iff : pl K u ∈ Cx.wild p K ↔ u.char = p := by
  show algebraMap (𝓞 K) AlgebraicIntegers₃ p ∈ u.ideal ↔ _
  rw [map_natCast, u.natCast_mem_iff, Nat.prime_dvd_prime_iff_eq u.char_prime hp.out]

theorem exists_f : ∃ f, 0 < f ∧ GaloisComparison.qq K u.ideal = GaloisComparison.qq ⊥ u.ideal ^ f ∧ Ideal.absNorm (pl K u).asIdeal = u.char ^ f :=
  (WeilDeligneTheory.exists_residueCard_eq_pow₃ (bot_le (a := K)) u.ideal).imp fun f h => ⟨h.1, h.2, h.2.trans (congrArg (· ^ f) (FrobeniusInertiaGalois₂.card_bot u.char_prime u.isMaximal u.char_mem))⟩

theorem valuation_char : (pl K u).valuation K u.char = WithZero.exp (-(WeilDeligneTheory.LocalInertiaGroup K u.ideal).relIndex (WeilDeligneTheory.LocalInertiaGroup ⊥ u.ideal) : ℤ) := by
  have : (pl K u).asIdeal.LiesOver (.span {(u.char : 𝓞 ℚ)}) := ⟨Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    show _ ↔ algebraMap (𝓞 K) AlgebraicIntegers₃ (algebraMap _ _ _) ∈ u.ideal
    rw [Ideal.mem_span_singleton, ← map_natCast Rat.ringOfIntegersEquiv.symm, map_dvd_iff, eq_intCast, map_intCast, map_intCast,
      ← Ideal.Quotient.eq_zero_iff_mem, map_intCast]
    exact (CharP.intCast_eq_zero_iff (AlgebraicIntegers₃ ⧸ u.ideal) (ringChar _) n).symm⟩
  have n := u.char_prime.ne_zero
  have e := (WeilDeligneTheory.ram_eq ℚ K u.ideal).symm.trans
    (Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (.span {(u.char : 𝓞 ℚ)}) (pl K u).asIdeal (by simpa [Ideal.map_span]))
  rw [Ideal.map_span, Set.image_singleton, map_natCast, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, inf_eq_left.2 fun g _ => g.commutes] at e
  rw [← map_natCast (algebraMap (𝓞 K) K), (pl K u).valuation_of_algebraMap, (pl K u).intValuation_eq_exp_neg_multiplicity (mod_cast n), ← e,
    show WeilDeligneTheory.LocalInertiaGroup ⊥ u.ideal = _ from inf_eq_left.2 fun g _ => FrobeniusInertiaGalois₂.Gal_bot g, WeilDeligneTheory.LocalInertiaGroup, Subgroup.inf_relIndex_left]

theorem localDegree_place : Cx.locDeg p (pl K u) = if u.char = p then (grp K).relIndex u.D else 0 := by
  split_ifs with h; swap
  · simp [Cx.locDeg, Cx.Lc.valuation_tame (mt (place_mem_wild_iff K u).1 h)]
  subst h
  obtain ⟨f, f0, a, b⟩ := exists_f K u
  let x := WeilDeligneTheory.ptP ⊥ inferInstance u.ideal u.isMaximal
  rw [Cx.locDeg, b, padicValNat.prime_pow, valuation_char, WithZero.log_exp, neg_neg, Int.toNat_natCast, ← WeilDeligneTheory.relIndex_weilGroup_eq_relIndex_inertia_mul bot_le f0 a,
    show WeilDeligneTheory.WW K u.ideal = WeilDeligneTheory.WW ⊥ u.ideal ⊓ grp K from (WeilDeligneTheory.weil.sub x (C.Zeta.ArtinReciprocity.pt K u) ⟨bot_le, rfl⟩).1, Subgroup.inf_relIndex_left]
  exact (WeilDeligneTheory.relIndex_eq_of_mul (fun _ h => u.D_eq.ge (WeilDeligneTheory.weilGroup_le_loc h).1) fun d h => WeilDeligneTheory.weil.dense x K inferInstance d ⟨u.D_eq.le h, FrobeniusInertiaGalois₂.Gal_bot _⟩).symm

theorem eps_frob {g} (h : WeilDeligneTheory.IsDeg K u.ideal g (-1)) (n : u.char ≠ p) : (Cheb.padicCyclotomicCharacter₂ p g : ℤ_[p]) * Ideal.absNorm (pl K u).asIdeal = 1 := by
  obtain ⟨f, -, a, b⟩ := exists_f K u
  obtain ⟨φ, hφ⟩ := u.exists_isFrob
  have : _ ∈ u.I := ((WeilDeligneTheory.isDeg_iff (k := ⊥) (P := u.ideal) (φ := φ⁻¹) (QPlace.isFrob_iff_isFrob_ideal_inv.1 hφ)).1 (WeilDeligneTheory.isDeg_sub bot_le a h)).1
  have : Cheb.padicCyclotomicCharacter₂ p φ ^ f = Cheb.padicCyclotomicCharacter₂ p g := by simpa [inv_mul_eq_one] using Cheb.padicCyclotomicCharacter_inertia n this
  rw [← this, b]; push_cast; rw [← mul_pow, Cheb.padicCyclotomicCharacter_frobenius n hφ, one_pow]

end StageFunctoriality
namespace Fld
open StageFunctoriality
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} (F : Fld E)

theorem eventually_forall {X : ℕ → Type} [∀ m, Nonempty (X m)] {P : ∀ m, X m → Prop} (h : ∀ x : ∀ m, X m, ∀ᶠ m in NatHyperfilter, P m (x m)) : ∀ᶠ m in NatHyperfilter, ∀ x, P m x :=
  (h fun m => Classical.epsilon (¬ P m ·)).mono fun m k x => by_contra fun n => Classical.epsilon_spec (p := (¬ P m ·)) ⟨x, n⟩ k

theorem ofSeq_mem (s) : ofSeq p s ∈ F.K ↔ ∀ᶠ m in NatHyperfilter, s m ∈ (F.field m).fixingSubgroup := by
  have : ∃ T : ℕ → Finset Qb, ∀ s, ofSeq p s ∈ F.K ↔ ∀ᶠ m in NatHyperfilter, ∀ x ∈ T m, s m x = x := by
    obtain ⟨N, l⟩ := (PoitouTate₃.ev_le F.K).exists
    have k (m) : ∃ T : Finset Qb, ∀ g, g ∈ PoitouTate₃.fld F.G (N, m) ↔ ∀ x ∈ T, g x = x := by
      obtain ⟨K, _, e⟩ := GQ.exists_field (PoitouTate₃.isOpen_fld F.G (N, m))
      obtain ⟨T, rfl⟩ := IntermediateField.essFiniteType_iff (K := K).1 inferInstance
      exact ⟨T, e ▸ mem_grp_adjoin T⟩
    choose T k using k
    exact ⟨T, fun s => (PoitouTate₃.seq_mem_fld l s).symm.trans (by simp only [k])⟩
  have e : _ ↔ ∀ᶠ m in NatHyperfilter, ∀ x ∈ F.gens m, s m x = x := Classical.epsilon_spec this s
  simp only [field, mem_grp_adjoin, Set.forall_mem_insert, eventually_and, ← ofSeq_fix (p := p)]
  exact ⟨fun h => ⟨((root_spec E).1 _).1 (F.le h), (fix_root (j := 1) (by rw [pow_one]; exact (HasEnoughRootsOfUnity.exists_primitiveRoot Qb p).choose_spec) _).2
    (by simpa using F.mu _ h), e.1 h⟩, fun h => e.2 h.2.2⟩

theorem _root_.ArtinAllFields.StageFunctoriality.fieldSeq : Z.IsFieldSeq F.K.toSubgroup fun m => grp (F.field m) := F.ofSeq_mem

theorem field_mono {F' : Fld E} (h : F' ≤ F) : ∀ᶠ m in NatHyperfilter, F.field m ≤ F'.field m :=
  ((fieldSeq F).le (fieldSeq F') h).mono fun m k => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (F'.field m)]; exact (IntermediateField.le_iff_le _ _).2 k

theorem field_const {K : IntermediateField ℚ Qb} [FiniteDimensional ℚ K] (h : F.K = .ofField p K) : ∀ᶠ m in NatHyperfilter, F.field m = K :=
  ((fieldSeq F).unique (G₁ := fun _ => K.fixingSubgroup) (by rw [h]; exact Z.toGQ_ofSeq_mem_iff_eventually ⟨_, K.fixingSubgroup_isOpen⟩)).mono fun m k => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, k, InfiniteGalois.fixedField_fixingSubgroup]

theorem deg_st : ∀ᶠ m in NatHyperfilter, Cx.deg (F.StageField m) = F.d :=
  (Z.IsFieldSeq.relIndex (L := ⊤) (G := fun _ => ⊤) (fun s => by simp) (fieldSeq F)).mono fun m k => by
    have := (F.side m).totallyComplex
    have a : Module.finrank ℚ (F.StageField m) = (grp (F.field m)).index := (F.field m).finrank_eq_fixingSubgroup_index
    have b : F.d * _ = F.K.toSubgroup.index := Subgroup.relIndex_mul_index (K := E.E.toSubgroup) F.le
    rw [OpenSubgroup.toSubgroup_top, Subgroup.relIndex_top_right, Subgroup.relIndex_top_right, ← a, ← b, E.index_eq, IsTotallyComplex.finrank] at k
    rw [Cx.deg, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]; omega

theorem _root_.ArtinAllFields.StageFunctoriality.mem_field (x) : (∀ g ∈ F.K, toAbsoluteGalois p g x = x) ↔ ∀ᶠ m in NatHyperfilter, x ∈ F.field m :=
  ⟨fun h => (Z.los_eventually_forall (Q := fun m g => g ∈ grp (F.field m)) (P := fun _ g => g x = x) fun s k => (ofSeq_fix s x).1 (h _ ((F.ofSeq_mem s).2 k))).mono fun m k =>
    (InfiniteGalois.fixedField_fixingSubgroup _).le fun g => k g g.2,
  fun h => LimitField.le_of_ofSeq (L := Cheb.fixed p (MulAction.stabilizer GQ x) ((GQ.isLocallyConstant_apply x).isOpen_fiber x)) fun s k =>
    (ofSeq_fix s x).2 ((h.and ((F.ofSeq_mem s).1 k)).mono fun m k => k.2 ⟨x, k.1⟩)⟩

theorem roots_st : ∀ᶠ m in NatHyperfilter, ∀ j, (∃ ζ : F.StageField m, IsPrimitiveRoot ζ (p ^ j)) ↔ p ^ j ∣ F.q := by
  obtain ⟨n, e, h⟩ := F.q_spec'
  have k (j) := ev_iff (mem_field F (Qb.zeta (p ^ j)))
  simp only [fix_root (Qb.zeta_prim _), h] at k
  filter_upwards [k n, k (n + 1)] with m a b j
  have dn {i j ζ} (h : IsPrimitiveRoot ζ (p ^ j)) (l : i ≤ j) (k : ζ ∈ F.field m) : Qb.zeta (p ^ i) ∈ F.field m := by
    obtain ⟨c, -, e⟩ := h.eq_pow_of_pow_eq_one (((Qb.zeta_prim (p ^ i)).pow_eq_one_iff_dvd _).2 (pow_dvd_pow p l))
    exact e ▸ pow_mem k c
  rw [e, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]
  exact ⟨fun ⟨ζ, h⟩ => not_lt.1 fun l => n.not_succ_le_self (b.1 (dn (h.map_of_injective (F.toAlgebraicClosure m).injective) l ζ.2)), fun l =>
    ⟨⟨_, dn (Qb.zeta_prim _) l (a.2 le_rfl)⟩, .of_map_of_injective (f := F.toAlgebraicClosure m) (Qb.zeta_prim _) (F.toAlgebraicClosure m).injective⟩⟩

variable {F} (v : F.Prime) (S T : F.Lev)

theorem _root_.ArtinAllFields.StageFunctoriality.prime_seq : F.prime (.ofSeq p v.seq) = v :=
  Classical.epsilon_spec ((Z.exists_ofSeq_mem_prime F.K v.place).imp fun _ h => (F.prime_eq_iff.2 h).trans (F.prime_place v))

theorem _root_.ArtinAllFields.StageFunctoriality.exists_smul_seq : ∃ g ∈ F.G, g • v.place = .ofSeq p v.seq := F.prime_eq_iff.1 (by rw [prime_seq, prime_place])

theorem prime_ofSeq (u) : F.prime (.ofSeq p u) = v ↔ ∀ᶠ m in NatHyperfilter, F.under m (u m) = v.st m := by
  conv_lhs => rw [← prime_seq v, eq_comm, F.prime_eq_iff]
  exact ((fieldSeq F).prime u v.seq).trans (eventually_congr (.of_forall fun m => (place_eq_iff_exists_smul (F.field m)).symm))

theorem existsUnique_prime (u : ∀ m, Cx.Pl (F.StageField m)) : ∃! v : F.Prime, ∀ᶠ m in NatHyperfilter, v.st m = u m := by
  choose w h using fun m => (C.Zeta.ArtinReciprocity.place_surjective₂ (F.field m) (u m) : ∃ w, F.under m w = u m)
  obtain rfl : (fun m => F.under m (w m)) = u := funext h
  simp only [eq_comm (a := Prime.st _ _), ← prime_ofSeq, existsUnique_eq']

theorem _root_.ArtinAllFields.StageFunctoriality.st_eq (u v : F.Prime) : u = v ↔ ∀ᶠ m in NatHyperfilter, u.st m = v.st m := by
  conv_lhs => rw [← prime_seq u]
  exact prime_ofSeq v _

theorem Prime.st_spec : ∀ᶠ m in NatHyperfilter, (v.st m ∈ Cx.wild p _ ↔ v.place ∈ pPlaces p) ∧ (v.st m ∈ (F.side m).P ↔ v.place ∈ E.P) ∧
    Cx.locDeg p (v.st m) = if v.place ∈ pPlaces p then v.place.locDeg F.G else 0 := by
  obtain ⟨g, hg, e⟩ := exists_smul_seq v
  obtain ⟨z, hz, P⟩ := mem_P E F.odd
  simp only [← locDeg_smul_of_mem (w := v.place) hg, ← Place.smul_mem_pPlaces (g := g) (w := v.place),
    ← (E.isPrimeSet_P F.le).stable.smul_mem_iff (w := v.place) hg, e]
  filter_upwards [ev_iff (P := Place.ofSeq p v.seq ∈ pPlaces p) Cheb.char_eq_const, ev_iff (P v.seq),
    Z.relIndex_seq (H := F.G) (fun _ => Z.ofSeq_mem_D (v := v.seq)) (fun g h => (exists_ofSeq_of_mem_limSub ((Place.D_ofSeq _).le h) F.K).imp
      fun _ h => ⟨.of_forall h.1, h.2⟩) (fun s _ => fieldSeq F s) (Subgroup.FiniteIndex.index_ne_zero (H := F.G.subgroupOf _))] with m a b c
  refine ⟨(place_mem_wild_iff (F.field m) _).trans a, (and_congr (place_mem_wild_iff (F.field m) _) ?_).trans b, (localDegree_place (F.field m) _).trans (if_congr a c rfl)⟩
  rw [show z = RingOfIntegers.mapRingHom (F.toAlgebraicClosure m) ((F.exists_root m).choose - 1) from
    RingOfIntegers.ext (hz.trans (congrArg (· - 1) (F.exists_root m).choose_spec.1.symm))]
  rfl

theorem Prime.deep_st (h : v.place.IsDeep F.G) (j : ℕ) : ∀ᶠ m in NatHyperfilter, Ideal.absNorm (v.st m).asIdeal ≡ 1 [MOD p ^ j] := by
  obtain ⟨g, hg, e⟩ := exists_smul_seq v
  have h : (Place.ofSeq p v.seq).IsDeep F.G := e ▸ h.smul hg
  have k (m) : ∃ s, WeilDeligneTheory.IsDeg (F.field m) (v.seq m).ideal s (-1) ∧ s ∈ (v.seq m).D ⊓ grp (F.field m) :=
    let ⟨a, b, _⟩ := WeilDeligneTheory.weil.phi (C.Zeta.ArtinReciprocity.pt (F.field m) (v.seq m)); ⟨_, b ▸ WeilDeligneTheory.isDeg_deg a, (C.Zeta.ArtinReciprocity.D_eq _ _).ge (WeilDeligneTheory.weilGroup_le_loc a)⟩
  choose s d k using k
  have e : eps p (ofSeq p s) = 1 := h.2 ⟨Z.ofSeq_mem_D (.of_forall fun m => (k m).1), (F.ofSeq_mem s).2 (.of_forall fun m => (k m).2)⟩
  rw [Cheb.eps_apply, toAbsGaloisRat_ofSeq] at e
  filter_upwards [Cheb.isMoving_iff.1 h.1 p, eventually_apply_ultralimit (π := fun g => PadicInt.toZModPow j (Cheb.padicCyclotomicCharacter₂ p g).1)
    ((Qb.isLocallyConstant_toZModPow j).comp_continuous (Units.continuous_val.comp (Cheb.padicCyclotomicCharacter₂ p).continuous)) s] with m a b
  have := congrArg (PadicInt.toZModPow j) (eps_frob _ _ (d m) a.ne')
  rw [map_mul, b, e, Units.val_one, map_one, one_mul, map_natCast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at this
  exact this

namespace Lev

theorem isLev_st (m) : Cx.IsLev p (S.st m) := ⟨(S.primes.finite_toSet.image _).union (Cx.Lc.finite_wild p _), Set.subset_union_right⟩

theorem st_mono (h : S ≤ T) (m) : S.st m ⊆ T.st m :=
  Set.union_subset_union_left _ (Set.image_mono fun _ k => T.mem_primes.2 (h (S.mem_primes.1 k)))

theorem st_add (w m) : (S.add w).st m = insert ((F.prime w).st m) (S.st m) := by
  rw [st, primes_add, Finset.coe_insert, Set.image_insert_eq, Set.insert_union]; rfl

theorem bijOn_st : ∀ᶠ m in NatHyperfilter, Set.BijOn (·.st m) (S.primes : Set F.Prime) (S.st m) := by
  have : ∀ m, Nonempty (Cx.Pl (F.StageField m)) := fun m => ⟨F.under m (Classical.arbitrary _)⟩
  have : ∀ᶠ m in NatHyperfilter, ∀ u ∈ Cx.wild p (F.StageField m), ∃ v ∈ S.primes, v.st m = u := eventually_forall fun u => Z.los_eventually_imp fun h => by
    obtain ⟨v, e, -⟩ := existsUnique_prime u
    obtain ⟨m, a, b, c, -⟩ := (h.and (e.and v.st_spec)).exists
    exact e.mono fun _ e => ⟨v, S.mem_primes.2 (S.isLevel.pPlaces_subset (c.1 (b ▸ a))), e⟩
  filter_upwards [this, S.primes.eventually_all.2 fun u _ => S.primes.eventually_all.2 fun v _ => ev_iff (st_eq u v)] with m a b
  exact ⟨fun v h => .inl ⟨v, h, rfl⟩, fun u hu v hv => (b u hu v hv).1, fun u h => h.elim id (a u)⟩

theorem mem_st : ∀ᶠ m in NatHyperfilter, v.st m ∈ S.st m ↔ v ∈ S.primes := by
  filter_upwards [S.bijOn_st, S.primes.eventually_all.2 fun u _ => ev_iff (st_eq u v)] with m a b
  exact ⟨fun h => let ⟨u, k, e⟩ := a.surjOn h; (b u k).1 e ▸ k, (a.mapsTo ·)⟩

end ArtinAllFields.Fld.Lev

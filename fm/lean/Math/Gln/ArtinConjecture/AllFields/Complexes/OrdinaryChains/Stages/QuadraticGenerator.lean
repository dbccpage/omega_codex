import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.StageDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
noncomputable section
namespace ArtinAllFields.StageFunctoriality
open ArtinSoluble NumberField Filter Pointwise
open C.Zeta (pl grp place_eq_iff_exists_smul)
variable {p : ℕ} [hp : Fact p.Prime] (E : ImagQuad p)

theorem ev_iff {P : Prop} {Q : ℕ → Prop} (h : P ↔ ∀ᶠ m in NatHyperfilter, Q m) : ∀ᶠ m in NatHyperfilter, Q m ↔ P :=
  (em P).elim (fun a => (h.1 a).mono fun _ b => iff_of_true b a) fun a => (Ultrafilter.eventually_not.2 (mt h.2 a)).mono fun _ b => iff_of_false b a

theorem ofSeq_fix (s) (x : Qb) : toAbsoluteGalois p (ofSeq p s) x = x ↔ ∀ᶠ m in NatHyperfilter, s m x = x :=
  Z.toGQ_ofSeq_mem_iff_eventually ⟨MulAction.stabilizer GQ x, (GQ.isLocallyConstant_apply x).isOpen_fiber x⟩ s

theorem fix_root {j ζ} (h : IsPrimitiveRoot ζ (p ^ j)) (g) : toAbsoluteGalois p g ζ = ζ ↔ (p : ℤ_[p]) ^ j ∣ eps p g - 1 := by
  obtain ⟨a, -, e⟩ := h.eq_pow_of_pow_eq_one (ξ := toAbsoluteGalois p g ζ) (by rw [← map_pow, h.pow_eq_one, map_one])
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, Cheb.eps_apply, Cheb.toZModPow_padicCyclotomicCharacter h e.symm, ← e, map_one,
    ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, h.eq_orderOf, ← (h.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, pow_one]

theorem ofQ_smul (g : GQ) (v) : Place.ofQ p (g • v) = ofAbsGaloisRat p g • Place.ofQ p v := (Place.ofSeq_smul (fun _ => g) fun _ => v).symm
theorem ofQ_wild {v} : Place.ofQ p v ∈ pPlaces p ↔ v.char = p := Cheb.char_eq_const.trans eventually_const
theorem conj_not_mem : complexConjugation p ∉ E.E := by simpa using E.complex 1

theorem exists_base : ∃ v : QPlace, v.char = p ∧ ∀ g : 𝔾 p, g • Place.ofQ p v ∈ E.P ↔ g ∈ E.E := by
  obtain ⟨v, h⟩ : ∃ v, Place.ofQ p v ∈ E.P := by
    obtain ⟨v, h⟩ := QPlace.exists_char_eq hp.out
    by_contra! n
    exact n (Qb.conj • v) (by rw [ofQ_smul]; exact (E.smul_mem_P (conj_not_mem E)).2 ⟨ofQ_wild.2 h, n v⟩)
  exact ⟨v, ofQ_wild.1 (E.P_subset h), fun g => ⟨fun k => by_contra fun n => ((E.smul_mem_P n).1 k).2 h, fun k => (E.isPrimeSet_P le_rfl).stable g k _ h⟩⟩

theorem mem_smul {g : GQ} {v : QPlace} {x : AlgebraicIntegers₃} : x ∈ (g • v).ideal ↔ g⁻¹ • x ∈ v.ideal := Ideal.mem_pointwise_smul_iff_inv_smul_mem

theorem sq_eq {θ : AlgebraicIntegers₃} (c : Qb.conj θ = -(θ : Qb)) (h : ∀ g : GQ, g ((θ : Qb) ^ 2) = (θ : Qb) ^ 2) : ∃ n : ℕ, (θ : Qb) ^ 2 = -n := by
  obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 h
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff (R := ℤ) (x := q).1
    ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ Qb).injective).1 (by rw [e]; exact IsIntegral.pow θ.2 2))
  have e : (θ : Qb) ^ 2 = n := by simpa using e.symm
  have : (Complex.normSq (Qb.toC θ) : ℂ) = -n := by rw [← Complex.mul_conj, ← Qb.toComplex_conj, c, ← map_mul, mul_neg, ← sq, e]; simp
  have : Complex.normSq (Qb.toC θ) = -n := mod_cast this
  obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (a := n) (by simpa using (Complex.normSq_nonneg _).trans_eq this)
  exact ⟨m, by simpa using e⟩

theorem root_spec : (∀ g, g ∈ E.E ↔ toAbsoluteGalois p g (Cx.root E).1 = (Cx.root E).1) ∧
    ∀ v : QPlace, Place.ofQ p v ∈ E.P → ∃ z ∈ v.ideal, z.1 = (Cx.root E).1 - 1 := by
  refine Classical.epsilon_spec (p := fun θ : Cx.Root p => (∀ g, g ∈ E.E ↔ toAbsoluteGalois p g θ.1 = θ.1) ∧
    ∀ v : QPlace, Place.ofQ p v ∈ E.P → ∃ z ∈ v.ideal, z.1 = θ.1 - 1) ?_
  have e := Subgroup.comap_map_eq_self (f := (toAbsoluteGalois p).toMonoidHom) (H := E.E) fun g => E.fixed g
  generalize E.E.toSubgroup.map (toAbsoluteGalois p).toMonoidHom = H at e
  obtain ⟨k, _, (rfl : grp k = H)⟩ := GQ.exists_field (U := H)
    (((toAbsoluteGalois p).continuous.isClosedMap.isQuotientMap (toAbsoluteGalois p).continuous toAbsGaloisRat_surjective).isOpen_preimage.1 (by
      have : IsOpen (E.E.toSubgroup : Set (𝔾 p)) := E.E.isOpen
      rw [← e] at this; exact this))
  have : NumberField k := {}
  have i : (grp k).index = 2 := by rw [← E.index_eq, ← e]; exact (Subgroup.index_comap_of_surjective _ toAbsGaloisRat_surjective).symm
  have e (g) : g ∈ E.E ↔ toAbsoluteGalois p g ∈ grp k := SetLike.ext_iff.1 e.symm g
  obtain ⟨v, ch, hv⟩ := exists_base E
  have hv (g : GQ) : Place.ofQ p (g • v) ∈ E.P ↔ g ∈ grp k := by rw [ofQ_smul, hv, e, toAbsGaloisRat_ofAbsGaloisRat]
  have nc : Qb.conj ∉ grp k := by simpa only [e, complexConjugation, toAbsGaloisRat_ofAbsGaloisRat] using conj_not_mem E
  have cc : Qb.conj * Qb.conj = 1 := by simpa [complexConjugation] using congrArg (toAbsoluteGalois p) complexConjugation_sq₂
  obtain ⟨x, fx, a, b⟩ : ∃ x : AlgebraicIntegers₃, (∀ g ∈ grp k, g • x = x) ∧ x - 1 ∈ v.ideal ∧ x ∈ (Qb.conj • v).ideal := by
    have ne : pl k v ≠ pl k (Qb.conj • v) := fun h => let ⟨g, a, b⟩ := (place_eq_iff_exists_smul k).1 h; nc ((hv _).1 (b ▸ (hv g).2 a))
    obtain ⟨y, a, x, b, h⟩ := Ideal.isCoprime_iff_exists.1 (IsDedekindDomain.HeightOneSpectrum.isCoprime_of_ne _ _ ne)
    have : algebraMap (𝓞 k) AlgebraicIntegers₃ (x - 1) ∈ v.ideal := show x - 1 ∈ (pl k v).asIdeal by simpa [← h] using a
    exact ⟨algebraMap _ _ x, fun g m => RingOfIntegers.ext (m x.1), by simpa using this, b⟩
  rw [mem_smul, inv_eq_of_mul_eq_one_left cc] at b
  obtain ⟨θ, fx, c, a⟩ : ∃ θ : AlgebraicIntegers₃, (∀ g ∈ grp k, g • θ = θ) ∧ Qb.conj • θ = -θ ∧ θ - 1 ∈ v.ideal := by
    refine ⟨x - Qb.conj • x, fun g m => ?_, by rw [smul_sub, smul_smul, cc, one_smul, neg_sub], by rw [sub_right_comm]; exact sub_mem a b⟩
    have := fx _ ((Subgroup.normal_of_index_eq_two i).conj_mem' g m Qb.conj)
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
    rw [smul_sub, this, fx g m]
  have pos (g) (m : g ∈ grp k) : g θ = θ := congrArg Subtype.val (fx g m)
  have neg (g) (m : g ∉ grp k) : g θ = -(θ : Qb) := by
    have := fx _ ((Subgroup.mul_mem_iff_of_index_two i).2 (iff_of_false m nc))
    rw [mul_smul, c, smul_neg, neg_eq_iff_eq_neg] at this
    exact congrArg Subtype.val this
  obtain ⟨n, hn⟩ := sq_eq (neg _ nc) fun g => by by_cases m : g ∈ grp k; exacts [by rw [map_pow, pos g m], by rw [map_pow, neg g m, neg_sq]]
  refine ⟨⟨θ, n, hn, ch ▸ (v.natCast_mem_iff _).1 ?_⟩, fun g => (e g).trans ⟨pos _, fun h => by_contra fun m => ?_⟩, fun u m => ⟨θ - 1, ?_, rfl⟩⟩
  · have : θ ^ 2 = -n := RingOfIntegers.ext (by simpa using hn)
    convert v.ideal.mul_mem_left (-θ - 1) a using 1
    push_cast; linear_combination this
  · obtain rfl : θ = 0 := RingOfIntegers.ext (CharZero.neg_eq_self_iff.1 ((neg _ m).symm.trans h))
    exact v.ideal.one_notMem (by simpa using a)
  · obtain ⟨g, rfl⟩ := QPlace.exists_smul_eq (ch.trans (ofQ_wild.1 (E.P_subset m)).symm)
    rwa [mem_smul, smul_sub, smul_one, fx _ (inv_mem ((hv g).1 m))]

theorem mem_P (odd : p ≠ 2) : ∃ z : AlgebraicIntegers₃, (z : Qb) = (Cx.root E).1 - 1 ∧ ∀ u, Place.ofSeq p u ∈ E.P ↔ ∀ᶠ m in NatHyperfilter, (u m).char = p ∧ z ∈ (u m).ideal := by
  obtain ⟨v, ch, hv⟩ := exists_base E
  obtain ⟨z, a, (e : (z : Qb) = _)⟩ := (root_spec E).2 v (by simpa using hv 1)
  refine ⟨z, e, fun u => ?_⟩
  by_cases w : ∀ᶠ m in NatHyperfilter, (u m).char = p; swap
  · exact iff_of_false (fun h => w (Cheb.char_eq_const.1 (E.P_subset h))) fun h => w (h.mono fun _ h => h.1)
  obtain ⟨s, h⟩ := (w.mono fun m h => QPlace.exists_smul_eq (ch.trans h.symm)).choice
  rw [← Place.ofSeq_congr h, ← Place.ofSeq_smul s fun _ => v, ← Place.ofQ, hv, ← inv_mem_iff, (root_spec E).1, ← map_inv, ofSeq_fix]
  refine eventually_congr ((w.and h).mono fun m h => ?_)
  rw [and_iff_right h.1, ← h.2, mem_smul, Pi.inv_apply]
  generalize (s m)⁻¹ = g
  have k : ((g • z : AlgebraicIntegers₃) : Qb) = g (Cx.root E).1 - 1 := show g (z : Qb) = _ by rw [e, map_sub, map_one]
  obtain ⟨n, hn, -⟩ := (Cx.root E).2
  refine ⟨fun h => by rwa [show g • z = z from RingOfIntegers.ext (by rw [k, h, e])], fun b =>
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hn]; simp)).resolve_right fun h => odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ?_)⟩
  rw [← ch, ← v.natCast_mem_iff]
  convert neg_mem (add_mem a b) using 1
  exact RingOfIntegers.ext (show ((2 : ℕ) : Qb) = -((z : Qb) + (g • z : AlgebraicIntegers₃)) by rw [k, h, e]; push_cast; ring)

end ArtinAllFields.StageFunctoriality

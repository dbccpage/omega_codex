import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.PlaceTranslation
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Basic
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Ultra
open ArtinSoluble.Z (toGQ_ofSeq_mem_iff_eventually IsFieldSeq)
open scoped Pointwise
open DworkFamily.St (Fld)
namespace ArtinGaloisProofs.PlacewiseTorality
open ArtinGalois.Fam (Base Datum Lies)
open IsDedekindDomain

theorem absNorm_le {F : Fld} [NumberField F] (q : RamanujanSelberg.Pl F) {l : ℕ} (hl : l ≠ 0) (h : (l : 𝓞 F) ∈ q.asIdeal) :
    Ideal.absNorm q.asIdeal ≤ l ^ Module.finrank ℚ F := by
  have hle : Ideal.span {(l : 𝓞 F)} ≤ q.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 h
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  have e : Ideal.absNorm (Ideal.span {(l : 𝓞 F)}) = l ^ Module.finrank ℚ F := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)), Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hl) _) (e ▸ hd)

theorem eps_mod {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] (v : QPlace) {q : RamanujanSelberg.Pl F} (hq : Lies v.ideal q)
    (hv : v.char ≠ p) {m : ℕ} (hN : (Ideal.absNorm q.asIdeal : ZMod (p ^ m)) = 1) {g : GQ} (hD : g ∈ v.D)
    (hF : g ∈ F.fixingSubgroup) : PadicInt.toZModPow m (Cheb.padicCyclotomicCharacter₂ p g : ℤ_[p]) = 1 := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI := q.isMaximal
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ m)
  let Z : AlgebraicIntegers₃ := ⟨z, hz.isIntegral (pow_pos hp.pos m)⟩
  letI := Ideal.Quotient.field v.ideal
  letI := Ideal.Quotient.field q.asIdeal
  let k := 𝓞 F ⧸ q.asIdeal
  haveI : Finite k := Ideal.finiteQuotientOfFreeOfNeBot _ q.ne_bot
  letI : Fintype k := Fintype.ofFinite k
  let N := Ideal.absNorm q.asIdeal
  have cardk : Fintype.card k = N := by
    rw [← Nat.card_eq_fintype_card]; exact (Submodule.cardQuot_apply _).symm.trans (Ideal.absNorm_apply _).symm
  let f : k →+* AlgebraicIntegers₃ ⧸ v.ideal := Ideal.quotientMap v.ideal (algebraMap (𝓞 F) AlgebraicIntegers₃) (le_of_eq hq.2.symm)
  let x : AlgebraicIntegers₃ ⧸ v.ideal := Ideal.Quotient.mk _ Z
  have hZ : IsPrimitiveRoot Z (p ^ m) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap AlgebraicIntegers₃ Qb) hz (FaithfulSMul.algebraMap_injective AlgebraicIntegers₃ Qb)
  haveI : NeZero ((p ^ m : ℕ) : AlgebraicIntegers₃ ⧸ v.ideal) := ⟨by
    rw [← map_natCast (Ideal.Quotient.mk v.ideal), Ne, Ideal.Quotient.eq_zero_iff_mem, QPlace.natCast_mem_iff]
    exact fun d => hv ((Nat.prime_dvd_prime_iff_eq v.char_prime hp).1 (v.char_prime.dvd_of_dvd_pow d))⟩
  have hx : IsPrimitiveRoot x (p ^ m) := by
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic _ (Ideal.Quotient.mk v.ideal)]
    exact Polynomial.IsRoot.map (Polynomial.IsRoot.def.2 ((hZ.isRoot_cyclotomic (pow_pos hp.pos m))))
  have hxN : x ^ N = x := by
    have : ((N : ℕ) : ZMod (p ^ m)) = (1 : ℕ) := by simpa using hN
    conv_rhs => rw [← pow_one x]
    refine (hx.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.2 ?_
    rw [← hx.eq_orderOf]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 this
  have hN1 : 1 < N := NumberField.HeightOneSpectrum.one_lt_absNorm q
  obtain ⟨a, ha⟩ : ∃ a : k, f a = x := by
    by_contra hne
    push_neg at hne
    let S : Finset (AlgebraicIntegers₃ ⧸ v.ideal) := insert x (Finset.univ.image f)
    have hc : S.card = N + 1 := by
      rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_image_of_injective _ f.injective,
        Finset.card_univ, cardk]
    have hd : (Polynomial.X ^ N - Polynomial.X : Polynomial (AlgebraicIntegers₃ ⧸ v.ideal)).natDegree = N :=
      FiniteField.X_pow_card_sub_X_natDegree_eq _ hN1
    have hne0 : (Polynomial.X ^ N - Polynomial.X : Polynomial (AlgebraicIntegers₃ ⧸ v.ideal)) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero _ hN1
    have hs : S.val ⊆ (Polynomial.X ^ N - Polynomial.X : Polynomial (AlgebraicIntegers₃ ⧸ v.ideal)).roots := fun y hy => by
      rw [Polynomial.mem_roots hne0, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero]
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hxN
      · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
        rw [← map_pow, ← cardk, FiniteField.pow_card]
    have := Polynomial.card_le_degree_of_subset_roots hs
    omega
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
  have e1 : Z - algebraMap (𝓞 F) AlgebraicIntegers₃ y ∈ v.ideal := Ideal.Quotient.eq.1 ha.symm
  have e2 : g • algebraMap (𝓞 F) AlgebraicIntegers₃ y = algebraMap (𝓞 F) AlgebraicIntegers₃ y :=
    NumberField.RingOfIntegers.ext (((IntermediateField.mem_fixingSubgroup_iff F g).1 hF) _ (y : F).2)
  have e3 : g • (Z - algebraMap (𝓞 F) AlgebraicIntegers₃ y) ∈ v.ideal := by
    have := Ideal.smul_mem_pointwise_smul g _ _ e1
    rwa [show g • v.ideal = v.ideal from congrArg QPlace.ideal (QPlace.mem_D.1 hD)] at this
  rw [smul_sub, e2] at e3
  have e4 : Ideal.Quotient.mk v.ideal (g • Z) = x := Ideal.Quotient.eq.2 (by simpa using v.ideal.sub_mem e3 e1)
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one (ξ := g z) (by rw [← map_pow, hz.pow_eq_one, map_one])
  have e5 : g • Z = Z ^ i := NumberField.RingOfIntegers.ext hi.symm
  rw [e5, map_pow] at e4
  have h1 : x ^ i = x ^ 1 := by rw [pow_one]; exact e4
  rw [(hx.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hx.eq_orderOf] at h1
  rw [Cheb.toZModPow_padicCyclotomicCharacter hz hi.symm, ← Nat.cast_one]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h1

theorem le_of_seq {p : ℕ} [Fact p.Prime] {L : LimitField p} {G : ℕ → Subgroup GQ} (h : IsFieldSeq L.toSubgroup G)
    (K : Fld) [NumberField K] (hG : ∀ᶠ n in NatHyperfilter, G n ≤ K.fixingSubgroup) :
    L.toSubgroup ≤ (LimitField.ofField p K).toSubgroup := fun a ha => by
  obtain ⟨s, hs⟩ := LimitField.exists_ofSeq (L ⊓ LimitField.ofField p K) a⁻¹
  rw [inv_inv] at hs
  have h1 : ofSeq p s ∈ L.toSubgroup := (mul_mem_cancel_left ha).1 hs.1
  have h2 : ofSeq p s ∈ (LimitField.ofField p K).toSubgroup :=
    (toGQ_ofSeq_mem_iff_eventually ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen⟩ s).2 (((h s).1 h1).and hG |>.mono fun n k => k.2 k.1)
  exact (mul_mem_cancel_right h2).1 hs.2

variable {B : Base} {D : Datum B}

theorem above (hS0p : D.S0p) {L : LimitField B.p} (hL : L.toSubgroup ≤ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D) {w : Place B.p}
    (hw : w ∈ ArtinGalois.Fam.FamilyThroughAnchor.SR D) (hp : w ∉ pPlaces B.p) :
    ∃ (i : Fin D.r) (v : ℕ → QPlace), Place.ofSeq B.p v ∈ w.prime L.toSubgroup ∧
      ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D.q i n) := by
  obtain ⟨g, v, hg, rfl, hv⟩ := hw
  rw [ArtinGaloisProofs.rk5_h.smul_pPlaces] at hp
  rcases hv with ⟨s, hs, hl⟩ | ⟨i, hi⟩
  · exact absurd (ArtinGaloisProofs.rk5_h.ofSeq_pPlaces (.of_forall fun n => ArtinGaloisProofs.rk5_h.p_mem (hl n) ((hS0p s).1 hs))) hp
  obtain ⟨s, hs⟩ := LimitField.exists_ofSeq L g⁻¹
  rw [inv_inv] at hs
  have hs' : ofSeq B.p s ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D := (mul_mem_cancel_left hg).1 (hL hs)
  have hev : ∀ᶠ n in NatHyperfilter, s n ∈ D.K.fixingSubgroup :=
    (toGQ_ofSeq_mem_iff_eventually ⟨D.K.fixingSubgroup, D.K.fixingSubgroup_isOpen⟩ s).1 hs'
  refine ⟨i, fun n => (s n)⁻¹ • v n, ⟨(g * ofSeq B.p s)⁻¹, inv_mem hs, ?_⟩, ?_⟩
  · rw [mul_inv_rev, mul_smul, inv_smul_smul, ← map_inv, Place.ofSeq_smul]
    rfl
  · filter_upwards [hev, hi] with n hn hl
    refine ⟨((s n)⁻¹ • v n).isMaximal, Eq.trans ?_ hl.2⟩
    ext y
    show algebraMap (𝓞 D.F) AlgebraicIntegers₃ y ∈ (s n)⁻¹ • (v n).ideal ↔ algebraMap (𝓞 D.F) AlgebraicIntegers₃ y ∈ (v n).ideal
    rw [Ideal.mem_inv_pointwise_smul_iff]
    rw [show s n • algebraMap (𝓞 D.F) AlgebraicIntegers₃ y = algebraMap (𝓞 D.F) AlgebraicIntegers₃ y from NumberField.RingOfIntegers.ext
      ((IntermediateField.mem_fixingSubgroup_iff D.F (s n)).1 (IntermediateField.fixingSubgroup_antitone D.hFK hn) _ (y : D.F).2)]

theorem deep {L : LimitField B.p} (hL : L.toSubgroup ≤ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D) {i : Fin D.r} {v : ℕ → QPlace}
    (hp : Place.ofSeq B.p v ∉ pPlaces B.p) (h : ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D.q i n)) :
    (Place.ofSeq B.p v).IsDeep L.toSubgroup := by
  have hpn : ∀ᶠ n in NatHyperfilter, (v n).char ≠ B.p := Ultrafilter.eventually_not.2 fun hc =>
    hp ((Place.char_ofSeq v).trans (Germ.coe_eq.2 hc))
  have big : ∀ m : ℕ, ∀ᶠ n : ℕ in NatHyperfilter, m ≤ n := fun m =>
    hyperfilter_le_cofinite (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop m)
  refine ⟨fun ⟨l, hl⟩ => ?_, ?_⟩
  · rw [Place.char_ofSeq, Germ.const, Germ.coe_eq] at hl
    obtain ⟨n, ⟨hn, e⟩, hm⟩ := ((h.and hl).and (big (l ^ Module.finrank ℚ D.F + 1))).exists
    have e' : (v n).char = l := e
    have hmem : (l : 𝓞 D.F) ∈ (D.q i n).asIdeal := by
      rw [← hn.2, Ideal.under_def, Ideal.mem_comap, map_natCast, ← e']
      exact (v n).char_mem
    have hle := absNorm_le _ (e' ▸ (v n).char_prime.ne_zero) hmem
    have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm (D.q i n)
    have hd : B.p ^ n ∣ Ideal.absNorm (D.q i n).asIdeal - 1 :=
      (CharP.cast_eq_zero_iff (ZMod (B.p ^ n)) _ _).1 (by rw [Nat.cast_sub h1.le, D.qnorm i n, Nat.cast_one, sub_self])
    have := Nat.le_of_dvd (by omega) hd
    have : n < B.p ^ n := Nat.lt_pow_self B.fp.out.one_lt
    omega
  · rintro x ⟨hx, hxL⟩
    have hC : IsClosed ((epsKer B.p : Set (𝔾 B.p)) ∪ ((L.toSubgroup : Set (𝔾 B.p)))ᶜ) :=
      (isClosed_singleton.preimage (eps B.p).continuous).union L.isOpen.isClosed_compl
    have hsub := limSub_subset hC (U := fun n => (v n).D) fun s hs => by
      by_cases hsL : ofSeq B.p s ∈ L.toSubgroup
      · refine .inl ?_
        have hF : ∀ᶠ n in NatHyperfilter, s n ∈ D.F.fixingSubgroup :=
          ((toGQ_ofSeq_mem_iff_eventually ⟨D.K.fixingSubgroup, D.K.fixingSubgroup_isOpen⟩ s).1 (hL hsL)).mono
            fun n hn => IntermediateField.fixingSubgroup_antitone D.hFK hn
        show eps B.p (ofSeq B.p s) = 1
        refine Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ?_)
        have hev : ∀ᶠ n in NatHyperfilter, (Cheb.padicCyclotomicCharacter₂ B.p (s n) : ℤ_[B.p]) - 1 ∈
            (Ideal.span {(B.p : ℤ_[B.p]) ^ m}) := by
          filter_upwards [hF, h, hpn, big m] with n b c d e
          have a := hs n
          rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
          refine eps_mod (v n) c d ?_ a b
          have := congrArg (ZMod.castHom (pow_dvd_pow B.p e) (ZMod (B.p ^ m))) (D.qnorm i n)
          simpa only [map_natCast, map_one] using this
        have hlim : Tendsto (fun n => (Cheb.padicCyclotomicCharacter₂ B.p (s n) : ℤ_[B.p]) - 1) NatHyperfilter
            (𝓝 ((eps B.p (ofSeq B.p s) : ℤ_[B.p]) - 1)) := by
          have e : eps B.p (ofSeq B.p s) = Cheb.padicCyclotomicCharacter₂ B.p (ulim s) := by rw [← toAbsGaloisRat_ofSeq (p := B.p)]; rfl
          rw [e]
          exact (((Units.continuous_val.comp (Cheb.padicCyclotomicCharacter₂ B.p).continuous).sub continuous_const).tendsto _).comp (tendsto_ultralimit s)
        have : ((eps B.p (ofSeq B.p s) : ℤ_[B.p]) - 1) ∈ Ideal.span {(B.p : ℤ_[B.p]) ^ m} := by
          rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
          exact le_of_tendsto hlim.norm (hev.mono fun n hn => (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 hn)
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
        simpa using this
      · exact .inr hsL
    exact (hsub ((Place.D_ofSeq v).le hx)).resolve_right (not_not.2 hxL)

end ArtinGaloisProofs.PlacewiseTorality

import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Defs
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Ex.TransportLemmas
open CategoryTheory Sh _root_.ArtinAllFields.Cx Filter Topology InductionComplexes
open ArtinSoluble (NatHyperfilter)
variable {p N M n b : ℕ} [hp : Fact p.Prime] {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

theorem exists_units (K : Type) [Field K] [NumberField K] : ∃ U : Subgroup (Af K)ˣ, IsCompact (U : Set (Af K)ˣ) ∧ IsOpen (U : Set (Af K)ˣ) ∧ ∀ a, a ∈ U ↔ IsSUnit ∅ a := by
  refine ⟨(ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).toSubmonoid.units, Submonoid.units_isCompact ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles, Submonoid.isOpen_units ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂, fun a => ?_⟩
  have e (v) : ArtinSoluble.Z.K.Ad.val v a.val * ArtinSoluble.Z.K.Ad.val v a⁻¹.val = 1 := by rw [← map_mul, a.mul_inv, map_one]
  exact ⟨fun h v _ => eq_one_of_one_le_mul_left (h.1 v) (h.2 v) (e v).ge, fun h => ⟨fun v => (h v id).le, fun v => le_of_eq (by have := e v; rwa [h v id, one_mul] at this)⟩⟩

theorem sub_mem_of_pow {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {𝔮 : Ideal Λ} [pr : 𝔮.IsPrime] (mem : (p : Λ) ∈ 𝔮) {a b : Λ} (ha : IsLocalRing.residue Λ a = 1)
    (hb : IsLocalRing.residue Λ b = 1) (n0 : n ≠ 0) (h : a ^ n - b ^ n ∈ 𝔮) : a - b ∈ 𝔮 := by
  have ch {I : Ideal Λ} [I.IsPrime] (m : (p : Λ) ∈ I) : CharP (Λ ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)
  have := ch mem
  have : CharP (IsLocalRing.ResidueField Λ) p := ch (IsLocalRing.le_maximalIdeal pr.ne_top mem)
  obtain ⟨e, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p hp.out.ne_one
  rw [pow_mul, pow_mul, ← geom_sum₂_mul, Ideal.unit_mul_mem_iff_mem] at h
  · exact Ideal.Quotient.eq.1 (iterateFrobenius_inj _ p e (Ideal.Quotient.eq.2 h))
  · rw [← IsLocalRing.residue_ne_zero_iff_isUnit]; simpa [ha, hb, CharP.cast_eq_zero_iff _ p]

section
variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev}

theorem fin_wild : (wild p D.K).Finite := Lc.finite_wild _ _

variable (S) in
theorem exists_unit {v : F.Prime} (w : Gal.Wild v) {g} (m : g ∈ v.place.I ⊓ F.G) : ∃ a, IsSUnit ∅ a ∧ S.loc v.place g = D.toH S (part {D.pl v 0} a) := by
  obtain ⟨U, cp, -, hU⟩ := exists_units D.K
  obtain ⟨a, u, e⟩ : ∃ a : ℕ → (Af D.K)ˣ, (∀ᶠ m in NatHyperfilter, a m ∈ U) ∧ D.lim S (fun m => part {D.pl v 0} (a m)) = S.loc v.place g := by
    obtain ⟨x, u, e⟩ := (S.image_inertia v.place).le ⟨g, m, rfl⟩
    refine ⟨fun m => FixedFieldPlaces.down F D.fld m (x m), (FixedFieldPlaces.ae_same D).mono fun m s => (hU _).2 ((s.isSUnit_image_iff _ _).1 (by rw [Set.image_empty, s.right]; exact u m)), (FixedFieldPlaces.lim_eq_of D S ?_).trans e⟩
    filter_upwards [FixedFieldPlaces.ae_same D, FixedFieldPlaces.eventually_placeToStage_pl_eq_st D v] with m s l
    rw [s.map_part, s.right, Set.image_singleton, ← (D.stagePlace_wild v m).2.2 w, l]; simp
  obtain ⟨c, u, t : Tendsto a NatHyperfilter _⟩ := cp.ultrafilter_le_nhds' (.map a NatHyperfilter) u
  refine ⟨c, (hU c).1 u, ?_⟩
  have wi := (D.stagePlace_wild v 0).1.2 w
  rw [← e, FixedFieldPlaces.wildPartLimit_apply, ArtinAllFields.Cx.part_part, Set.inter_singleton_of_mem wi, ← div_eq_one, ← map_div]
  refine ArtinSoluble.IsFiniteZpModule.eq_one fun O => ?_
  obtain ⟨k, hk⟩ := ArtinSoluble.IsFiniteZpModule.exists_pow_mem O
  refine ((FixedFieldPlaces.lim_pow D S k _).2 ?_).elim fun h e => (congrArg (· ∈ O) e).mp (hk h)
  filter_upwards [(tendsto_div_nhds_one_iff.2 t).eventually (FixedFieldPlaces.pows_nhds (Set.finite_singleton (D.pl v 0)) (p ^ k))] with m h
  rwa [Pi.div_apply, ← map_div, ArtinAllFields.Cx.part_part, Set.inter_singleton_of_mem ((D.isLev S m).wild wi)]

theorem frequently {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {𝔮 : Ideal Λ} [𝔮.IsPrime] (mem : (p : Λ) ∈ 𝔮) {y : Datum N Λ S} (sm : y.Small) {I J : Finset (Fin N)} {v : F.Prime}
    (w : Gal.Wild v) {g} (m : g ∈ v.place.I ⊓ F.G) (h : ∏ i ∈ I, (y.δ i (S.loc v.place g)).1 - ∏ i ∈ J, (y.δ i (S.loc v.place g)).1 ∉ 𝔮) :
    ∃ᶠ a in 𝓝 1, ∏ i ∈ I, (y.δ i (D.toH S (part {D.pl v 0} a))).1 - ∏ i ∈ J, (y.δ i (D.toH S (part {D.pl v 0} a))).1 ∉ 𝔮 := by
  obtain ⟨a, u, e⟩ := exists_unit D S w m
  have (I : Finset (Fin N)) : ∃ χ : (Af D.K)ˣ →* Λ, ∀ a, ∏ i ∈ I, (y.δ i (D.toH S (part {D.pl v 0} a))).1 = χ a :=
    ⟨∏ i ∈ I, (Units.coeHom _).comp ((y.δ i).comp ((D.toH S).comp (part {D.pl v 0}))), by simp⟩
  choose χ hχ using this
  have one (I) : IsLocalRing.residue Λ (χ I a) = 1 := by rw [← hχ, map_prod]; exact Finset.prod_eq_one fun i _ => Ideal.Quotient.eq.2 (sm.δ i _)
  simp only [e, hχ] at h ⊢
  refine not_eventually.1 fun ev => h ?_
  obtain ⟨U, cp, -, hU⟩ := exists_units D.K
  have : CompactSpace U := isCompact_iff_compactSpace.1 cp
  obtain ⟨n, l, n0⟩ := (((mapClusterPt_one_atTop_pow (⟨a, (hU a).2 u⟩ : U)).frequently ((continuous_subtype_val.tendsto (1 : U)).eventually ev)).and_eventually (eventually_ne_atTop 0)).exists
  exact sub_mem_of_pow mem (one I) (one J) n0 (by simpa using l)

variable {y : Datum N (StageRingProduct R) S} (ok : y.Ok) {Q : Set (Pl D.K)} (le : Q ⊆ wild p _)

include le in
theorem part_ext {G : Type} [CommMonoid G] (f g : (Af D.K)ˣ →* G) {a} (h : ∀ v ∈ Q, f (part {v} a) = g (part {v} a)) : f (part Q a) = g (part Q a) := by
  rw [← FixedFieldPlaces.prod_part a ((fin_wild D).subset le), map_prod, map_prod]; exact Finset.prod_congr rfl (by simpa)

variable (y Q) in
def psT (ix : Fin M → Fin N) : Tower M D.K R := fun i => Sh.one.obj (ps D.X Q fun k => D.stageCharacter₂ y i (ix k))

include ok le

theorem isLocallyConstant_chrs (i k) : IsLocallyConstant (D.stageCharacter₂ y i k ∘ part Q) := by
  simpa only [Function.comp_def, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (le.trans (D.isLev S i.2).wild)] using ((D.isChar ok i).smooth k).comp_continuous (Lc.continuous_part (T := Q))

theorem chrs_part_eq_delta_toH {v} (m : v ∈ Q) (i k a) : (D.stageCharacter₂ y i k (part {v} a)).1 = (y.δ k (D.toH S (part {v} a))).1 i := by
  have := D.stageCharacter_part_wild ok i k (part {v} a)
  rw [ArtinAllFields.Cx.part_part, Set.inter_singleton_of_mem (le m)] at this
  exact congrArg Units.val this

theorem tower_ps (ix : Fin M → Fin N) : IsTower Q (psT D y Q ix) := isTower_one fun i => isMod_ps D.X ((fin_wild D).subset le) (ok.ring _).nil fun k => isLocallyConstant_chrs D ok le i (ix k)

theorem iso_ps {z : Datum N (StageRingProduct R) S} (ok' : z.Ok) (ix : Fin M → Fin N) (B : Sh.Blk N M D.K) (e : B.V = Q)
    (h : ∀ v ∈ Q, ∀ k a, UnipotentRadical₂.wildIdeleCharacter D z (B.idx v k) (part {v} a) = UnipotentRadical₂.wildIdeleCharacter D y (ix k) (part {v} a)) : Nonempty ((D.blkWild z B).obj (psT D y Q ix) ≅ D.ordWild z) := by
  subst e
  exact ⟨Pi.isoMk fun i => (HomologicalComplex.singleMapHomologicalComplex (par D.X (wild p _) (D.stageCharacter₂ z i) B) (.up ℤ) 0).app _ ≪≫
    Sh.one.mapIso (par_ps D.X (fin_wild D) (ok.ring _).nil (isLocallyConstant_chrs D ok' subset_rfl i) le (δ' := fun k => D.stageCharacter₂ y i (ix k)) fun v m k a => Units.ext <| by
      rw [chrs_part_eq_delta_toH D ok le m, chrs_part_eq_delta_toH D ok' le m]; exact congrArg (·.1 i) (h v m k a).symm).choose⟩
end

variable {D : Setting p} {𝔫 : Sh.Num D.K} (V : An.Block D 𝔫) {S : D.K.Lev} {y : Datum N (StageRingProduct R) S} (ok : y.Ok) (ix : Fin D.N → Fin N)
  (wt : ∀ (i : StageIndex₂) u a (γ : Gal.Dec (V.idx u).1.1), γ.1.1 ∈ (V.idx u).1.1.place.I →
    (y.δ (ix a) (S.loc (V.idx u).1.1.place γ.1)).1 i = algebraMap ℤ_[p] _ (D.K.ε γ.1 ^ (cond (V.s u) 1 (-1) * D.h a)).val)

variable (y) in
def wildOrdinaryRoots (i : StageIndex₂) : V.ι → Fin D.N → R i.1 := V.ordRoots V.𝒱 fun u k =>
  ((y.at_ i).δ (ix k) (S.loc (V.idx u).1.1.place (Gal.frob (V.idx u).1.1)) ^ cond (V.s u) (1 : ℤ) (-1))⁻¹ * Units.map (algebraMap ℤ_[p] _).toMonoidHom (D.K.ε (Gal.frob (V.idx u).1.1) ^ D.h k)

theorem map_rts_eq_rts [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] {z : Datum M (StageRingProduct R') S} (iz) {i : StageIndex₂} (φ : R i.1 →+* R' i.1) (al : ∀ t, φ (algebraMap ℤ_[p] _ t) = algebraMap _ _ t) {u k}
    (h : ∀ g : Gal.Dec (V.idx u).1.1, φ ((y.δ (ix k) (S.loc (V.idx u).1.1.place g.1)).1 i) = (z.δ (iz k) (S.loc (V.idx u).1.1.place g.1)).1 i) : φ (wildOrdinaryRoots V y ix i u k) = wildOrdinaryRoots V z iz i u k := by
  have key {a b : (R i.1)ˣ} {a' b' : (R' i.1)ˣ} (s : ℤ) (e : φ a = a') (e' : φ b = b') : φ ↑((a ^ s)⁻¹ * b) = ↑((a' ^ s)⁻¹ * b') := by
    rw [← show a.map φ.toMonoidHom = a' from Units.ext e, ← show b.map φ.toMonoidHom = b' from Units.ext e', ← map_zpow, ← map_inv, ← map_mul]; rfl
  rw [wildOrdinaryRoots, wildOrdinaryRoots, An.Places.ordRoots, An.Places.ordRoots, φ.map_mul, φ.map_pow, map_natCast]
  exact congrArg _ (key _ (h ⟨_, (FixedFieldPlaces.isFrob_frob _).mem_D⟩) (al _))

theorem wildOrdinaryRoots_dvd_pow : ∃ c : ℕ, ∀ i u a, wildOrdinaryRoots V y ix i u a ∣ p ^ c := by
  obtain ⟨c, h⟩ := Finite.exists_le fun a : V.ι × Fin D.N => (V.idx a.1).1.1.place.resDeg D.K.G * (V.𝒱.hw a.2 + a.2.rev)
  exact ⟨c, fun i u a => Units.mul_right_dvd.2 (by rw [V.q_eq, Nat.cast_pow, ← pow_mul]; exact pow_dvd_pow _ (h (u, a)))⟩

include ok wt

theorem resolves (j : ∀ (i : StageIndex₂) u, An.NormalClosureIntegers (V.𝒦 u) →+* R i.1) :
    ∃ c : ℕ, ∀ i, ∃ q : V.test (V.alg V.𝒱 V.k (j i)) 0 (fun u k => wildOrdinaryRoots V y ix i u (k - 1)) ⟶ psT 𝔫 y V.set ix i, IsIsogenyQuasiIsoUpToScalar ((p : R i.1) ^ c) q := by
  obtain ⟨c, hc⟩ := V.ordinary_perm V.𝒱 V.k 𝔫.X V.gap
  refine ⟨c, fun i => ?_⟩
  have st := ok.ring
  let ε := Units.map (algebraMap ℤ_[p] (R i.1)).toMonoidHom
  let z (u a) := ((y.at_ i).δ (ix a) (S.loc (V.idx u).1.1.place (Gal.frob (V.idx u).1.1)) ^ cond (V.s u) (1 : ℤ) (-1))⁻¹ * ε (D.K.ε (Gal.frob (V.idx u).1.1) ^ D.h a)
  rw [show (fun u k => wildOrdinaryRoots V y ix i u (k - 1)) = fun u => V.ordRoots V.𝒱 z⁻¹⁻¹ u ∘ Equiv.subRight (1 : Fin D.N) by rw [inv_inv]; rfl]
  refine hc _ (st _).nil _ _ _ (V.isOrd ok.deep _ (fun a => (y.at_ i).δ (ix a)) (fun a => (ok.small i).δ _) z⁻¹ (fun u a γ => ?_) i.2) _
  have hε (t : ℤ_[p]ˣ) : algebraMap ℤ_[p] (R i.1) t = ε t := rfl
  simp only [hε, ← Units.val_mul, Units.val_eq_one, Units.val_inj]
  refine ⟨fun m => ?_, fun f => by simp [f, z, mul_comm]⟩
  rw [show (y.at_ i).δ (ix a) _ = ε _ from Units.ext (wt i u a γ m)]
  cases V.s u <;> simp

theorem isPs : UnipotentRadical₂.IsPs 𝔫 V.set (psT 𝔫 y V.set ix) := by
  obtain ⟨U, -, op, hU⟩ := exists_units 𝔫.K
  refine ⟨fun i k => 𝔫.stageCharacter₂ y i (ix k), fun _ _ => isLocallyConstant_chrs 𝔫 ok V.set_le _ _, eventually_of_mem (op.mem_nhds U.one_mem) fun a m i k => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_), rfl⟩
  let π := Ideal.Quotient.mk (.span {(p : R i.1)})
  refine part_ext 𝔫 V.set_le (π.toMonoidHom.comp ((Units.coeHom _).comp (𝔫.stageCharacter₂ y i (ix k)))) 1 (Set.forall_mem_range.2 fun u => ?_)
  obtain ⟨x, -, e⟩ := An.BlockExistence.exists_inducedPlace 𝔫 D.B (V.idx u).1.2
  obtain ⟨g, A, -, I, -⟩ := An.BlockExistence.exists_sym 𝔫 S e (x := part {V.pl u} a) (by rw [V.pl_eq, ArtinAllFields.Cx.part_part, Set.inter_self]) (by rw [ArtinAllFields.Cx.part_part, Set.inter_singleton_of_mem (V.set_le ⟨u, rfl⟩)])
  have un : IsSUnit ∅ (part {V.pl u} a) := (FixedFieldPlaces.sunit_iff _).2 fun v n => by rw [FixedFieldPlaces.lg_part_eq_ite, (FixedFieldPlaces.sunit_iff _).1 ((hU a).1 m) v n, ite_self]
  change π (𝔫.stageCharacter₂ y i (ix k) _).1 = 1
  rw [chrs_part_eq_delta_toH 𝔫 ok V.set_le ⟨u, rfl⟩, A, wt i u k g (I (un _ id))]
  have d : (p : ℤ_[p]) ∣ (D.K.ε g.1).1 - 1 := (dvd_pow_self _ D.a_pos.ne').trans (D.K_mu _ g.1.2)
  exact ((π.comp (algebraMap ℤ_[p] _)).toMonoidHom.comp (Units.coeHom _)).ker.zpow_mem (x := D.K.ε g.1)
    (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by simpa using map_dvd (algebraMap ℤ_[p] (R i.1)) d))) _

end ArtinAllFields.EF.RankInduction₂.Ex.TransportLemmas

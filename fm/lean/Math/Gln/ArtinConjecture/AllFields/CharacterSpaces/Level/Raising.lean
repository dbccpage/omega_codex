import Gln.ArtinConjecture.AllFields.CharacterSpaces.Level.Points
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Level.UnramifiedCharacters
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Smooth
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Sheet.LevelChange₄
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
variable [IsLocalRing R] [IsLocalRing R'] {Th : Theory E O} {w : Place p} {φ : 𝔾 p}

def levelRaisedIdeal (le : S ≤ T) (𝔰 : Ideal (S.𝔸 O N)) : Ideal (T.𝔸 O N) := 𝔰.comap (push O (rho le N))

theorem centre_unr (hS : S.HasSplitArtinAndInjectiveUnits) (le : S ≤ T) {x : Pt O (T.Tor N) R} (he : T.eis O N ≤ x.centre) (hu : T.Unr S x) :
    x.centre = levelRaisedIdeal le (dn S x).centre := centre_eq (up_dn hS le hu he)

theorem map_tors {x : Pt O (T.Tor N) R} : (tors O _).map x = ⊥ ↔ ∀ t, IsOfFinOrder t → x.chr t = 1 :=
  (Ideal.map_eq_bot_iff_le_ker _).trans x.augIdeal_le_ker

theorem character_frobenius_ne_of_lt (hT : T.Full) {𝔰 : Ideal (T.𝔸 O N)} (hs : T.IsSeedPt 𝔰) (hw : w ∈ T) (hu : ∀ g ∈ w.I, ∀ i, Sd.ch 𝔰 (T.emb i (T.loc w g)) = 1)
    (hφ : w.IsFrob F.G φ) {i j} (lt : i < j) : Sd.ch 𝔰 (T.emb i (T.loc w φ)) ≠ Sd.ch 𝔰 (T.emb j (T.loc w φ)) := fun e => by
  have := hs.prime
  have k (i a) : Sd.ch 𝔰 (T.emb i (T.sec (T.art a))) = Sd.ch 𝔰 (T.emb i a) := by
    rw [← div_eq_one, ← map_div, ← map_div, Sd.character_eq_one_iff_sub_one_mem]
    exact (eis_le_iff.1 hs.eis_le).2 i _ (by rw [mem_U, map_div, (BaseChange₃.hypU_of_full hT).artin_section, div_self'])
  let K := (Sd.ch 𝔰).ker.comap ((T.emb i).toMonoidHom / (T.emb j).toMonoidHom)
  have m {a} : a ∈ K ↔ Sd.ch 𝔰 (T.emb i a) = Sd.ch 𝔰 (T.emb j a) := MonoidHom.div_mem_ker_iff _
  have c : T.Collides (T.ratios 𝔰 i j) w := fun g hg => by
    rw [Sd.mem_ratios]
    simp only [map_sub, map_one, mapCoeff_of, push_of]
    rw [← Sd.character_eq_one_iff_sub_one_mem, Sd.glob_div, map_div, div_eq_one, ← T.artin_loc hw g hg, k, k, ← m]
    exact loc_mem_of_frob hφ ((Sd.isClosed_ker 𝔰).preimage ((T.emb i).continuous.div' (T.emb j).continuous))
      (fun g hg => m.2 ((hu g hg i).trans (hu g hg j).symm)) (m.2 e) ⟨hg, g.2⟩
  obtain ⟨v, hv, d⟩ := BaseChange₃.exists_deep hT
  refine (link_of_zeta hs.seed lt (BaseChange₃.zeta_mem_of_collides ⟨v, hv, d.1.not_mem_pPlaces⟩ ?_ hw c)).free w hw c
  rw [Ideal.mem_comap, map_natCast]; exact hs.eis_le p_mem_eis

theorem distinct (hT : T.Full) {x : Pt O (T.Tor N) R} (hs : T.IsSeedPt x.centre) (hu : T.Unr S x) (hw : w ∈ T) (nw : w ∉ S)
    (hφ : w.IsFrob F.G φ) (i j) (ne : i ≠ j) : IsUnit ((dl x i (T.loc w φ) : R) - dl x j (T.loc w φ)) := by
  have k {a b} (h : (x.chr a : R) - x.chr b ∈ maximalIdeal R) : Sd.ch x.centre a = Sd.ch x.centre b := by
    rw [← div_eq_one, ← map_div, Sd.character_eq_one_iff_sub_one_mem, Ideal.mem_comap, map_sub, map_one, ← Pt.coe_chr, ← mem_ones, map_div]
    exact div_mem_ones.2 h
  have u : ∀ g ∈ w.I, ∀ i, Sd.ch x.centre (T.emb i (T.loc w g)) = 1 := fun g hg i => (k (b := 1) (by simp [hu w nw g hg i])).trans (map_one _)
  by_contra h
  rcases ne.lt_or_gt with lt | lt
  · exact character_frobenius_ne_of_lt hT hs hw u hφ lt (k h)
  · exact character_frobenius_ne_of_lt hT hs hw u hφ lt (Eq.symm (k h))

def Roots (Th : Theory E O) (S : F.Lev) (x : Pt O (T.Tor N) R) : Prop := ∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ →
  Th.hecke (dn S x) (F.prime w) = ∏ i, (1 - Polynomial.C (dl x i (T.loc w φ) : R) * Polynomial.X)

structure IsRaise (Th : Theory E O) (S : F.Lev) (x : Pt O (T.Tor N) R) : Prop where
  low : Th.IsPointOfSheet (dn S x)
  unr : T.Unr S x
  eis : (T.eis O N).map x ≤ (S.eis O N).map (dn S x)
  tors : ∀ t, IsOfFinOrder t → x.chr t = 1
  roots : Roots Th S x

variable (PS : Th.UpTo S) (PT : Th.UpTo T) (le : S ≤ T) {x z : Pt O (T.Tor (n + 1)) R} {y : Pt O (S.Tor (n + 1)) R} {g : R →+* R'}

theorem p_mem_map (x : Pt O (T.Tor N) R) : (p : R) ∈ (T.eis O N).map x := map_natCast x p ▸ Ideal.mem_map_of_mem x p_mem_eis

theorem eis_up (y : Pt O (S.Tor N) R) : T.eis O N ≤ ((S.eis O N).map y).comap (up le y) :=
  sup_le ((Ideal.span_singleton_le_iff_mem _).2 (by rw [Ideal.mem_comap, map_natCast]; exact p_mem_map y))
    (iSup_le fun i => (IU_le_ker_up le y i).trans (Ideal.ker_le_comap _))

include PS
theorem on_iff (h : S.Near y) (h' : S.Near (y.map g)) : Th.IsPointOfSheet (y.map g) ↔ Th.sheet y ≤ RingHom.ker g := by
  rw [← Ideal.map_eq_bot_iff_le_ker, ← PS.sheet_map h h']; exact ⟨(·.eq_bot), .mk h'⟩

theorem on_map (h : Th.IsPointOfSheet y) (h' : S.Near (y.map g)) : Th.IsPointOfSheet (y.map g) := (on_iff PS h.near h').2 (h.eq_bot.trans_le bot_le)

theorem on_tors (h : Th.IsPointOfSheet y) : ∀ t, IsOfFinOrder t → y.chr t = 1 :=
  map_tors.1 (le_bot_iff.1 (le_sup_right.trans ((PS.le_sheet h.near).trans h.eq_bot.le)))

theorem IsRaise.near (h : IsRaise Th S z) (hs : T.IsSeedPt (levelRaisedIdeal le (dn S z).centre)) : T.Near z := by
  refine h.low.near.of_le h.eis ?_
  rw [centre_unr PS.hasSplitArtinAndInjectiveUnits₂ le (Ideal.map_le_iff_le_comap.1 (h.eis.trans (Ideal.map_le_iff_le_comap.2 h.low.near.seed.eis_le))) h.unr]
  exact hs.seed

theorem IsRaise.map (h : IsRaise Th S z) (h' : S.Near (dn S (z.map g))) : IsRaise Th S (z.map g) := by
  have o := on_map PS (g := g) h.low h'
  refine ⟨o, unr_map h.unr g, ?_, fun t ht => Units.ext (by simp [h.tors t ht]), fun w hw nw φ hφ => ?_⟩
  · rw [dn_map, map_pt, map_pt]; exact Ideal.map_mono h.eis
  · rw [dn_map, (PS.atLevel n).hecke_map _ g h.low.near o w nw, h.roots w hw nw φ hφ]
    simp [Polynomial.map_prod, delta_apply₂]

theorem hecke_mod (h : Th.IsPointOfSheet y) {J : Ideal R} (ne : J ≠ ⊤) (hJ : S.eis O _ ≤ J.comap y) (hw : w ∈ T) (nw : w ∉ S) (hφ : w.IsFrob F.G φ) :
    (Th.hecke y (F.prime w)).map (Ideal.Quotient.mk J) =
      ∏ i, (1 - Polynomial.C (Ideal.Quotient.mk J (dl (up le y) i (T.loc w φ))) * Polynomial.X) := by
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have su := Ideal.Quotient.mk_surjective (I := J)
  have := IsLocalRing.of_surjective' _ su
  have := IsLocalHom.of_surjective _ su
  have k : S.eis O _ ≤ RingHom.ker (y.map (Ideal.Quotient.mk J)) := fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_comap.1 (hJ m))
  have o := on_map PS h (.of_nilpotent (by rw [Pt.centre_map]; exact h.near.seed) ((pow_one _).trans_le k))
  rw [← (PS.atLevel n).hecke_map _ _ h.near o w nw, PS.hecke_sums o (fun i => (IU_le_eis_ideal i).trans k) nw (φ := ⟨φ, hφ.mem⟩) hφ]
  exact Finset.prod_congr rfl fun i _ => by rw [dl_up_loc_eq_chr_glob le hw ⟨φ, hφ.mem⟩ hφ.mem_D, Pt.coe_chr_map]

include PT le
theorem exists_isRaise (h : Th.IsPointOfSheet y) (hs : T.IsSeedPt (levelRaisedIdeal le y.centre)) : ∃ z : Pt O (T.Tor (n + 1)) R, IsRaise Th S z ∧ dn S z = y := by
  have cJ := h.near.complete
  have hp := p_mem_map y
  have hu := eis_up le y
  generalize eJ : (S.eis O _).map y = J at cJ hp hu
  have hJ := Ideal.map_le_iff_le_comap.1 eJ.le
  have ne : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (eJ.ge.trans (Ideal.map_le_iff_le_comap.2 h.near.seed.eis_le))
  have du := dn_up PS.hasSplitArtinAndInjectiveUnits₂ le fun i => (IU_le_eis_ideal i).trans hJ
  have tu (t) (ht : IsOfFinOrder t) : (up le y).chr t = 1 := (Pt.chr_pull ..).trans (on_tors PS h _ ((rho le _).toMonoidHom.isOfFinOrder ht))
  choose φ hφ using fun v : New S T => v.1.1.place.exists_isFrob F.K
  choose b hb e using fun v : New S T => exists_roots J ((PS.atLevel n).hecke_deg y h _ v.2)
    (distinct PT.large.toFull (x := up le y) hs (unr_up le y) (T.mem_primes.1 v.1.2) v.2 (hφ v))
    (hecke_mod PS le h ne hJ (T.mem_primes.1 v.1.2) v.2 (hφ v))
  have ex {b : R} {u : Rˣ} (h : b - u ∈ J) : ∃ ν : Multiplicative ℤ_[p] →* ones J, (u * (ν (.ofAdd 1)).1).1 = b := by
    obtain ⟨ν, h1, h2⟩ := exists_char_padicInt J hp (b := ↑u⁻¹ * b) (by simpa [mul_sub] using J.mul_mem_left (↑u⁻¹) h)
    exact ⟨ν.codRestrict _ fun a => mem_ones.2 (h1 a), by simp [h2]⟩
  choose ν hν using fun i v => ex (hb v i)
  have ex (i) : ∃ χ : S.H →* ones J, ∀ a, (χ a).1 = dl y i a / dl (dn S (up le y)) i a :=
    ⟨(dl y i / dl (dn S (up le y)) i).codRestrict _ fun a => div_mem_ones.2 (du (of O (S.emb i a))), fun _ => rfl⟩
  choose χ hχ using ex
  choose η h1 h2 h3 h4 using fun i => exists_extend le (χ i) (ν i) fun a ha => Subtype.ext <| by
    rw [hχ, dl_dn_eq_dl_mapH]
    exact div_eq_one.2 ((on_tors PS h _ ((S.emb i).toMonoidHom.isOfFinOrder ha)).trans
      (tu _ (((T.emb i).comp (S.mapH T le_rfl)).toMonoidHom.isOfFinOrder ha)).symm)
  obtain ⟨z, hz, d⟩ : ∃ z : Pt O (T.Tor (n + 1)) R, (∀ μ, z μ - up le y μ ∈ J) ∧ ∀ i a, dl z i a = dl (up le y) i a * (η i a).1 := by
    let θ : T.Tor (n + 1) →* ones J := ∏ i, (η i).comp (Pi.evalMonoidHom _ i)
    have m (t) : ((ones J).subtype.comp θ t : R) - 1 ∈ J := mem_ones.1 (θ t).2
    refine ⟨_, (up le y).twist_sub_mem m, fun i a => ?_⟩
    have : θ (T.emb i a) = η i a := by simp [θ, Sd.emb_apply, apply_ite (η _)]
    rw [delta_apply₂, Pt.chr_twist _ ⟨J, cJ, hp, m⟩, ← this]; rfl
  have dz : dn S z = y := by
    refine Pt.ext_of_sub_mem J hp (fun μ => ?_) (MonoidHom.ext fun t => ?_)
    · exact Ideal.Quotient.eq.1 ((Ideal.Quotient.eq.2 (hz _)).trans (Ideal.Quotient.eq.2 (du μ)).symm)
    · simp only [chr_eq, dl_dn_eq_dl_mapH, d, h1, hχ, mul_div_cancel]
  have uz : T.Unr S z := fun w hw g hg i => by rw [← delta_apply₂, d, h2 i w hw g hg, delta_apply₂, unr_up le y w hw g hg]; simp
  refine ⟨z, ⟨by rwa [dz], uz, ?_, fun t ht => ?_, fun w hw nw ψ hψ => ?_⟩, dz⟩
  · rw [dz, eJ]
    exact Ideal.map_le_iff_le_comap.2 fun μ m => (Submodule.sub_mem_iff_left J (hu m)).1 (hz μ)
  · rw [← tu t ht, chr_eq, chr_eq]
    exact Finset.prod_congr rfl fun i _ => by rw [d, h4 i (t i) ((Pi.evalMonoidHom _ i).isOfFinOrder ht)]; simp
  · obtain ⟨v, hv⟩ : ∃ v : New S T, F.prime w = F.prime v.1.1.place :=
      ⟨⟨⟨_, T.prime_mem_primes.2 hw⟩, fun m => nw (S.prime_mem_primes.1 (S.mem_primes.2 m))⟩, (F.prime_place _).symm⟩
    rw [dz, hv, e]
    exact Finset.prod_congr rfl fun i _ => by rw [← frob_eq (dl z i) (uz w nw · · i) hv hψ (hφ v), d, h3 i v _ (hφ v), hν]

theorem IsRaise.unique (h : IsRaise Th S z) (hx : T.Near x) (hu : T.Unr S x) (hr : Roots Th S x) (e : dn S z = dn S x) : x = z := by
  have cJ := hx.complete
  have hp := p_mem_map x
  have hm := Ideal.map_le_iff_le_comap.2 hx.seed.eis_le
  have k (μ) : x μ - z μ ∈ (T.eis O _).map x := by
    have := sub_mem (up_dn PS.hasSplitArtinAndInjectiveUnits₂ le hu Ideal.le_comap_map μ) (up_dn PS.hasSplitArtinAndInjectiveUnits₂ le h.unr
      (Ideal.map_le_iff_le_comap.1 (h.eis.trans (by rw [e]; exact (hx.lower PS.hasSplitArtinAndInjectiveUnits₂ PT.hasSplitArtinAndInjectiveUnits₂ le hu).1))) μ)
    rwa [e, sub_sub_sub_cancel_right] at this
  generalize (T.eis O _).map x = J at cJ hp hm k
  have k' (i a) : (dl x i a : R) - dl z i a ∈ J := k (of O (T.emb i a))
  suffices ∀ i, dl x i = dl z i from Pt.ext_of_sub_mem J hp k (MonoidHom.ext fun t => by simp only [chr_eq, this])
  refine fun i => T.hom_ext fun w hw g hg => ?_
  by_cases nw : w ∈ S
  · rw [← S.levelNormHom_loc T le_rfl nw hg.2, ← dl_dn_eq_dl_mapH, ← dl_dn_eq_dl_mapH, e]
  obtain ⟨φ, hφ⟩ := w.exists_isFrob F.K
  have r := h.roots w hw nw φ hφ
  rw [e, hr w hw nw φ hφ] at r
  have r := Units.ext <| roots_unique r i fun j ne => by
    by_contra m
    have := (maximalIdeal R).sub_mem m (hm (k' j (T.loc w φ)))
    rw [sub_sub_sub_cancel_right] at this
    exact this (distinct PT.large.toFull hx.seed hu hw nw hφ i j ne)
  exact div_eq_one.1 (eq_one_of_frob J hp (dl x i / dl z i) (fun a => div_mem_ones.2 (k' i a)) hφ
    (fun g hg => div_eq_one.2 ((hu w nw g hg i).trans (h.unr w nw g hg i).symm)) (div_eq_one.2 r) hg)

theorem IsRaise.one {z : Pt O (T.Tor 1) R} (h : IsRaise Th S z) (hz : T.Near z) :
    Th.IsPointOfSheet z ∧ ∀ w ∉ T, Th.hecke z (F.prime w) = Th.hecke (dn S z) (F.prime w) := by
  obtain ⟨-, s, k⟩ := PS.one _ h.low.near
  obtain ⟨-, s', k'⟩ := PT.one _ hz
  have d : dn S z = dn S (up le (dn S z)) := RingHom.ext fun μ => sub_eq_zero.1 (dn_up PS.hasSplitArtinAndInjectiveUnits₂ le (J := ⊥) (fun i => by
    rw [← Ideal.map_le_iff_le_comap, ← h.low.eq_bot, s, i.eq_zero]; exact Ideal.map_mono le_sup_left) μ)
  have e : up le (dn S z) = z := by
    refine h.unique PS PT le (h.low.near.of_le (Ideal.map_le_iff_le_comap.2 (eis_up le _)) ?_) (unr_up le _) (fun w hw nw φ hφ => ?_) d
    · rw [← centre_eq (up_dn PS.hasSplitArtinAndInjectiveUnits₂ le h.unr hz.seed.eis_le)]; exact hz.seed.seed
    · rw [← d, k h.low w nw ⟨φ, hφ.mem⟩ hφ, Fin.prod_univ_one, dl_up_loc_eq_chr_glob le hw ⟨φ, hφ.mem⟩ hφ.mem_D]
  have o : Th.IsPointOfSheet z := ⟨hz, by rw [s', Ideal.map_sup, map_tors.2 h.tors, sup_bot_eq, Ideal.map_eq_bot_iff_le_ker, ← e]; exact IU_le_ker_up le _ _⟩
  refine ⟨o, fun w hw => ?_⟩
  obtain ⟨φ, hφ⟩ := w.exists_isFrob F.K
  have := delta_up le (y := dn S z) 0 (T.sec (T.toCl ⟨φ, hφ.mem⟩))
  rw [e, PT.hasSplitArtinAndInjectiveUnits₂.artin_section, Sd.lower_toCl] at this
  rw [k' o w hw ⟨φ, hφ.mem⟩ hφ, k h.low w (fun m => hw (le m)) ⟨φ, hφ.mem⟩ hφ]
  exact congrArg (fun u : Rˣ => 1 - Polynomial.C u.1 * Polynomial.X) this

end ArtinAllFields.Sheet.LevelChange₄

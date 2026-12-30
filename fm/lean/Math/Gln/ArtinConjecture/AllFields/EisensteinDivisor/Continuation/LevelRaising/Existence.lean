import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.LevelRaising.Point
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.LevelRaising₂
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev Sheet.LevelChange₄
open Sheet (rat mem_ratios map_pt)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {R R' : Type} [CommRing R] [CommRing R'] (σ : Spot Th S j)

theorem separatesCharacters_of_injective_frob (sep : ∀ w ∈ T.primes \ S.primes, Function.Injective fun i => σ.χ i (Gal.frob w)) : SeparatesCharacters₂ T σ.δ := fun w hw nw => by
  have f : (F.prime w).place.IsFrob F.G (Gal.frob (F.prime w)) :=
    let ⟨φ, h⟩ := (F.prime w).place.exists_isFrob F.K
    Classical.epsilon_spec (p := fun g : F.G => (F.prime w).place.IsFrob F.G g) ⟨⟨φ, h.1⟩, h⟩
  obtain ⟨g, hg, e⟩ := F.prime_eq_iff.1 (F.prime_place (F.prime w)).symm
  replace f := f.smul hg
  rw [e] at f
  refine ⟨⟨g, hg⟩ * Gal.frob (F.prime w) * ⟨g, hg⟩⁻¹, f, fun a c ne => ?_⟩
  rw [map_mul S.toCl, map_mul S.toCl, map_inv, mul_inv_cancel_comm, ← residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero]
  exact (sep _ (by simp [hw, nw])).ne ne

theorem near_low : S.Near (σ.δ.pull (head S (j + 1) _)) := Sh.near_low σ.eis_le σ.sp1

theorem p_mem : (p : σ.B) ∈ maximalIdeal σ.B := map_natCast σ.δ p ▸ Ideal.mem_comap.1 (σ.eis_le p_mem_eis)

theorem patch : IsPatch p (σ.δ.toMonoidHom.comp (of O)) :=
  have := Sheet.isFFinite_coef O
  (IsPatch.iwasawa _ (Sheet.etale_coef O)).comp σ.stalk.etale

theorem hom_eq [IsLocalRing R] [IsNoetherianRing R] (hp : (p : R) ∈ maximalIdeal R) {f g : σ.B →+* R} (e : (σ.δ.map f).chr = (σ.δ.map g).chr)
    (c : ∀ b, f b - g b ∈ maximalIdeal R) : f = g :=
  (patch σ).ext _ (Ideal.le_radical hp) (fun t => congrArg Units.val (DFunLike.congr_fun e t)) c

theorem ker_le_iff (P : Th.ComplexesTheorems) [IsCNL R] (g : σ.B →+* R) [IsLocalHom g] : RingHom.ker σ.π ≤ RingHom.ker g ↔
    Th.IsPointOfSheet ((σ.δ.map g).pull (head S (j + 1) _)) ∧ tors O _ ≤ RingHom.ker (σ.δ.map g) ∧ (∀ i ≥ j.succ, S.GlobalCharacterIdeal O i ≤ RingHom.ker (σ.δ.map g)) ∧
      ∀ i > j, Ideal.span {S.zeta, S.zeta'} ≤ RingHom.ker (rat (σ.δ.map g) i.castSucc i.succ) := by
  rw [Pt.map_pull, P.on_map_iff σ.large (near_low σ) (.of_complete (by rw [Pt.centre_map]; exact (near_low σ).2))]
  simp only [σ.ker, lowIdeal, sup_le_iff, iSup_le_iff, Ideal.map_le_iff_le_comap, and_assoc]; rfl

variable {σ} in
theorem ker_ρ_le (e : σ.Seed) (g : e.X →+* R) (K : Ideal R) : (RingHom.ker e.ρ).map g ≤ K ↔ ∀ i ≥ j.succ, (S.GlobalCharacterIdeal O i).map ((σ.δ.map e.φ).map g) ≤ K := by
  simp only [e.ker, Spot.I, Spot.subsequentParameterIdeal, map_pt, Ideal.map_sup, Ideal.map_iSup, sup_le_iff, iSup_le_iff, ge_iff_le, le_iff_eq_or_lt (a := j.succ),
    or_imp, forall_and, forall_eq', gt_iff_lt]

structure Over (le : S ≤ T) (σ' : Spot Th T j) (t : σ.B →+* σ'.B) (r : σ'.B →+* σ.B) : Prop where
  t_eq : σ.δ.map t = dn S σ'.δ
  r_eq : σ'.δ.map r = up le σ.δ
  loc : IsLocalHom r
  rt : ∀ b, r (t b) - b ∈ (S.eis O _).map σ.δ

theorem exists_over (W : Two Th S T) (deep : T.IsDeep) (s : SeparatesCharacters₂ T σ.δ) : ∃ σ' t r, Over σ W.le σ' t r := by
  have : CharP (ResidueField σ.B) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast (residue σ.B), residue_eq_zero_iff]; exact p_mem σ)
  have ei := Ideal.map_le_iff_le_comap.2 σ.eis_le
  have k : RingHom.ker ((up W.le σ.δ).map (residue _)) = (up W.le σ.δ).centre := Ideal.ext fun _ => residue_eq_zero_iff _
  obtain ⟨σ', g, hg⟩ := exists_spot (j := j) W.one σ.f1 deep W.hT ((up W.le σ.δ).map (residue _)) (σ.moved.comp (push O (rho W.le _)).toRingHom (.id _))
    (k ▸ (eis_up W.le σ.δ).trans (Ideal.comap_mono ei)) (by
      rw [k, ratios_up W.uT]
      exact ⟨fun a c e ne => BaseChange₃.isLink_up (σ.sp1.link a c e ne) W.le (s.spares (by omega)),
        fun a c e ne => mt (BaseChange₃.zeta_mem_down W.le (s.spares (by omega))).1 (σ.sp1.zeta a c e ne)⟩)
  have du := dn_up W.uS W.le (y := σ.δ) fun i => (IU_le_eis_ideal i).trans Ideal.le_comap_map
  obtain ⟨r, ⟨r1, r2⟩, -⟩ := Stalk.lift σ'.stalk.etale residue_surjective (up W.le σ.δ) (g.toRingHom.comp (residue _)) (RingHom.ext hg)
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := Stalk.lift σ.stalk.etale (r := g.toRingHom.comp (residue _)) (g.surjective.comp residue_surjective) (dn S σ'.δ) (residue _)
    (RingHom.ext fun μ => (Ideal.Quotient.eq.2 (ei (du μ))).trans (hg _).symm)
  refine ⟨σ', t, r, t1, r1, ?_, fun b => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ z => ?_⟩
  · have : IsLocalHom ((residue _).comp r) := by rw [r2]; infer_instance
    exact isLocalHom_of_comp r (residue _)
  rw [← r2] at t2
  refine (RingHom.sub_mem_ker_iff q).2 (RingHom.congr_fun (σ.stalk.etale.ext (x := q.comp (r.comp t)) (y := q) (maximalIdeal C)
    (Ideal.le_radical (map_natCast q p ▸ map_nonunit q _ (p_mem σ))) (RingHom.ext fun μ => ?_) fun b => ?_) b)
  · exact (congrArg q ((congrArg r (RingHom.congr_fun t1 μ)).trans (RingHom.congr_fun r1 _))).trans ((RingHom.sub_mem_ker_iff q).1 (z (du μ))).symm
  · rw [RingHom.comp_apply, ← map_sub]; exact map_nonunit q _ (Ideal.Quotient.eq.1 (RingHom.congr_fun t2 b))

variable {σ} {σ' : Spot Th T j} {t : σ.B →+* σ'.B} {r : σ'.B →+* σ.B}

theorem Over.lift [IsLocalRing R] {le : S ≤ T} (o : Over σ le σ' t r) (f : σ.B →+* R) (c : IsAdicComplete ((S.eis O _).map (σ.δ.map f)) R) (χ : Fin (n + 2) → T.H →* Rˣ)
    (h : ∀ i a, (χ i a : R) - dl (up le (σ.δ.map f)) i a ∈ (S.eis O _).map (σ.δ.map f)) (e : ∀ i a, χ i (S.mapH T le_rfl a) = dl (σ.δ.map f) i a) :
    ∃ g : σ'.B →+* R, (∀ i a, dl (σ'.δ.map g) i a = χ i a) ∧ g.comp t = f ∧ dn S (σ'.δ.map g) = σ.δ.map f ∧ ∀ b, g b - f (r b) ∈ (S.eis O _).map (σ.δ.map f) := by
  have hp := p_mem_map (σ.δ.map f)
  have rt (b) := Ideal.mem_map_of_mem f (o.rt b)
  rw [← map_pt] at rt
  generalize (S.eis O _).map (σ.δ.map f) = J at *
  have : IsAdicComplete (RingHom.ker (Ideal.Quotient.mk J)) R := by rwa [Ideal.mk_ker]
  obtain ⟨η, hη⟩ : ∃ η : T.Tor (n + 2) →* R, ∀ a, η a = ∏ i, (χ i (a i) : R) :=
    ⟨∏ i, (Units.coeHom R).comp ((χ i).comp (Pi.evalMonoidHom _ i)), fun a => MonoidHom.finset_prod_apply ..⟩
  obtain ⟨g, ⟨g1, g2⟩, -⟩ := (patch σ').lift _ (Ideal.Quotient.mk_surjective (I := J))
    ⟨1, by rwa [pow_one, ← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]⟩ η ((Ideal.Quotient.mk J).comp (f.comp r)) fun a => by
      show Ideal.Quotient.mk J (((σ'.δ.map r).map f).chr a : R) = _
      rw [o.r_eq, chr_eq, hη, Units.coe_prod, map_prod, map_prod]
      exact Finset.prod_congr rfl fun i _ => (Ideal.Quotient.eq.2 (h i _)).symm
  have g3 (b) : g b - f (r b) ∈ J := Ideal.Quotient.eq.1 (RingHom.congr_fun g2 b)
  have g4 (i a) : dl (σ'.δ.map g) i a = χ i a := Units.ext <| (g1 (Pi.mulSingle i a)).trans <| by
    rw [hη, Fintype.prod_eq_single i fun l ne => by simp [ne], Pi.mulSingle_eq_same]
  have d : σ.δ.map (g.comp t) = dn S (σ'.δ.map g) := by rw [← Pt.map_map, o.t_eq, dn_map]
  have ch : (σ.δ.map (g.comp t)).chr = (σ.δ.map f).chr := chr_ext fun i a => by rw [d, dl_dn_eq_dl_mapH, g4, e]
  have g5 : g.comp t = f := (patch σ).ext J (Ideal.le_radical hp) (fun a => congrArg Units.val (DFunLike.congr_fun ch a))
    fun b => by simpa using add_mem (g3 (t b)) (rt b)
  exact ⟨g, g4, g5, by rw [← d, g5], g3⟩

theorem Over.onΛ (W : Two Th S T) (o : Over σ W.le σ' t r) (s : SeparatesCharacters₂ T σ.δ) : ∃ g : σ'.B →+* σ.Λ, RingHom.ker σ'.π ≤ RingHom.ker g ∧ Low Th S j (σ'.δ.map g) ∧
    g.comp t = σ.π ∧ dn S (σ'.δ.map g) = σ.δ.map σ.π ∧ ∀ b, g b - σ.π (r b) ∈ (S.eis O _).map (σ.δ.map σ.π) := by
  have := IsLocalHom.of_surjective _ σ.onto
  have := o.loc
  obtain ⟨y1, y2, y3, y4⟩ := (ker_le_iff σ W.one σ.π).1 le_rfl
  have ei : (S.eis O _).map (σ.δ.map σ.π) ≤ maximalIdeal _ := Ideal.map_le_iff_le_comap.2 (σ.eis_le.trans (σ.δ.centre_map σ.π).ge)
  obtain ⟨z, hz, oz, dz, cz⟩ := W.exists_raise y1 ((s.map _).head (val_succ_le_add_two j))
  obtain ⟨χ, χ1, χ2⟩ : ∃ χ : Fin (n + 2) → T.H →* σ.Λˣ, (∀ i : Fin (j + 1), χ (i.castLE (val_succ_le_add_two j)) = dl z i) ∧ ∀ i ≥ j.succ, χ i = dl (up W.le (σ.δ.map σ.π)) i :=
    ⟨fun i => if h : i.1 < j + 1 then dl z ⟨i, h⟩ else dl (up W.le (σ.δ.map σ.π)) i, fun i => dif_pos i.2, fun i h => dif_neg (Nat.not_lt.2 h)⟩
  obtain ⟨g, g1, g2, g3, g4⟩ := o.lift σ.π (isAdicComplete_of_le ei (IsNoetherian.noetherian _)) χ (fun i a => by
    obtain ⟨c, rfl⟩ | hi := low_or j i
    · rw [χ1, delta_up, ← dl_pull_eq_castLE, ← delta_up W.le]; exact Sh.eis_head _ (val_succ_le_add_two j) (cz c a)
    · rw [χ2 i hi, sub_self]; exact zero_mem _) (fun i a => by
    obtain ⟨c, rfl⟩ | hi := low_or j i
    · rw [χ1, ← dl_dn_eq_dl_mapH, dz, dl_pull_eq_castLE]
    · rw [χ2 i hi, delta_up, ← div_eq_one, ← map_div]
      exact IU_le_ker_iff.1 (y3 i hi) _ (by rw [S.mem_U, map_div, W.uS.artin_section, div_eq_one]; exact S.map_art_mapH_eq_art W.le a))
  have : IsLocalHom g := ⟨fun b u => not_not.1 fun m => (show g b ∈ maximalIdeal _ from
    (Submodule.sub_mem_iff_left _ (map_nonunit σ.π _ (map_nonunit r b m))).1 (ei (g4 b))) u⟩
  have e : (σ'.δ.map g).pull (head T (j + 1) _) = z := eq_of_dn_eq_of_dl_eq W.uS W.le oz.1 hz.unr (by rw [dn_head, g3, dz]) fun i a => by rw [dl_pull_eq_castLE (val_succ_le_add_two j), g1, χ1]
  have low : Low Th S j (σ'.δ.map g) := ⟨e ▸ oz, g3 ▸ y1.1, fun w hw τ hτ i => (g1 i _).trans (by
    obtain ⟨c, rfl⟩ | hi := low_or j i
    · rw [χ1]; exact hz.unr w hw τ hτ c
    · rw [χ2 i hi]; exact unr_up W.le _ w hw τ hτ i),
    fun i hi => IU_le_ker_iff.2 fun a ha => (g1 i a).trans (by rw [χ2 i hi]; exact IU_le_ker_iff.1 (IU_le_ker_up W.le _ i) a ha)⟩
  refine ⟨g, (ker_le_iff σ' W.one g).2 ⟨low.on, (Pt.augIdeal_le_ker _).2 fun a ha => ?_, low.glob, fun i hi μ hμ => ?_⟩, low, g2, g3, g4⟩
  · refine (chr_eq _ a).trans (Finset.prod_eq_one fun i _ => (g1 i _).trans ?_)
    have fo := IsOfFinOrder.apply ha i
    obtain ⟨c, rfl⟩ | hi := low_or j i
    · rw [χ1]; exact hz.tors _ ((T.emb c).toMonoidHom.isOfFinOrder fo)
    · rw [χ2 i hi, delta_apply₂, up, Pt.chr_pull]
      exact (Pt.augIdeal_le_ker _).1 y2 _ (((rho W.le _).comp (T.emb i)).toMonoidHom.isOfFinOrder fo)
  have e : rat (σ'.δ.map g) i.castSucc i.succ = rat (up W.le (σ.δ.map σ.π)) i.castSucc i.succ := by
    suffices h : (σ'.δ.map g).pull (T.glob i.castSucc / T.glob i.succ) = (up W.le (σ.δ.map σ.π)).pull (T.glob i.castSucc / T.glob i.succ) by rw [rat, rat, h]
    refine Pt.ext_of_sub_mem (maximalIdeal σ.Λ) (ei (p_mem_map _)) (fun μ => ?_) (MonoidHom.ext fun a => ?_)
    · rw [show up W.le (σ.δ.map σ.π) = (σ'.δ.map r).map σ.π by rw [o.r_eq]; rfl]; exact ei (g4 _)
    · simp only [Pt.chr_pull, Sheet.glob_div, map_mul, map_inv, ← delta_apply₂, g1, χ2 i.castSucc hi, χ2 i.succ (Fin.succ_le_succ_iff.2 hi.le)]
  rw [RingHom.mem_ker, e, rat_up W.uT]
  exact y4 i hi (down_link W.le (Ideal.mem_map_of_mem _ hμ))

theorem exists_up (W : Two Th S T) (e : σ.Seed) (deep : T.IsDeep) (sep : ∀ w ∈ T.primes \ S.primes, Function.Injective fun i => σ.χ i (Gal.frob w)) :
    ∃ (σ' : Spot Th T j) (e' : σ'.Seed), Nonempty (e.Up e') := by
  have s := separatesCharacters_of_injective_frob σ sep
  obtain ⟨σ', t, r, o⟩ := exists_over σ W deep s
  have near := e.sheet.on.1
  obtain ⟨z, hz, oz, dz, cz⟩ := W.exists_raise e.sheet.on (s.map _)
  obtain ⟨g, g1, g2, g3, g4⟩ := o.lift e.φ near.1 (dl z) cz fun i a => by rw [← dl_dn_eq_dl_mapH, dz]
  obtain rfl := eq_of_dn_eq_of_dl_eq W.uS W.le oz.1 hz.unr (g3.trans dz.symm) g1
  obtain ⟨e', c⟩ := σ'.exists_seed W.one ((maximalIdeal _).comap g) oz.1.2 fun a c h => by
    show T.zeta ∈ T.ratios (σ'.δ.map g).centre a c
    rw [ratios_eq W.uS W.uT W.le oz.1 hz.unr, dz, BaseChange₃.zeta_mem_down W.le ((s.map _).spares (by omega))]
    exact e.chain a c h
  obtain ⟨onX, rfl, -⟩ := e'.sheet.lift _ g oz c.ge
  obtain ⟨l, l0, low, l2, l3, l4⟩ := o.onΛ W s
  obtain ⟨onΛ, rfl⟩ := AdicCompletionLimits.exists_factor σ'.onto l0
  have iu := (W.map_IU_le_iff_dn oz hz.unr hz.low.1 j.succ (RingHom.ker e.ρ)).2 (by rw [dz]; exact (ker_ρ_le e (.id _) _).1 (Ideal.map_id _).le)
  obtain ⟨onD, d⟩ := AdicCompletionLimits.exists_factor e'.onto (g := e.ρ.comp onX) fun _ h => (ker_ρ_le e' onX _).2 iu (Ideal.mem_map_of_mem onX h)
  choose u u1 u2 u3 u4 using fun a : S.U₀ => BaseChange₃.exists_unit_level W.uS W.uT W.le a.2.1
  refine ⟨σ', e', ⟨{
    toB := t, onΛ := onΛ, onX := onX, onD := onD, le := W.le, sep := sep, isLocalHom := ⟨fun x ux => not_not.1 fun m => ?_⟩, δ_eq := o.t_eq
    unit := fun a => ⟨u a, u1 a, fun g h => by rw [u3]; exact a.2.2 g (Sd.lower_toCl W.le g ▸ (lower W.le).toMonoidHom.isOfFinOrder h)⟩
    onΛ_toB := RingHom.congr_fun l2, onX_toB := RingHom.congr_fun g2, onD_ρ := RingHom.congr_fun d.symm, onD_ψ := σ'.onto.forall.2 fun b => ?_
    unrΛ := low.unr, unrX := hz.unr, unit_compatible := fun a => ⟨u2 a, u3 a⟩, unit_new := u4 }⟩⟩
  · obtain ⟨a, ha, b, h⟩ := isSheet_dense W.one W.hT e'.sheet x 1
    rw [pow_one] at h
    have h1 := (Submodule.sub_mem_iff_right _ (Ideal.mul_mem_left _ _ m)).1 (Ideal.map_le_iff_le_comap.2 e'.sheet.on.1.2.eis_le h)
    have h2 := (Submodule.sub_mem_iff_left ((maximalIdeal _).comap onX) (c.le h1)).1
      ((Ideal.map_le_iff_le_comap (f := σ'.δ.map e'.φ) (K := (maximalIdeal _).comap onX)).2 oz.1.2.eis_le h)
    exact (Ideal.IsPrime.mem_or_mem inferInstance h2).elim (fun k => ha (c.ge k)) (· ux)
  have := isSheet_noetherian W.one W.hS e.sheet
  have := isNoetherianRing_of_surjective _ _ _ e.onto
  have fin := RingHom.Finite.of_surjective _ e.onto
  have nS := near.map_finite fin
  have oT := W.one.on_map W.hT oz (oz.1.map_finite fin)
  have iu' (i) (hi : i ≥ j.succ) : T.GlobalCharacterIdeal O i ≤ RingHom.ker ((σ'.δ.map (onX.comp e'.φ)).map e.ρ) :=
    fun _ h => iu i hi (Ideal.mem_map_of_mem (σ'.δ.map (onX.comp e'.φ)) h)
  have low' : Low Th S j ((σ'.δ.map (onX.comp e'.φ)).map e.ρ) :=
    ⟨⟨Sh.near_head oT.1 (val_succ_le_add_two j), le_bot_iff.1 (Sh.sheet_head_le W.one W.hT oT.1 oT.2.le j.2.le fun i hi => Ideal.map_le_iff_le_comap.2 (iu' i hi))⟩,
      by rw [dn_map, dz]; exact Sh.near_head nS (val_succ_le_add_two j), unr_map hz.unr _, iu'⟩
  have cm : (σ.δ.map σ.π).map e.ψ = (σ.δ.map e.φ).map e.ρ := RingHom.ext fun _ => (e.comm _).symm
  have ei := Ideal.map_le_iff_le_comap.2 nS.2.eis_le
  rw [← e'.comm, ← RingHom.comp_apply, ← d]
  refine RingHom.congr_fun (hom_eq σ' (ei (p_mem_map _)) (f := e.ρ.comp (onX.comp e'.φ)) (g := e.ψ.comp (onΛ.comp σ'.π))
    (W.low_unique low low' (g := e.ψ) (by rw [dn_map, l3, dn_map, dz, cm])) fun b => ei ?_) b
  have a1 := Ideal.mem_map_of_mem e.ρ (g4 b)
  have a2 := Ideal.mem_map_of_mem e.ψ (l4 b)
  rw [← map_pt, map_sub] at a1 a2
  rw [cm, ← e.comm] at a2
  simpa only [sub_sub_sub_cancel_right, RingHom.comp_apply] using sub_mem a1 a2

end ArtinAllFields.EisensteinContinuation₃.LevelRaising₂

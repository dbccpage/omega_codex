import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts.LocalCharacters
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.ChartCharacters
open _root_.ArtinAllFields.Gal Polynomial IsLocalRing ArtinSoluble.CA
variable {p n N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {Λ Z R O : Type} [CommRing Λ] [CommRing Z] [CommRing R] [CommRing O]
open Fld.Lev
open EisensteinLadder.FlagFilling (ch)
variable [IsCoef p O] [IsCNL Λ] {P : GPt F n Λ} {f : Λ →+* R} {ψ : Fin (n + 1) → S.H →* R} {𝔰 : Ideal Λ} {x : ArtinAllFields.Pt O (S.Tor (n + 1)) R}

theorem chr_prod {O : Type} [CommRing O] (x : ArtinAllFields.Pt O (S.Tor (n + 1)) R) (t) : x.chr t = ∏ i, ch x i (t i) := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle t, map_prod, Units.coe_prod]
  rfl

theorem prod_small [IsLocalRing R] (sm : ∀ i a, ψ i a - 1 ∈ maximalIdeal R) (t : S.Tor (n + 1)) : ∏ i, ψ i (t i) - 1 ∈ maximalIdeal R :=
  res_one.1 (by simp [res_one.2 (sm _ _)])

theorem exists_pt [IsCNL R] (hp : ¬ IsUnit (p : R)) (ι : O →+* R) [IsLocalHom ι] (sm : ∀ i a, ψ i a - 1 ∈ maximalIdeal R) :
    ∃ x : ArtinAllFields.Pt O (S.Tor (n + 1)) R, IsLocalHom x ∧ x.comp (algebraMap O _) = ι ∧ ch x = ψ := by
  obtain ⟨l, e⟩ := Top.Gen.local_ofChr hp ι (δ := MonoidHom.toHomUnits ⟨⟨fun t : S.Tor (n + 1) => ∏ i, ψ i (t i), by simp⟩, by simp [Finset.prod_mul_distrib]⟩) (prod_small sm)
  refine ⟨_, l, RingHom.ext (ArtinAllFields.Pt.ofChr_algebraMap ι), funext fun i => MonoidHom.ext fun a => (congrArg Units.val (DFunLike.congr_fun e (S.emb i a))).trans ?_⟩
  simp [Fld.Lev.Sd.emb_apply, apply_ite]

theorem pt_ext {O : Type} [CommRing O] [ArtinSoluble.PComplete p O] [IsCNL R] (hp : ¬ IsUnit (p : R)) {x y : ArtinAllFields.Pt O (S.Tor (n + 1)) R}
    (sm : ∀ i a, ch x i a - 1 ∈ maximalIdeal R) (a : y.comp (algebraMap O _) = x.comp (algebraMap O _)) (e : ∀ i a, ch y i a = ch x i a) : y = x := by
  have s : ArtinAllFields.Pt.Small p x.chr := ⟨maximalIdeal R, inferInstance, hp, fun t => by rw [chr_prod]; exact prod_small sm t⟩
  exact (ArtinAllFields.Pt.ofChr_eq _ s (RingHom.congr_fun a) fun t => by rw [← y.coe_chr]; simp only [chr_prod, e]).trans (x.ofChr_chr s)

theorem isSeedPt_and_isChain_and_isRegularPt [IsDomain R] (h : S.IsSeedPt (RingHom.ker x.zp) ∧ S.IsChain (S.ratios (RingHom.ker x.zp)) ∧ S.IsRegularPt (RingHom.ker x.zp)) :
    S.IsSeedPt (RingHom.ker x) ∧ S.IsChain (S.ratios (RingHom.ker x)) ∧ S.IsRegularPt (RingHom.ker x) := by
  have e : S.ratios (RingHom.ker x.zp) = S.ratios (RingHom.ker x) := funext₂ fun i l =>
    show RingHom.ker (x.zp.pull (S.glob i / S.glob l)).zp = RingHom.ker (x.pull (S.glob i / S.glob l)).zp by rw [ArtinAllFields.Pt.zp_eq_self_of_padicInt (x.zp.pull _), x.zp_pull_comm]
  refine ⟨⟨RingHom.ker_isPrime _, sup_le (by simpa using h.1.eis_le p_mem_eis) (iSup_le fun i => IU_le_ker_iff.2 ?_), e ▸ h.1.seed⟩, e ▸ h.2.1, fun I a b => h.2.2 I a (x.zp.augIdeal_le_ker.2 ?_)⟩
  · simpa using IU_le_ker_iff.1 ((IU_le_eis_ideal i).trans h.1.eis_le)
  · rw [x.character_padicIntPoint]; exact x.augIdeal_le_ker.1 b

theorem below (h : f.Flat) (Q : Ideal R) [Q.IsPrime] (J : Ideal Λ) [J.IsPrime] (le : J ≤ Q.comap f) : ∃ Q' ≤ Q, Q'.IsPrime ∧ Q'.comap f = J := by
  algebraize [f]
  obtain ⟨T, a, b, c⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := J) (q := Q.under Λ) Q le
  exact ⟨T, a, b, c.over.symm⟩

theorem exists_field (Q : Ideal R) [Q.IsPrime] : ∃ (L : Type) (_ : Field L) (g : R →+* L), RingHom.ker g = Q :=
  ⟨Q.ResidueField, inferInstance, algebraMap _ _, Q.ker_algebraMap_residueField⟩

theorem exists_quot [IsCNL R] {Q : Ideal R} (h : Q ≠ ⊤) : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (q : R →+* B), IsLocalHom q ∧ RingHom.ker q = Q ∧
    Function.Surjective q ∧ (Q.IsPrime → IsDomain B) :=
  have := Ideal.Quotient.nontrivial_iff.2 h
  have s := Ideal.Quotient.mk_surjective (I := Q)
  ⟨R ⧸ Q, _, isCNL_of_surjective_of_nontrivial _ s, _, .of_surjective _ s, Q.mk_ker, s, fun _ => inferInstance⟩

variable (Z P f x) in
structure At [IsLocalRing R] [Algebra Z R] : Prop where
  chars : Chars P f (ch x)
  seed : EisensteinLadder.IsChainPt x.centre
  reg : S.IsRegularPt x.centre
  top : x.ContOver Z
  mapIsFlagged : IsFlagged S Z (P.map f)
  above : (P.map f).Above x
  sep : ∀ v : Tame S, Function.Injective fun i => residue R (ch x i v.φ)

theorem At.inj [IsLocalRing R] [Algebra Z R] (a : At Z P f x) {L : Type} [Field L] (g : R →+* L) (v : Tame S) : Function.Injective fun i => g (ch x i v.φ) :=
  fun _ _ e => a.sep v (Ideal.Quotient.eq.2 (le_maximalIdeal (RingHom.ker_ne_top g) ((RingHom.sub_mem_ker_iff g).2 e)))

theorem At.jump [IsCNL R] [IsCNL Z] [Algebra Z R] (a : At Z P f x) {I : Finset (Fin (n + 1))} (h0 : 0 < I.card) (h1 : I.card < n + 1) :
    ∃ j, ∀ Q : Ideal R, Q ≠ ⊤ → (∀ l ≠ j, f (P.t l) ∈ Q) → (∀ u ∈ S.U, (x.chr (S.torusElementOfFamily (fun _ => I) u)).1 - 1 ∈ Q) → f (P.t j) ∈ Q := by
  refine (Top.Gen.exists_jump S.U h0 h1).imp fun j jump Q ne ht H => ?_
  suffices ∀ {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B] (g : R →+* B), Function.Surjective g → Q ≤ RingHom.ker g → g (f (P.t j)) = 0 by
    obtain ⟨B, _, _, q, -, rfl, s, -⟩ := exists_quot ne
    refine RingHom.mem_ker.2 (krull fun k => ?_)
    by_cases ne : maximalIdeal B ^ k = ⊤
    · exact ne.ge trivial
    obtain ⟨C, _, _, r, -, e, t, -⟩ := exists_quot ne
    have _ := (isArtinianRing_iff_isNilpotent_maximalIdeal C).2
      ⟨k, by rw [← map_maximalIdeal_of_surjective _ t, ← Ideal.map_pow]; exact (Ideal.map_eq_bot_iff_le_ker _).2 e.ge⟩
    exact e.le (this (r.comp q) (t.comp s) fun _ m => (congrArg r m).trans r.map_zero)
  intro B _ _ _ g su le
  have := IsLocalHom.of_surjective g su
  let _ := (g.comp (algebraMap Z R)).toAlgebra
  obtain ⟨γ, D, d, e⟩ : ∃ γ D, EisensteinLadder.FlagFilling.IsDef Z (x.map g) γ D ∧ ∀ l, D.t l = g (f (P.t l)) :=
    let ⟨γ, _, _, d⟩ := EisensteinLadder.FlagFilling.exists_def (A := Z) (x := x.map g) (by rw [x.centre_map]; exact a.seed)
      (a.top.imp fun y e => ⟨e.1, fun μ u => e.2 μ (.of_map g _ (by rw [map_sub]; exact u))⟩) (a.mapIsFlagged.map (.id Z) le_rfl g fun _ => rfl) (Top.Gen.above_map a.above g su)
    ⟨γ, _, d, fun _ => rfl⟩
  have cut (l : Fin n) (u) : ((x.map g).chr fun i => if l.succ ≤ i then u else 1).1 = EisensteinLadder.FlagFilling.cut (x.map g) l u := by
    rw [chr_prod, ← EisensteinLadder.FlagFilling.aft_ch_eq_cut, EisensteinLadder.FlagFilling.aft, Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ => by rw [apply_ite (ch _ i), map_one]; rfl
  obtain ⟨u, -, hu⟩ := d.seed.seed.exists_isT d.seed.large j.succ
  have k := d.cut_mul j hu.1
  rw [← cut, jump (x.map g).chr (fun u m => Units.ext ?_) (fun l ne u m => Units.ext ?_) (fun u m => Units.ext ?_) u hu.1, e] at k
  · simpa [(d.isUnit_θ hu).mul_left_eq_zero] using k
  · let χ : F.G →* B := ⟨⟨fun g => (toMat D.t (D.x g).y).det, by simp [d.one]⟩, by simp [d.mul, toMat_orderMul]⟩
    rw [chr_prod, ← MonoidHom.finset_prod_apply]
    refine (d.global .univ χ _ (ArtinSoluble.IsCont.det fun i l => (ArtinSoluble.IsCont.const _).mul (d.cont.y i l)) (fun g m => by simp [χ, d.unr g m]) (fun g => ?_) (fun v g m => ?_)
      (a := u) (g := 1) m).symm.trans χ.map_one
    · refine ((residue B).map_det _).trans ((Matrix.det_of_upperTriangular fun i l (h : l < i) => ?_).trans (Finset.prod_congr rfl fun i _ => .trans ?_ (d.res_diag g i)))
      · rw [RingHom.mapMatrix_apply, Matrix.map_apply, toMat_apply, map_mul, map_wt, Gal.wt,
          Finset.prod_eq_zero (Finset.mem_univ (⟨l, by omega⟩ : Fin n)) (by simpa [h] using d.t_mem _), zero_mul]
      · simp [toMat_apply]
    have c := (charpoly_conj (unit_uni (d.uni v)) (d.flag_y v g).symm).trans (charpoly_tri _ (d.loc v g m).1)
    refine (Matrix.det_eq_sign_charpoly_coeff _).trans ?_
    rw [c, ← Matrix.charpoly_diagonal, ← Matrix.det_eq_sign_charpoly_coeff]; simp [(d.loc v g m).2]
  · rw [cut]; simpa [e, RingHom.mem_ker.1 (le (ht l ne))] using d.cut_mul l m
  · rw [← S.torusElementOfFamily_const]; exact ((RingHom.sub_mem_ker_iff g).1 (le (H u m))).trans g.map_one

variable (h : IsRep S P) (dp : S.IsDeep)
include h dp

theorem renumber [IsDomain R] {y : ArtinAllFields.Pt O (S.Tor (n + 1)) R} (a : Chars P f (ch x)) (b : Chars P f (ch y)) (inj : ∀ v : Tame S, Function.Injective (ch x · v.φ))
    {I} (c : S.Contributes x.chr I) : ∃ J, S.Contributes y.chr J ∧ ∀ v, Wild v.1 → J v = I v := by
  have H (v : S.primes) : ∃ J : Finset _, J.card = (I v).card ∧ (Wild v.1 → J = I v) ∧
      ∀ g ∈ Dec v.1, ∏ i ∈ J, ch y i (S.loc v.1.place g) = ∏ i ∈ I v, ch x i (S.loc v.1.place g) := by
    by_cases w : Wild v.1
    · exact ⟨I v, rfl, fun _ => rfl, fun g m => by simp only [a.wild v w g m, b.wild v w g m]⟩
    obtain ⟨v, rfl⟩ : ∃ u : Tame S, u.1 = v := ⟨⟨v, w⟩, rfl⟩
    have this (i) : ∃ l, ch x i v.φ = ch y l v.φ := by
      have := congrArg (Polynomial.eval (ch x i v.φ)) ((b.roots v).symm.trans (a.roots v))
      simp only [eval_prod, eval_sub, eval_X, eval_C] at this
      simpa [Finset.prod_eq_zero_iff, sub_eq_zero] using this.trans (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))
    choose σ e using this
    refine ⟨(I v).map ⟨σ, fun i l k => inj v (by simp only [e, k])⟩, by simp, w.elim, fun g m => ?_⟩
    obtain ⟨q, k⟩ := exists_poly h dp v m
    simp [a.tame v g m q k, b.tame v g m q k, e]; rfl
  choose J cd w e using H
  refine ⟨J, ⟨by simpa only [Fld.Lev.IsFamily, cd] using c.1, fun u m =>
    (EisensteinLadder.FlagFilling.hom_ext (f := y.chr.comp (S.torusElementOfFamily J)) (f' := x.chr.comp (S.torusElementOfFamily I)) (fun v g m => Units.ext ?_) u).trans (c.2 u m)⟩, w⟩
  have (I : S.primes → Finset (Fin (n + 1))) (a i) : S.torusElementOfFamily I a i = S.part {v | i ∈ I v} a := rfl
  simpa [chr_prod, this, part_loc, apply_ite] using e v g m

theorem At.interior [IsCNL R] [IsCNL Z] [Algebra Z R] (a : At Z P f x) (fl : f.Flat) {L : Type} [Field L] (g : R →+* L)
    (ind : ∀ j, ∃ 𝔯 : Ideal Λ, 𝔯.IsPrime ∧ RingHom.ker (g.comp f) ≤ 𝔯 ∧ 𝔯 ≤ (maximalIdeal R).comap f ∧ ∀ i, P.t i ∈ 𝔯 ↔ i ≠ j) : S.IsInterior (x.map g).chr := by
  intro I c
  obtain ⟨v, w⟩ : ∃ v : S.primes, Wild v.1 := by
    obtain ⟨w, hw, -⟩ := a.seed.large.witness
    have : Wild (F.prime w) := (wildLev F).mem_primes.1 ((wildLev F).prime_mem_primes.2 (E.P_subset hw))
    exact ⟨⟨_, wild_mem this⟩, this⟩
  obtain ⟨r, h0, h1, e⟩ := c.1
  obtain rfl := e v
  obtain ⟨j, jump⟩ := a.jump h0 h1
  obtain ⟨𝔯, _, l1, l2, ht⟩ := ind j
  obtain ⟨Q, -, hQ, rfl⟩ := below fl _ 𝔯 l2
  have := RingHom.ker_isPrime (g.comp f)
  obtain ⟨T, le, _, e⟩ := below fl Q _ l1
  obtain ⟨L', _, g', rfl⟩ := exists_field T
  obtain ⟨K, _, -, b', b, e⟩ := amalgam (g'.comp f) (g.comp f) e
  have c2 := (a.chars.map g').map b'
  rw [e] at c2
  obtain ⟨J, k, same⟩ := renumber h dp (x := (x.map g).map b) (y := (x.map g').map b') ((a.chars.map g).map b) c2 (a.inj (b.comp g))
    ⟨c.1, fun u m => Units.ext (by rw [ArtinAllFields.Pt.coe_chr_map, c.2 u m]; exact b.map_one)⟩
  have mem (u) (m : u ∈ S.U) : (x.chr (S.torusElementOfFamily J u)).1 - 1 ∈ Q :=
    le ((RingHom.sub_mem_ker_iff g').2 (b'.injective (by rw [map_one, map_one]; exact congrArg Units.val (k.2 u m))))
  obtain rfl : J = fun _ => I v := funext fun u => (a.reg J k.1 (fun _ m => (residue_eq_zero_iff _).1 <| (x.map (residue R)).augIdeal_le_ker.2
    (Set.forall_mem_image.2 fun u m => Units.ext (res_one.2 (le_maximalIdeal hQ.ne_top (mem u m)))) m) u v).trans (same v w)
  exact (ht j).1 (jump Q hQ.ne_top (fun l => (ht l).2) mem) rfl

theorem Chars.diag (c : Chars P f ψ) (ht : ∀ j, f (P.t j) = 0) (e : ∀ (v : Tame S) i, ψ i v.φ = f (P.χ i (frob v.1.1))) (v : S.primes) {g} (m : g ∈ Dec v.1) (i) :
    ψ i (S.loc v.1.place g) = f (P.χ i g) := by
  by_cases w : Wild v.1
  · have := congrArg (f <| · i i) (mul_uconj (t := P.t) (h.repIsFlagged.uni v) (P.x g))
    simp only [map_orderMul_diag ht, (h.repIsFlagged.uni v).2, map_one, one_mul, mul_one] at this
    exact (c.wild v w g m i).trans this
  obtain ⟨q, k⟩ := exists_poly h dp ⟨v, w⟩ m
  rw [c.tame ⟨v, w⟩ g m q k, e, GPt.χ, ← diag_pol ht, k]; rfl

variable (large : S.Large) (s : IsSeedAt S P 𝔰)
include large s

theorem sep (v : Tame S) : Function.Injective fun i => Ideal.Quotient.mk 𝔰 (P.χ i (frob v.1.1)) := .of_lt_imp_ne fun i l lt e => by
  obtain ⟨x, hx, sd, -⟩ := s.seed
  have := sd.prime
  have hw := S.mem_primes.1 v.1.2
  have c : S.Collides (S.ratios (RingHom.ker x) i l) v.1.1.place := fun g m => by
    change (x.pull (S.glob i / S.glob l)).zp _ = 0
    rw [ArtinAllFields.Pt.zp_eq_self_of_padicInt, map_sub, map_one, sub_eq_zero, ← ArtinAllFields.Pt.coe_chr, Units.val_eq_one, x.chr_pull]
    refine (map_div x.chr (S.glob i (S.toCl g)) (S.glob l (S.toCl g))).trans (div_eq_one.2 (Units.ext ?_))
    obtain ⟨q, k⟩ := exists_poly h dp v (g := g) m
    simp only [hx, GPt.χ] at e ⊢
    rw [← k]; simp only [diag_pol fun j => Ideal.Quotient.eq_zero_iff_mem.2 (s.t j), e]
  obtain ⟨k, -, lk, un⟩ := sd.seed l (by omega)
  obtain rfl := un i lt (BaseChange₃.zeta_mem_of_collides ((BaseChange₃.exists_deep large.toFull).imp fun _ a => ⟨a.1, a.2.1.not_mem_pPlaces⟩)
    (by rw [Ideal.mem_comap, map_natCast]; exact sd.eis_le p_mem_eis) hw c)
  exact lk.free _ hw c

theorem centre [IsCNL R] [IsDomain R] [IsLocalHom f] (k : RingHom.ker f = 𝔰) (c : Chars P f (ch x)) (sm : ∀ i a, ch x i a - 1 ∈ maximalIdeal R)
    (e : ∀ (v : Tame S) i, ch x i v.φ = f (P.χ i (frob v.1.1))) : (∀ g i, f (P.χ i g) = x.chr (S.glob i (S.toCl g))) ∧
    S.IsSeedPt (RingHom.ker x) ∧ S.IsChain (S.ratios (RingHom.ker x)) ∧ S.IsRegularPt (RingHom.ker x) := by
  obtain ⟨y, hy, sd⟩ := s.seed
  have hp : (p : R) ∈ maximalIdeal R := map_natCast f p ▸ map_nonunit f _ h.p_mem
  have := ArtinSoluble.PComplete.of_mem _ hp
  have eq : y.map (Ideal.Quotient.lift 𝔰 f k.ge) = x.zp := by
    have z : ch x.zp = ch x := by ext; simp [ch]
    refine pt_ext hp (z ▸ sm) ((padicIntHom_unique _).trans (padicIntHom_unique _).symm) fun i => EisensteinLadder.FlagFilling.hom_ext fun v g m => ?_
    rw [z, c.diag h dp (fun j => k.ge (s.t j)) e v m]
    have := IU_le_ker_iff.1 ((IU_le_eis_ideal i).trans sd.1.eis_le) (S.loc v.1.place g / S.sec (S.toCl g))
      (show S.art _ = 1 by rw [_root_.map_div, (BaseChange₃.hypU_of_full large.toFull).artin_section, S.artin_loc (S.mem_primes.1 v.2) g m, div_self'])
    rw [_root_.map_div, _root_.map_div, div_eq_one] at this
    exact congrArg (Ideal.Quotient.lift 𝔰 f k.ge) ((congrArg Units.val this).trans (hy g i))
  refine ⟨fun g i => by rw [← x.character_padicIntPoint, ← eq, y.coe_chr_map, hy]; rfl, isSeedPt_and_isChain_and_isRegularPt ?_⟩
  rwa [← eq, ArtinAllFields.Pt.map, RingHom.ker_comp_of_injective _ (RingHom.lift_injective_of_ker_le_ideal 𝔰 (f := f) k.ge k.le)]

omit h dp large in
theorem seed_p : (p : Λ) ∈ 𝔰 := by
  obtain ⟨y, -, sd, -⟩ := s.seed
  rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa using sd.eis_le p_mem_eis

theorem exists_at_over (f1 : F.F1) {B : Type} [CommRing B] [IsCNL B] [IsCNL R] (φ : Λ →+* B) (ι : O →+* B) [IsLocalHom φ] [IsLocalHom ι] (f : B →+* R)
    (cm : (maximalIdeal R).comap (f.comp φ) = 𝔰) : ∃ (Z : Type) (_ : CommRing Z) (_ : IsCNL Z) (_ : Algebra Z R) (j : B →+* Z) (x : ArtinAllFields.Pt O (S.Tor (n + 1)) Z),
      IsLocalHom j ∧ (algebraMap Z R).comp j = f ∧ x.comp (algebraMap O _) = j.comp ι ∧ Chars P (j.comp φ) (ch x) ∧
      (∀ i a, ch x i a - 1 ∈ maximalIdeal Z) ∧ At Z P (f.comp φ) (x.map (algebraMap Z R)) := by
  have inj (v : Tame S) : Function.Injective fun i => residue R (f.comp φ (P.χ i (frob v.1.1))) := fun i l e =>
    sep h dp large s v (Ideal.Quotient.eq.2 (cm.le (by rw [Ideal.mem_comap, map_sub]; exact Ideal.Quotient.eq.1 e)))
  choose r sp res using fun v : Tame S => exists_split (t := f.comp φ ∘ P.t) (y := (P.x (frob v.1.1)).y.map (f.comp φ))
    (fun j => (residue_eq_zero_iff _).2 (cm.ge (s.t j))) (inj v)
  have rt (v : Tame S) : (P.mat (frob v.1.1)).charpoly.map (f.comp φ) = ∏ i, (X - C (r v i)) := by rw [← Matrix.charpoly_map, GPt.mat, map_toMat, (sp v).roots]
  obtain ⟨Z, _, _, j, g, z, _, ig, rfl, hz⟩ := exists_adjoin (N := n + 1) f (fun a : Tame S × _ => r a.1 a.2) fun (v, i) =>
    ⟨(P.mat (frob v.1.1)).charpoly.map φ, (Matrix.charpoly_monic _).map _,
      by rw [eval₂_map, ← eval_map, rt, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp),
      by rw [Polynomial.map_map, ← Matrix.charpoly_map, GPt.mat, map_toMat, res_y h]; simp [Matrix.charpoly_one]⟩
  obtain ⟨ψ, c, sm, fr⟩ := exists_chars (j.comp φ) h dp (r := fun v i => z (v, i)) (fun _ _ => (hz _).2) (fun v q q' e i => ig <| by
    obtain ⟨k, -, H⟩ := (sp v).flag
    rw [hom_eval₂, hom_eval₂, (hz _).1, ← eval_map, ← eval_map, ← RingHom.comp_assoc, ← (H _ ⟨_, 0⟩ rfl).2, ← (H _ ⟨_, 0⟩ rfl).2, ← map_pol, ← map_pol, e])
    fun v => Polynomial.map_injective g ig (by rw [Polynomial.map_map, ← RingHom.comp_assoc, rt]; simp [Polynomial.map_prod, hz])
  obtain ⟨x, lx, ax, rfl⟩ := exists_pt (by rw [← map_natCast (j.comp φ)]; exact map_nonunit _ _ h.p_mem) (j.comp ι) sm
  obtain rfl : r = fun v i => g (ch x i v.φ) := by simp only [fr, hz]
  obtain ⟨C, _, _, q, _, kq, -, dom⟩ := exists_quot (Ideal.IsPrime.ne_top' (I := (maximalIdeal R).comap g))
  have := dom inferInstance
  obtain ⟨dg, sd⟩ := centre h dp large s (f := q.comp (j.comp φ)) (x := x.map q) (by rw [← RingHom.comap_ker, kq]; exact cm) (c.map q)
    (fun i a => by have := map_nonunit q _ (sm i a); rwa [map_sub, map_one] at this)
    fun v i => (RingHom.sub_mem_ker_iff q).1 (kq.ge (by rw [Ideal.mem_comap, map_sub]; exact Ideal.Quotient.eq.1 (res v i)))
  rw [show RingHom.ker (x.map q) = (x.map g).centre from congrArg (Ideal.comap x) kq] at sd
  rw [RingHom.comp_assoc]
  let _ := g.toAlgebra
  refine ⟨Z, _, ‹_›, g.toAlgebra, j, x, ‹_›, rfl, ax, c, sm, c.map g, ⟨f1, dp, large, sd.1, sd.2.1⟩, sd.2.2,
    ⟨x, lx, fun μ => by rw [x.map_apply, RingHom.algebraMap_toAlgebra, sub_self]; exact not_isUnit_zero⟩,
    h.repIsFlagged.map (j.comp φ) (by simp only [ringJacobson_eq_maximalIdeal]; exact map_nonunit _) _ fun _ => rfl,
    ⟨fun j => cm.ge (s.t j), ?_, fun v w a m i => by rw [P.δ_map]; exact ((c.map g).wild v w a m i).symm, fun v m w => ?_, fun a i => ?_⟩,
    fun v i l e => inj v ((res v i).symm.trans (e.trans (res v l)))⟩
  · obtain ⟨d, nd, H⟩ := s.span
    have u : IsUnit (g.comp (j.comp φ) d) := not_not.1 fun m => nd (cm.le m)
    generalize g.comp (j.comp φ) = f at u
    have k {m} (a : m ∈ Submodule.span Λ (.range fun g => (P.x g).y)) : m.map f ∈ Submodule.span R (.range fun g => ((P.map f).x g).y) := by
      induction a using Submodule.span_induction with
      | mem _ m => obtain ⟨g, rfl⟩ := m; exact Submodule.subset_span ⟨g, rfl⟩
      | zero => simp
      | add _ _ _ _ a b => rw [Matrix.map_add _ f.map_add]; exact add_mem a b
      | smul _ _ _ a => rw [Matrix.map_smul' _ _ _ f.map_mul]; exact Submodule.smul_mem _ _ a
    refine top_unique ((Matrix.stdBasis R _ _).span_eq.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun (i, l) => (Submodule.smul_mem_iff_of_isUnit _ u).1 ?_)))
    simpa [Matrix.stdBasis_eq_single] using k (H (.single i l 1))
  · refine (sp ⟨⟨v, m⟩, w⟩).flag.imp fun k => .imp_right fun H a ha => ?_
    obtain ⟨u, e⟩ := exists_poly h dp ⟨⟨v, m⟩, w⟩ ha
    exact (H _ _ (e.map (g.comp (j.comp φ)))).imp_right fun d i => (d i).trans ((eval_map ..).trans ((c.map g).tame ⟨⟨v, m⟩, w⟩ a ha u e i).symm)
  · have := kq.le ((RingHom.sub_mem_ker_iff q).2 (dg a i))
    rwa [Ideal.mem_comap, map_sub] at this

variable (O) in
theorem exists_at [FFinite p Λ] (f1 : F.F1) : ∃ (Z R : Type) (_ : CommRing Z) (_ : IsCNL Z) (_ : CommRing R) (_ : IsCNL R) (_ : Algebra Z R) (j : Λ →+* Z) (g : Z →+* R)
    (x : ArtinAllFields.Pt O (S.Tor (n + 1)) Z), IsLocalHom j ∧ (g.comp j).Flat ∧ (maximalIdeal R).comap (g.comp j) = 𝔰 ∧ Chars P j (ch x) ∧
      (∀ i a, ch x i a - 1 ∈ maximalIdeal Z) ∧ At Z P (g.comp j) (x.map g) := by
  have := s.prime
  obtain ⟨B, R, _, _, _, _, φ, ι, f, _, _, fl, cm⟩ := exists_stalk O 𝔰 (seed_p s)
  obtain ⟨Z, _, _, _, j, x, _, rfl, -, H⟩ := exists_at_over h dp large s f1 φ ι f cm
  exact ⟨Z, R, _, ‹_›, _, ‹_›, ‹_›, j.comp φ, algebraMap Z R, x, inferInstance, fl, cm, H⟩

end ArtinAllFields.EF.Sh.ChartCharacters

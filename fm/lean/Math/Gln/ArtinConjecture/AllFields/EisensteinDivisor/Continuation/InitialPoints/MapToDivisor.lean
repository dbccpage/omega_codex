import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Above
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.InitialPoints₂
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R k σ : Type} [CommRing O] [IsCoef p O] [CommRing A] [CommRing R]
  {Th : Theory E O} {S T : F.Lev} {n : ℕ} {b : Frame F} [Field k] [Fintype σ]

section int
variable [PComplete p R]

theorem int_of {f} (h : T.IsFn f) (g) : T.int (of R (T.toCl g)) f = padicIntHom p R (f g) := by
  obtain ⟨c, rfl⟩ := h
  rw [int_comp, measureIntegral_of c.continuous]; rfl

variable (T R) in
theorem exists_ev : ∃ e : Iwasawa R T.LevelClassGroup →ₐ[R] R, (∀ μ, e μ = aug R _ μ + F.q * T.int μ F.dε) ∧
    (∀ g, e (of R (T.toCl g)) = padicIntHom p R (F.ε g)) ∧ tors R _ ≤ RingHom.ker e := by
  obtain ⟨l, hl⟩ : ∃ l : Iwasawa R T.LevelClassGroup →ₗ[R] R, ∀ μ, l μ = aug R _ μ + F.q * T.int μ F.dε :=
    ⟨(aug R T.LevelClassGroup).toLinearMap + (F.q : R) • (⟨⟨(T.int · F.dε), fun _ _ => moment_add_left _ _ isFn_dε.continuous⟩,
      fun _ _ => moment_smul_left _ isFn_dε.continuous _⟩ : Iwasawa R T.LevelClassGroup →ₗ[R] R), fun _ => rfl⟩
  have o (g) : l (of R (T.toCl g)) = padicIntHom p R (F.ε g) := by rw [hl, int_of isFn_dε, F.ε_eq]; simp
  refine ⟨.ofLinearMap l (by simpa using o 1) fun _ _ => by simp only [hl, int_dε_mul, map_mul]; ring, hl, o, augIdeal_le.2 fun c hc => ?_⟩
  obtain ⟨y, y1, -, -, y2, -⟩ := F.exists_cyc
  obtain ⟨φ, hφ⟩ := T.mem_homs_iff.1 (y1 T)
  rw [RingHom.sub_mem_ker_iff, ← T.toCl_out c]
  refine (o _).trans (.trans ?_ (map_one _).symm)
  rw [(y2 _).1 (by rw [hφ, T.toCl_out, (φ.isOfFinOrder hc).eq_one']; rfl)]; simp

def dd (π : R →+* k) (r : σ → k) (a : σ → T.H) (μ : Iwasawa R T.LevelClassGroup) : k := ∑ i, r i * π (T.der μ (T.kummerClass (a i)))

variable (π : R →+* k) (r : σ → k) {a : σ → T.H} (hU : T.HasSplitArtinAndInjectiveUnits) (ha : ∀ i, a i ∈ T.U₀)
include hU ha

theorem dd_mem_der [CharP k p] : dd π r a ∈ Der (π.comp (aug R T.LevelClassGroup).toRingHom) ∅ := by
  refine ⟨fun μ ν => ?_, fun μ ν => ?_, by simp⟩ <;> simp only [dd, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun i _ => ?_ <;> have m := (BaseChange₃.isKummer_kummerClass_of_hypU hU (ha i).1).1
  · rw [← mul_add, ← map_add]; exact congrArg (r i * π ·) (moment_add_left _ _ (isFn_val m).continuous)
  · have := map_dvd π (der_mul μ ν m)
    simp only [map_natCast, CharP.cast_eq_zero, zero_dvd_iff, map_sub, map_add, map_mul] at this
    change _ = π (aug R _ μ) * _ + π (aug R _ ν) * _
    linear_combination r i * this

theorem aux_statement_of_hypotheses (g) (c : R) : dd π r a (of R (T.toCl g) * algebraMap R _ c) = (∑ i, r i * (T.kummerClass (a i) g).val) * π c := by
  rw [Finset.sum_mul, mul_comm, ← Algebra.smul_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m := isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU hU (ha i).1).1
  rw [Fld.Lev.der, Fld.Lev.int, moment_smul_left _ m.continuous, ← Fld.Lev.int, int_of m, map_natCast, map_mul, map_natCast]; ring

theorem dd_mapCoeff [PComplete p A] (f : A →+* R) (μ) : dd π r a (mapCoeff _ f μ) = dd (π.comp f) r a μ :=
  Finset.sum_congr rfl fun i _ => congrArg (r i * π ·) (map_int μ (isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU hU (ha i).1).1) f).symm

theorem exists_ideal_mem_iff_dd_eq_zero [CharP k p] : ∃ J, tors R T.LevelClassGroup ≤ J ∧ ∀ μ, aug R _ μ = 0 → (μ ∈ J ↔ dd π r a μ = 0) := by
  obtain ⟨d1, d2, -⟩ := dd_mem_der π r hU ha
  let D := AddMonoidHom.mk' _ d1
  refine ⟨⟨⟨⟨{μ | aug R _ μ = 0 ∧ dd π r a μ = 0}, fun u v => by simp [d1, u.1, u.2, v.1, v.2]⟩, map_zero _, D.map_zero⟩,
    fun c μ u => ⟨by simp [u.1], by simp [d2, u.1, u.2]⟩⟩, augIdeal_le.2 fun c hc => ⟨by simp, (D.map_sub _ _).trans ?_⟩, fun _ => and_iff_right⟩
  have (c : T.LevelClassGroup) (hc : IsOfFinOrder c) : D (of R c) = 0 := by
    have := aux_statement_of_hypotheses π r hU ha (T.out c) 1
    rw [T.toCl_out] at this
    simpa [D, fun i => (ha i).2 (T.out c) (by rwa [T.toCl_out])] using this
  rw [this c hc, ← map_one (of R (G := T.LevelClassGroup)), this 1 .one, sub_zero]
end int

variable [IsLocalRing R]

variable (Th b) in
structure Model (P : GPt F (n + 1) A) (f : A →+* R) (x : Pt O (T.Tor (n + 2)) R) : Prop where
  part : Th.ComplexesTheorems
  ih : Th.IsGalois T n
  f1 : F.F1
  deep : T.IsDeep
  large : T.Large
  loc : IsLocPt b T P
  t : P.t (.last n) = 0
  cont : ∃ x₀ : Pt O (T.Tor (n + 2)) A, IsLocalHom x₀ ∧ ∀ μ, x μ = f (x₀ μ)
  near : T.Near x
  chain : T.IsChain (T.ratios (x.pull (T.trunc _)).centre)
  tors : tors O _ ≤ RingHom.ker x
  above : (P.map f).Above x
  last : ∀ a g, T.art a = T.toCl g → x.chr (T.emb (.last _) a) = (P.map f).χ (.last _) g
  unit : ∀ w ∈ T.primes, Deep w → IsUnit ((P.map f).quot (frob w) - 1)

theorem exists_model {𝒜 : Base O (n + 1) b S} {f : 𝒜.A →+* R} {x : Pt O (T.Tor (n + 2)) R} (h : 𝒜.Sends f x) (part : Th.ComplexesTheorems) (ih : Th.IsGalois T n)
    (le : S ≤ T) (ok : Ok (n + 1) b T) (large : T.Large) (near : T.Near x) (chain : T.IsChain (T.ratios x.centre))
    (spans : (𝒜.P.map ((residue R).comp f)).Spans) (cone : f (𝒜.P.t (Fin.last n)) = 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (_ : PerfectField (ResidueField A)) (P : _) (g : A →+* R), Model Th b P g x ∧ P.map g = 𝒜.P.map f := by
  have hs := sep h le ok near.seed.seed
  obtain ⟨A, _, _, j, _, g, fin, inj, e, x₀⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (j : 𝒜.A →+* A) (_ : IsLocalHom j) (g : A →+* R), j.Finite ∧
      Function.Injective g ∧ (𝒜.P.map j).map g = 𝒜.P.map f ∧ ∃ x₀ : Pt O (T.Tor (n + 2)) A, IsLocalHom x₀ ∧ ∀ μ, x μ = g (x₀ μ) := by
    obtain ⟨B, _, _, j, g, δ, fin, rfl, -, sm, rfl⟩ := h.torus
    have : IsLocalHom j := ((local_hom_TFAE j).out 5 1).1 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' j fin.to_isIntegral _))
    have := IsLocalHom.of_surjective _ g.rangeRestrict_surjective
    have : IsLocalHom (Pt.ofChr (j.comp (algebraMap O _)) δ) := ((local_hom_TFAE _).out 4 1).1 (by
      rw [Iwasawa.maximalIdeal_eq]
      refine sup_le (Ideal.map_le_of_le_comap fun o ho => ?_) (augIdeal_le.2 fun a _ => ?_)
      · rw [Ideal.mem_comap, Ideal.mem_comap, Pt.ofChr_algebraMap]; exact map_nonunit _ o ho
      · rw [Ideal.mem_comap, map_sub, map_one, Pt.ofChr_of _ ⟨_, inferInstance, p_mem_of_local (j.comp 𝒜.ι), sm⟩]; exact sm a)
    exact ⟨g.range, _, isCNL_of_surjective_of_nontrivial _ g.rangeRestrict_surjective, g.rangeRestrict.comp j, inferInstance, g.range.subtype,
      (RingHom.Finite.of_surjective _ g.rangeRestrict_surjective).comp fin, Subtype.val_injective, rfl,
      g.rangeRestrict.comp (Pt.ofChr (j.comp (algebraMap O _)) δ), inferInstance, fun _ => rfl⟩
  refine ⟨A, _, ‹_›, ?_, 𝒜.P.map j, g, ⟨part, ih, ok.base.f1, ok.deep, large, (locPt 𝒜 le).map j,
    inj ((congrFun (congrArg GPt.t e) (.last n)).trans (cone.trans g.map_zero.symm)), x₀, near, fun i l s => by rw [Pt.centre_pull, ratios_trunc]; exact chain _ _ s,
    ((locPt 𝒜 le).torus_det ok.deep h.torus).1, ?_, ?_, ?_⟩, e⟩
  · algebraize [j]
    have : IsLocalHom (algebraMap 𝒜.A A) := ‹_›
    exact Algebra.IsAlgebraic.perfectField (ResidueField 𝒜.A)
  all_goals rw [e]
  · exact above h le ok.deep hs (part.hypU large) spans
  · exact fun a g => chr_eq h le ok.deep hs (.id R) _ (omul_last_last (t := (𝒜.P.map f).t) cone)
  · intro w m d
    rw [show 𝒜.P.map f = (upt _ b S).map (f.comp 𝒜.ι) from rfl, Tm.map_quot, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact (residue_ne_zero_iff_isUnit _).1 (Tm.det_ne (pt_le h.le) fun i l ne => (hs w m d ne).map (residue R))

namespace Model
variable [IsCNL A] [IsNoetherianRing R] {P : GPt F (n + 1) A} {f : A →+* R} {x : Pt O (T.Tor (n + 2)) R} (h : Model Th b P f x)
include h

theorem t' : (P.map f).t (.last n) = 0 := (congrArg f h.t).trans f.map_zero

theorem above' : ((P.trunc b).map f).Above (x.pull (T.trunc _)) := GPt.trunc_map (b := b) P f ▸
  above_trunc h.above h.t' fun v => ⟨fun i l o => by simp [(h.loc.uni v).1 i l o], fun i => by simp [(h.loc.uni v).2]⟩

theorem fills : Th.IsPointOfSheet (x.pull (T.trunc _)) ∧ Th.Matches (x.pull (T.trunc _)) ((P.trunc b).map f) := by
  obtain ⟨x₀, _, e⟩ := h.cont
  have L := h.part.atLevel h.large n
  have (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C) [IsLocalHom q] :=
    letI := (q.comp f).toAlgebra
    h.ih.fills A ((x.pull (T.trunc _)).map q) (((P.trunc b).map f).map q) (by rw [Pt.centre_map]; exact h.near.trunc.seed)
      (by rw [Pt.centre_map]; exact h.chain)
      ⟨x₀.pull (T.trunc _), ⟨fun μ u => .of_map (push O (T.trunc _)) _ (.of_map x₀ _ u)⟩, fun μ => by
        change ¬ IsUnit (q (x _) - q (f (x₀ _))); rw [e]; simp⟩
      ((h.loc.trunc h.t).toIsFlagged.map (.id A) le_rfl (q.comp f) fun _ => rfl) (above_map h.above' q)
  refine ⟨⟨h.near.trunc, bot_unique (AdicCompletionLimits.ideal_le_of_artinian_localHom fun C _ _ _ q _ _ => ?_)⟩, fun w hw φ fr => AdicCompletionLimits.polynomial_eq_of_artinian_localHom fun C _ _ _ q _ => ?_⟩
  · rw [← L.sheet_map _ q h.near.trunc (this C q).1.near, (this C q).1.eq_bot]
  · rw [← L.hecke_map _ q h.near.trunc (this C q).1 w hw, (this C q).2 w hw φ fr, GPt.mat_map, Matrix.charpolyRev, Matrix.charpolyRev,
      ← Polynomial.coe_mapRingHom, RingHom.map_det, map_sub, map_one]
    exact congrArg (fun M => Matrix.det (1 - M)) (Matrix.ext fun _ _ => by simp)

variable [PComplete p R] {𝔰 : Ideal (T.𝔸 O (n + 1))} {θ : T.BoundedMeasures 𝔰} (katz : Th.IsKatz θ) (h𝔰 : (x.pull (T.trunc _)).centre ≤ 𝔰)
include katz h𝔰

theorem xi [PComplete p A] {M : MatRep F.G (Fin (n + 1)) (Iwasawa A T.LevelClassGroup)} (rep : M.IsRep (Iwasawa A T.LevelClassGroup) T.set)
    (hM : ∀ g i l, M g i l = of A (T.toCl g) * algebraMap A _ (P.quot g i l)) {Δ} (hΔ : M.selmerDetIdeal (Iwasawa A T.LevelClassGroup) T.set (T.set \ E.P) = .span {Δ})
    {J} (hJ : ArtinAllFields.tors R T.LevelClassGroup ≤ J) : θ.L x ∈ J ↔ mapCoeff _ f Δ ∈ J := by
  suffices ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : Iwasawa R T.LevelClassGroup →+* C) [IsLocalHom q], J ≤ RingHom.ker q →
      (q (θ.L x) = 0 ↔ q (mapCoeff _ f Δ) = 0) from
    ⟨fun m => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ l => (this C q l).1 (l m), fun m => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ l => (this C q l).2 (l m)⟩
  intro C _ _ _ q _ l
  have : IsCNL (Iwasawa A T.LevelClassGroup) := {}
  let _ := (q.comp (mapCoeff T.LevelClassGroup f)).toAlgebra
  obtain ⟨x₀, _, e⟩ := h.cont
  obtain ⟨y, hy⟩ : ∃ y, y = ((x.germ T.LevelClassGroup).pull (T.divTw T (n + 1))).map q := ⟨_, rfl⟩
  have y1 : y.fst = (x.pull (T.trunc _)).map (q.comp (algebraMap R _)) := by rw [hy]; exact congrArg (Pt.map · q) (Sheet.divTw_fst x)
  have y2 (c) : (y.snd.chr c).1 = q (algebraMap R _ (x.chr (T.glob (.last _) c⁻¹)).1) * q (of R c) := by
    rw [Pt.chr_pull, hy, Pt.coe_chr_map, Pt.chr_pull, show ContinuousMonoidHom.inr (T.Tor (n + 1)) T.LevelClassGroup c = (1, c) from rfl, Sheet.divTw_apply,
      Pt.coe_chr, Pt.germ_of, map_mul, map_one, one_mul, map_inv (T.glob _)]
  have ce : y.fst.centre = (x.pull (T.trunc _)).centre := by rw [y1, Pt.centre_map]
  have near : T.Near y.fst := .of_complete (by rw [ce]; exact h.near.trunc.seed)
  have key := h.ih.katz T (.refl _) (fun _ a c => (c a).elim) katz (Iwasawa A T.LevelClassGroup) y (((P.trunc b).map f).map (q.comp (algebraMap R _)))
    (by rw [y1] at near ⊢; exact h.part.on_map h.large h.fills.1 near) (ce.trans_le h𝔰) (by rw [ce]; exact h.chain) ?_ ?_
    ((h.loc.trunc h.t).toIsFlagged.map (algebraMap A _) (IsCont.jacobson_le _) ((q.comp (algebraMap R _)).comp f)
      fun a => congrArg q (mapCoeff_algebraMap f a).symm) (by rw [y1]; exact above_map h.above' _) (M.map (q.comp (mapCoeff T.LevelClassGroup f))) ?_
  · have ov := near.over (ce.trans_le h𝔰)
    rw [hy] at ov
    rw [rep.selmerDetIdeal_map (.xi F.le T.isLevel) (.id _) (q.comp (mapCoeff T.LevelClassGroup f)) fun _ => rfl, hΔ, Ideal.map_span, Set.image_singleton, hy,
      θ.val_map _ _ _ (Sheet.over_divTw h.near h𝔰) ov] at key
    exact Ideal.span_singleton_eq_bot.symm.trans (key.congr_left.trans Ideal.span_singleton_eq_bot)
  · have a₀ (μ) : aug A _ (x₀.germ T.LevelClassGroup μ) = x₀ (push O (.fst _ _) μ) := RingHom.congr_fun x₀.germ_aug μ
    have a₁ (μ) : aug R _ (x.germ T.LevelClassGroup μ) = x (push O (.fst _ _) μ) := RingHom.congr_fun x.germ_aug μ
    refine ⟨(x₀.germ T.LevelClassGroup).pull (T.divTw T _), ⟨fun μ u => ?_⟩, fun μ => ?_⟩
    · rwa [Iwasawa.isUnit_iff, Pt.pull_apply, a₀, isUnit_map_iff, isUnit_map_iff, isUnit_map_iff] at u
    · rw [hy, Pt.map_apply, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← map_sub, isUnit_map_iff, Iwasawa.isUnit_iff, map_sub, aug_mapCoeff,
        Pt.pull_apply, Pt.pull_apply, a₀, a₁, e, sub_self]
      exact not_isUnit_zero
  · refine y.snd.augIdeal_le_ker.2 fun c hc => Units.ext ?_
    rw [y2, x.augIdeal_le_ker.1 h.tors (T.glob _ c⁻¹) ((T.glob _).toMonoidHom.isOfFinOrder (IsOfFinOrder.inv hc)),
      (RingHom.sub_mem_ker_iff q).1 (l (hJ (of_sub_one_mem_augIdeal hc)))]
    simp
  · intro g
    rw [y2, show (x.chr (T.glob _ (T.toCl g)⁻¹)).1 = _ from h.last _ g⁻¹ (((h.part.hypU h.large).artin_section _).trans (map_inv _ _).symm),
      GPt.mat_map, GPt.mat_map]
    ext i l
    simp only [MatRep.map_apply, Matrix.map_apply, hM, show P.quot g = P.χ (.last _) g⁻¹ • (P.trunc b).mat g from rfl, Matrix.smul_apply,
      smul_eq_mul, RingHom.comp_apply, map_mul, mapCoeff_of, mapCoeff_algebraMap, GPt.χ_map]
    ring

omit katz h𝔰 in
theorem cone [PComplete p A] {C : Type} [CommRing C] [Algebra (Iwasawa A T.LevelClassGroup) C] (π : R →+* C) {M : MatRep F.G _ (Iwasawa A T.LevelClassGroup)}
    (rep : M.IsRep (Iwasawa A T.LevelClassGroup) T.set) (c : F.G → Iwasawa A T.LevelClassGroup) (hM : ∀ g i l, M g i l = c g * algebraMap A _ (P.quot g i l))
    (e : ∀ a, algebraMap (Iwasawa A T.LevelClassGroup) C (algebraMap A _ a) = π (f a)) (one : ∀ g, algebraMap _ C (c g) = 1) : Cone T b M ((P.map f).map π) :=
  ⟨h.deep, rep, ⟨_, h.loc.map (algebraMap A _), congrArg P.map (funext e)⟩, (congrArg π h.t').trans π.map_zero,
    fun g => by ext; simp [quot_map, hM, e, one], fun w m d => by rw [Tm.map_quot]; exact (h.unit w m d).map _⟩

theorem main [PerfectField (ResidueField A)] : aug R _ (θ.L x) = 0 ∧ F.q * T.int (θ.L x) F.dε = 0 ∧
    ∀ (k : Type) [Field k] [CharP k p] (π : R →+* k) (r r₀ : Fin 2 → k) (a : Fin 2 → T.H), (∀ i, a i ∈ T.U₀) → dd π r a (θ.L x) = 0 →
      dd π r₀ a (θ.L x) ≠ 0 → ∑ i, r i * π ((P.map f).lastTriple T (a i)) = 0 := by
  have : PComplete p A := .of_mem (maximalIdeal A) h.loc.p_mem
  have : IsCNL (Iwasawa A T.LevelClassGroup) := {}
  obtain ⟨M, rep, hM⟩ : ∃ M : MatRep F.G (Fin (n + 1)) (Iwasawa A T.LevelClassGroup), M.IsRep (Iwasawa A T.LevelClassGroup) T.set ∧
      ∀ g i l, M g i l = of A (T.toCl g) * algebraMap A _ (P.quot g i l) := by
    obtain ⟨ρ, e, rep, -⟩ := h.loc.toIsFlagged.exists_arrows h.t
    replace rep := rep h.loc.p_mem
    refine ⟨(ρ.map (algebraMap _ _)).twist ((univChar A T.LevelClassGroup).comp (ArtinSoluble.toCl F.G T.set).toMonoidHom),
      (rep.localHom _).twist_cl (isCont_char_iff.2 fun n => ?_), fun _ _ _ => by rw [← e]; rfl⟩
    obtain ⟨U, hU⟩ := adicCont_univChar T.LevelClassGroup (maximalIdeal A) (PComplete.mem_maximalIdeal p _) n
    rw [Iwasawa.maximalIdeal_eq]
    exact Filter.mem_of_superset U.mem_nhds_one hU
  obtain ⟨m, B, u, pr, hB⟩ := exists_selmerMatrix rep
  have xi (J) := h.xi katz h𝔰 rep hM hB (J := J)
  have z : aug R _ (mapCoeff _ f B.det) = 0 := by
    let _ := ((aug R T.LevelClassGroup).toRingHom.comp (mapCoeff _ f)).toAlgebra
    have al (μ) : algebraMap _ R μ = aug R T.LevelClassGroup (mapCoeff _ f μ) := rfl
    obtain ⟨u, s, H⟩ := exists_arrowsBy rep pr
    exact (h.cone (.id R) rep _ hM (by simp [al]) (by simp [al])).det_col h.above.span H
  have z₂ : aug R _ (θ.L x) = 0 := (xi (RingHom.ker (aug R T.LevelClassGroup)) (augIdeal_le.2 (by simp))).2 z
  refine ⟨z₂, ?_, fun k _ _ π r r₀ a ha d d₀ => ?_⟩
  · obtain ⟨e, e1, e2, e3⟩ := exists_ev R T
    let _ := (e.toRingHom.comp (mapCoeff _ f)).toAlgebra
    have al (μ) : algebraMap _ R μ = e (mapCoeff _ f μ) := rfl
    obtain ⟨χ, hχ⟩ : ∃ χ : F.G →* (Iwasawa A T.LevelClassGroup)ˣ, ∀ g, (χ g).1 = padicIntHom p _ (F.ε g⁻¹) :=
      ⟨(Units.map (padicIntHom p _).toMonoidHom).comp F.ε⁻¹, fun g => by rw [map_inv F.ε]; rfl⟩
    have rep' := rep.twist (χ := χ) (by
      simp only [hχ, F.ε_eq]
      exact IsCont.padic rep.p_mem _ (by have := F.continuous_dε; fun_prop)) fun g ⟨w, hw, hg⟩ => Units.ext (by
      obtain ⟨y, y1, -, -, y2, -⟩ := F.exists_cyc
      simp [hχ, (y2 g).1 ((T.mem_homs_padic.1 (y1 T)).2.2 w hw g hg)])
    obtain ⟨u, s, H⟩ := exists_arrowsBy_dual rep' (fun g => by rw [MatRep.twist_apply, smul_smul, hχ, ← map_mul]; simp) pr
    have := (h.cone (.id R) rep' (fun g => χ g * of A (T.toCl g)) (by simp [hM, mul_assoc]) (by simp [al]) fun g => by
      rw [map_mul, hχ, map_padicIntHom₂, al, mapCoeff_of, e2, ← map_mul]; simp).det_row h.above.span H
    rw [Matrix.det_transpose] at this
    replace := (xi _ e3).2 this
    rwa [RingHom.mem_ker, e1, z₂, zero_add] at this
  have : PerfectField (ResidueField (Iwasawa A T.LevelClassGroup)) :=
    .of_ringEquiv (.ofBijective (ResidueField.map (algebraMap A _)) ⟨RingHom.injective _, residue_surjective.forall.2 fun x =>
      ⟨residue _ (aug _ _ x), by
        rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
        exact fun h => by simpa using h.map (aug A T.LevelClassGroup)⟩⟩)
  let _ := ((π.comp f).comp (aug A T.LevelClassGroup).toRingHom).toAlgebra
  have al (μ) : algebraMap _ k μ = π (f (aug A T.LevelClassGroup μ)) := rfl
  have hU := h.part.hypU h.large
  have tr (r) : dd π r a (θ.L x) = 0 ↔ dd (π.comp f) r a B.det = 0 := by
    obtain ⟨J, l, H⟩ := exists_ideal_mem_iff_dd_eq_zero π r hU ha
    rw [← H _ z₂, xi J l, H _ z, dd_mapCoeff _ _ hU ha]
  rw [← (h.cone π rep _ hM (by simp [al]) (by simp [al])).triple_eq h.f1 h.large.l1 pr r a (fun i => (ha i).1) (dd_mem_der (π.comp f) r hU ha)
    (dd_mem_der (π.comp f) r₀ hU ha) ((tr r).1 d) (mt (tr r₀).2 d₀) fun g => by ext; rw [Matrix.map_apply, hM, aux_statement_of_hypotheses _ _ hU ha]; simp [hM, al]]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [Tm.lastTriple_eq, Tm.lastTriple_eq, map_sum]
  exact Finset.sum_congr rfl fun v _ => (Tm.term_map _ π ((h.deep _ (T.mem_primes.1 v.2)).imp_right fun d =>
    (Matrix.isUnit_iff_isUnit_det _).1 (h.unit _ v.2 d)) _).symm

omit katz h𝔰 in
theorem on [PerfectField (ResidueField A)] (flat : (p : R) ∈ nonZeroDivisors R) :
    Th.IsPointOfSheet x ∧ T.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker x ∧ (P.map f).Above x ∧ Th.Matches x (P.map f) := by
  have L := h.part.atLevel h.large n
  obtain ⟨θ, katz⟩ := L.exists_katz _ h.near.trunc.seed
  obtain ⟨z₂, z₁, -⟩ := h.main katz le_rfl
  obtain ⟨e, -, q⟩ := F.q_spec
  rw [q, Nat.cast_pow, mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem flat e)] at z₁
  have iu : T.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker x := IU_le_ker_iff.2 fun a ha => Units.ext (by
    rw [h.last a 1 (by rw [map_one]; exact ha)]; simp [GPt.χ, h.loc.one])
  have on : Th.IsPointOfSheet x := ⟨h.near, bot_unique (le_sup_left.trans ((h.part.sheet_sup_globalCharacterIdeal h.large h.near katz le_rfl).le.trans (by
    rw [h.fills.1.eq_bot, z₁, z₂, (Ideal.map_eq_bot_iff_le_ker _).2 (sup_le iu h.tors)]; simp)))⟩
  refine ⟨on, iu, h.above, fun w hw φ fr => ?_⟩
  rw [(L.eis x on iu).2 w hw φ fr, h.fills.2 w hw φ fr, show (x.chr (T.glob _ (T.toCl φ))).1 = _ from h.last _ φ ((h.part.hypU h.large).artin_section _)]
  exact (charpolyRev_top h.t' ((P.map f).x φ).y).symm

end Model
end ArtinAllFields.EisensteinContinuation₃.InitialPoints₂

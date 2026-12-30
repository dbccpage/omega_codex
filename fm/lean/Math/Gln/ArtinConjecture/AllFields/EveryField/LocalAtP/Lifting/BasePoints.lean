import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.Polydisc
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Summands
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.FreenessAtPrimes
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.JetLifting
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Filter
variable {p n a : ℕ} [Fact p.Prime] {O R G : Type} [CommRing O] [IsScal p O] [CommRing R] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {𝔠 : Cond D.K}
  {𝔭 𝔮 : Ideal (PlainUniversalRing O D Empty n)} {𝔶 𝔶' : Ideal (𝒰 O D.K n)} {X Y : Set (WildPrime D.K)}

theorem spans_iff {f : G → Mat n R} {I : Ideal R} (q : I.IsPrime) :
    SpansAt f ⊤ I ↔ ∃ g : Fin (n + 1) × Fin (n + 1) → G, (Matrix.of fun a b => f (g b) a.1 a.2).det ∉ I := by
  refine ⟨fun h => ?_, fun ⟨g, h⟩ => ⟨_, h, fun y _ => Submodule.mem_sup_left (Submodule.span_mono (Set.range_comp_subset_range g f) ?_)⟩⟩
  · have sp := (ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness.spans_field q h (Lo.frac I) fun _ => (Lo.frac_zero I).1).ge
    let s := Matrix.stdBasis (FractionRing (R ⧸ I)) (Fin (n + 1)) (Fin (n + 1))
    obtain ⟨b, h⟩ : ∃ b : Module.Basis (Fin (n + 1) × Fin (n + 1)) (FractionRing (R ⧸ I)) _, ∀ i, ∃ g, (f g).map (Lo.frac I) = b i :=
      ⟨(Module.Basis.ofSpan sp).reindex ((Module.Basis.ofSpan sp).indexEquiv s), fun i => Module.Basis.ofSpan_subset sp ⟨_, (Module.Basis.reindex_apply ..).symm⟩⟩
    choose g h using h
    refine ⟨g, fun m => (s.isUnit_det b).ne_zero ?_⟩
    rw [← (Lo.frac_zero I).2 m, RingHom.map_det, s.det_apply]
    have e : ∀ (K : Type) [CommRing K] (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1) × Fin (n + 1)),
        (Matrix.stdBasis K (Fin (n + 1)) (Fin (n + 1))).repr M i = M i.1 i.2 := fun _ _ _ _ => rfl
    exact congrArg Matrix.det (Matrix.ext fun i j => (e _ (b j) i).trans (congrFun₂ (h j).symm i.1 i.2))
  · refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨(Matrix.of fun a b => f (g b) a.1 a.2).cramer fun a => y a.1 a.2, Matrix.ext fun i k => ?_⟩
    simpa [Matrix.sum_apply, Matrix.mulVec, dotProduct, mul_comm, -Matrix.mulVec_cramer]
      using congrFun ((Matrix.of fun a b => f (g b) a.1 a.2).mulVec_cramer fun a => y a.1 a.2) (i, k)

theorem mem_plainSolutionIdeal {J : Type} [Fintype J] {d : Exp J n} {H r}
    (h : ∀ (B : Type) [CommRing B] [Algebra O B] (f : PlainUniversalRing O D J n →ₐ[O] B), IsPlainSolution d H B S ((uP O D J n).map f) → f r = 0) : r ∈ plainSolutionIdeal O d H S := by
  simp only [plainSolutionIdeal, Ser.cut, Ideal.mem_iInf]
  exact fun B _ _ _ f _ s => h B f (by rwa [uP, Pl.map_of])

theorem pall_le_comap_toK (h : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ 𝔮) : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ 𝔮.comap (toK O D Empty n) := (pall_le_comap_sup_ideal map_toK_eq_plain Lo.std.plainSolutionIdeal_le_comap_toK).trans (Ideal.comap_mono h)
theorem par_nil : IsPar ({} : Cond D.K) n := ⟨⟨by simp, by simp⟩, by simp, by simp, by simp⟩

section
variable (U : Lo.IsUnobstructedBasePoint 𝔭 X S)
include U

theorem sheet_locus : IsLocus 𝔭 {} S (parallelLocus 0 𝔭 {} S) := U.isLocus par_nil (empty_cond_ideal_le.trans (le_sup_right.trans (le_sup_left.trans U.core)))

theorem good_par (l : parallelLocus 0 𝔭 {} S ≤ 𝔮) : Good S (𝔮.comap (toK O D Empty n)) :=
  have h := sheet_locus U
  ⟨_, Ideal.comap_mono l, h.min.1.1.comap _, pall_le_comap_toK h.min.1.2, fun j => by rw [Ideal.mem_comap, f_t map_toK_eq_plain]; exact (h.t_mem j).1⟩

theorem core_lifts (b : Based S) (q : 𝔮.IsPrime) (ge : parallelDiagonalIdeal O 0 Y S ≤ 𝔮) (le : 𝔮 ≤ 𝔭) (v : DistinguishedWildPrimes D ⊆ Y) :
    core O n D S ≤ lifts S (𝔮.comap (toK O D Empty n)) ∧ (lifts S (𝔮.comap (toK O D Empty n))).IsPrime ∧ Lifts (lifts S (𝔮.comap (toK O D Empty n))) 𝔮 := by
  have fl := empty_cond_ideal_le.trans (le_sup_right.trans (le_sup_left.trans ge))
  obtain ⟨_, d, l, -, -, -, rfl⟩ := U.exists_diag par_nil (fl.trans le)
  refine ⟨sup_le (all_le (pall_le_comap_toK (le_sup_left.trans ge))) (Ideal.span_le.2 ?_), b.prime (q.comap _)
    (good_par U ((sat_le d (Lo.pall_le_pall_diag.trans l) le_rfl).trans (sat_le q (Lo.diag_le (le_sup_left.trans ge) fl) le)))⟩
  rintro _ ⟨w, m, g, i, rfl⟩
  rw [← f_δ map_plainToLadder, ← map_one (plainToLadder O D n), ← map_sub]
  refine Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ?_)
  rw [Ideal.mem_comap, map_sub, map_one, f_δ map_toK_eq_plain]
  exact ge (Ideal.mem_sup_right (Ideal.subset_span ⟨w, v m, g, i, rfl⟩))

theorem nice_par (b : Based S) (V : IsUnobstructed₃ 𝔶 S) (l : Lifts 𝔶 𝔭) (c : IsPar 𝔠 n) (le : 𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔭) :
    Nice (𝔠.locus 𝔶 S) (lifts S ((parallelLocus 0 𝔭 𝔠 S).comap (toK O D Empty n))) 𝔶 ∧ Lifts (lifts S ((parallelLocus 0 𝔭 𝔠 S).comap (toK O D Empty n))) (parallelLocus 0 𝔭 𝔠 S) := by
  obtain ⟨_, d, dg, le', av, -, rfl⟩ := U.exists_diag c le
  obtain ⟨q, ge⟩ := (U.isLocus c le).min.1
  have g := good_par U (U.mono c le par_nil empty_cond_ideal_le)
  exact ⟨b.nice V c.1 (q.comap _) g (pall_le_comap_toK ge) (d.comap _) (Ideal.comap_mono (sat_le d (Lo.pall_le_pall_diag.trans dg) le_rfl)) (pall_le_comap_toK dg)
    ((Ideal.comap_mono le').trans l.ge) ((f_avoids map_toK_eq_plain).2 av), (b.prime (q.comap _) g).2⟩

theorem family_par (b : Based S) (V : IsUnobstructed₃ 𝔶 S) (l : Lifts 𝔶 𝔭) (R : Type) [CommRing R] [IsCNL R] [Algebra O R] (s : 𝒰 O D.K n →ₐ[O] R) (P : PlainUniversalRing O D Empty n →ₐ[O] R)
    (ls : IsLocalHom s) (_ : IsLocalHom P) (hP : parallelLocus 0 𝔭 {} S ≤ RingHom.ker P) (hs : Cond.locus {} 𝔶 S ≤ RingHom.ker s) (e : s.comp (plainToLadder O D n) = P.comp (toK O D Empty n)) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra O C) (s' : 𝒰 O D.K n →ₐ[O] C) (P' : PlainUniversalRing O D Empty n →ₐ[O] C) (σ : C →ₐ[O] R),
      RingHom.ker P' = parallelLocus 0 𝔭 {} S ∧ Cond.locus {} 𝔶 S ≤ RingHom.ker s' ∧ s'.comp (plainToLadder O D n) = P'.comp (toK O D Empty n) ∧ σ.comp s' = s ∧ σ.comp P' = P := by
  obtain ⟨q, ge⟩ := (sheet_locus U).min.1
  obtain ⟨B, _, _, _, π, _, k, dom, univ⟩ := exists_quot Lo.std.isCNL_quotient_plainSolutionIdeal₂ (le_sup_left.trans ge) q.ne_top
  have := dom q
  obtain ⟨C, _, d, _, i, s', inj, h, ev⟩ := b.family (π.comp (toK O D Empty n)) (good_par U k.ge)
  obtain ⟨φ, _, rfl⟩ := univ P hP
  obtain ⟨σ, c, rfl⟩ := ev φ s ⟨ls, (V.nice ⟨par_nil.1, le_sup_right.trans (flag_core.trans V.ge)⟩).ge.trans hs, e⟩
  have k : RingHom.ker (i.comp π) = parallelLocus 0 𝔭 {} S := by rw [← k]; exact Ideal.ext fun _ => map_eq_zero_iff i inj
  exact ⟨C, _, d, _, s', _, σ, k, (nice_par U b V l par_nil (le_sup_right.trans (ge.trans (sheet_locus U).le))).1.ge.trans
    (lifts_le.2 ⟨h.le, fun a m => (AlgHom.congr_fun h.eq a).trans (k.ge m)⟩), h.eq, c, rfl⟩
end

theorem exists_base (h : IsPBase 0 A 𝔭 X) (v : DistinguishedWildPrimes D ⊆ X) : ∃ 𝔶, IsBase A 𝔶 ∧ Lifts 𝔶 𝔭 := by
  obtain ⟨S, U, b, lev, -⟩ := ((Lo.eventually_far_un h).and (far_based.and far_isLevel)).exists
  obtain ⟨ge, q, l⟩ := core_lifts U b h.prime U.core le_rfl v
  generalize lifts S (𝔭.comap (toK O D Empty n)) = 𝔶 at *
  have x (g i k) : Lo.frac 𝔭 (((uP O D Empty n).x g).y i k) = Lo.frac 𝔭 ((uP O D Empty n).r g i k) := (Lo.frac_eq 𝔭).2 <|
    U.smooth.mem (mem_plainSolutionIdeal fun _ _ _ f s => (RingHom.sub_mem_ker_iff f).2 (congrArg (·.y i k) (s.x g)))
  have tr (r) (m : plainToLadder O D n r ∈ 𝔶) : Lo.frac 𝔭 (toK O D Empty n r) = 0 := (Lo.frac_zero 𝔭).2 (l.le m)
  refine ⟨𝔶, ⟨q, ⟨⟨S, lev⟩, ge⟩, ?_, fun v m a b ne => ⟨frob v, frob_mem v, fun z => ne (h.indep v m ?_)⟩⟩, l⟩
  · obtain ⟨g, d⟩ := (spans_iff h.prime).1 h.spans
    refine (spans_iff q).2 ⟨fun a => ⟨⟨g a, D.Γ_le_K (g a).2⟩, (D.mem_Γ.1 (g a).2).2⟩, mt ?_ (mt (Lo.frac_zero 𝔭).1 d)⟩
    simpa only [Matrix.det_apply', map_sum, map_mul, map_prod, map_intCast, Matrix.of_apply, f_x map_plainToLadder, f_x map_toK_eq_plain, x]
      using tr (Matrix.of fun a b => ((uP O D Empty n).x ⟨g b, D.Γ_le_K (g b).2⟩).y a.1 a.2).det
  · have := tr (∏ i, ((uP O D Empty n).x (frob v)).y i i ^ a i - ∏ i, ((uP O D Empty n).x (frob v)).y i i ^ b i)
    simp only [map_sub, map_prod, map_pow, f_x map_plainToLadder, f_x map_toK_eq_plain, x, sub_eq_zero] at this
    exact this z

theorem akin (h : IsPBase 0 A 𝔭 X) (k : IsParallelAkin 0 A 𝔮 𝔭 Y) (v : DistinguishedWildPrimes D ⊆ Y) (b : IsBase A 𝔶) (b' : IsBase A 𝔶') (l : Lifts 𝔶 𝔮) (l' : Lifts 𝔶' 𝔭) : Akin A 𝔶 𝔶' := by
  obtain ⟨T, 𝔯, q, ge, le⟩ := k
  have fl {𝔶} (b : IsBase A 𝔶) : ∀ᶠ S in far A, Cond.all O n {} S ≤ 𝔶 := b.level.elim fun T h => (far_ge T.2).mono fun S l =>
    (sup_le_sup_right (sols_anti l) _).trans (flag_core.trans h)
  obtain ⟨S, U, b, ge, ⟨f, f'⟩, lev, -⟩ := ((Lo.eventually_far_un h).and (far_based.and ((Lo.far_core isAssociativeExponents_zero T ge).and (((fl b).and (fl b')).and far_isLevel)))).exists
  rw [le_inf_iff] at le
  obtain ⟨ge, q, -⟩ := core_lifts U b q ge le.2 v
  exact ⟨⟨S, lev⟩, _, q, ge, le_inf (lifts_le.2 ⟨f, (Ideal.comap_mono le.1).trans l.ge⟩) (lifts_le.2 ⟨f', (Ideal.comap_mono le.2).trans l'.ge⟩)⟩

theorem exists_chain (B : Bases O A) : ∃ 𝔜, B.Under 𝔜 := by
  choose y b l using fun a n => exists_base (B.isBase a n) fun _ => .inl
  exact ⟨⟨y, b, fun a n c k h => akin (B.isBase ..) (B.akin a n c k h) (fun _ => .inl) ((b a n).summand h) (b ..) (lifts_summand (l a n) h) (l ..)⟩, l⟩

theorem parallelDiagonalIdeal_le {J : Type} [Fintype J] {d : Exp J n} {I : Ideal (PlainUniversalRing O D J n)} :
    parallelDiagonalIdeal O d .univ S ≤ I ↔ plainSolutionIdeal O d D.F S ≤ I ∧ (∀ c : O, ¬ IsUnit c → algebraMap O _ c ∈ I) ∧ ∀ a, (uP O D J n).toLoc.co a ∈ I := by
  rw [parallelDiagonalIdeal, conditionSolutionIdeal, sup_assoc, sup_le_iff, sup_le_iff, Cond.ideal, Ideal.span_le, Ideal.span_le]
  refine and_congr_right fun l => ?_
  have ce (v g j) : ((uP O D J n).c v g).e j ∈ I := l (mem_plainSolutionIdeal fun _ _ _ _ s => congrFun (s.c_e v g) j)
  generalize (uP O D J n).toLoc = P at ce
  refine ⟨fun ⟨e, δ⟩ => ⟨fun c n => e (.modp c trivial n), ?_⟩, fun ⟨o, h⟩ => ⟨fun r e => ?_, fun r ⟨v, _, g, i, e⟩ => e ▸ h (.par (.δ v g i))⟩⟩
  · have δ (v g i) := δ ⟨v, trivial, g, i, rfl⟩
    rintro ((_ | ⟨v, g, i⟩) | j | ⟨v, g, ⟨i, k⟩ | j⟩)
    exacts [e .w, δ v g i, e (.zero j trivial), if h : i = k then by simpa [Loc.co, ElementCoordinate.val, h] using I.add_mem (e (.chr v g k)) (δ v g k)
      else by simpa [Loc.co, ElementCoordinate.val, h] using e (.cut v g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne h))), ce v g j]
  have off {v g i k} (n : i ≠ k) : (P.c v g).y i k ∈ I := by simpa [Loc.co, ElementCoordinate.val, n] using h (.c v g (.y i k))
  cases e with
  | w => exact h (.par .w)
  | tri v g i k o => exact off (by rintro rfl; simp [Out] at o)
  | chr v g i => simpa [Loc.co, Par.co, ElementCoordinate.val] using sub_mem (h (.c v g (.y i i))) (h (.par (.δ v g i)))
  | tors v g j => exact h (.c v g (.e j))
  | wt _ _ _ _ h => cases h
  | zero j => exact h (.t j)
  | cut v g i k a => exact off (Fin.ne_of_val_ne (FlaggedLoci.across_ne a))
  | modp c _ n => exact o c n
  | _ => exact False.elim ‹_›

theorem reg_of_le [IsLocalRing R] {I P : Ideal R} [q : P.IsPrime] (_ : IsCNL (R ⧸ I)) (le : I ≤ P) {l} (n : l ∉ P) (m : l ∈ maximalIdeal R)
    (h : maximalIdeal R ≤ I ⊔ .span {l}) : IsRegularLocalRing (R ⧸ I) := by
  have e : maximalIdeal (R ⧸ I) = .span {Ideal.Quotient.mk I l} := by
    rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, h.antisymm (sup_le (le.trans (le_maximalIdeal q.ne_top)) ((Ideal.span_singleton_le_iff_mem _).2 m))]
    simp [Ideal.map_sup, Ideal.map_span]
  have q' := Ideal.isPrime_map_quotientMk_of_isPrime le
  refine .of_spanFinrank_maximalIdeal_le _ (le_trans (b := 1) ?_ (Order.one_le_krullDim_iff.2 ⟨⟨_, q'⟩, closedPoint _,
    lt_of_le_not_ge (le_maximalIdeal q'.ne_top) fun k => n ((Ideal.mem_quotient_iff_mem le).1 (k (e.ge (Ideal.mem_span_singleton_self _))))⟩))
  rw [e]; exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

theorem isParallelAkin_of_root {ρ 𝔯 𝔰 : Ideal (PlainUniversalRing O D Unit n)} (h : IsPBase (disc n) A ρ X) (b : IsPBase (disc n) A 𝔯 .univ) (b' : IsPBase (disc n) A 𝔰 .univ) (l : 𝔯 ≤ ρ) (l' : 𝔰 ≤ ρ)
    (ne : (uP O D Unit n).l () ∉ 𝔯) : IsParallelAkin 0 A (𝔯.comap (((uP O D Unit n).toChain (disc n)).hom O)) (𝔰.comap (((uP O D Unit n).toChain (disc n)).hom O)) .univ := by
  obtain ⟨S, sm, ⟨c, c'⟩, lev, -⟩ := ((Lo.far_smooth disc_ok h).and (((b.level.elim (Lo.far_core disc_ok)).and (b'.level.elim (Lo.far_core disc_ok))).and far_isLevel)).exists
  obtain ⟨ps, o, co⟩ := parallelDiagonalIdeal_le.1 (le_inf c c')
  have ev (a) : plainLocalToUniversal O D Unit n (Ser.X O a) = Sum.elim (uP O D Unit n).toLoc.co (uP O D Unit n).l a :=
    Ser.ev_X (a := Sum.elim (uP O D Unit n).toLoc.co (uP O D Unit n).l) (Sum.forall.2 ⟨fun a => Pl.uP_mem' (.inl (.loc a)), fun _ => Ser.X_mem _⟩) a
  obtain ⟨Z, le, o, co⟩ : ∃ Z ≤ (𝔯 ⊓ 𝔰).comap (plainLocalToUniversal O D Unit n), (∀ c : O, ¬ IsUnit c → algebraMap O _ c ∈ Z) ∧ ∀ a, Ser.X O (.inl a) ∈ Z :=
    ⟨_, le_rfl, by simpa only [Ideal.mem_comap, AlgHom.commutes] using o, by simpa only [Ideal.mem_comap, ev, Sum.elim_inl] using co⟩
  have s := sm.sup (le.trans (Ideal.comap_mono (inf_le_left.trans l)))
  have := b.prime
  have reg := s.regAt' <| reg_of_le (P := 𝔯.comap (plainLocalToUniversal O D Unit n)) s.cnl ((sup_le (sm.le.trans (Ideal.comap_mono ps)) le).trans (Ideal.comap_mono inf_le_left))
    (by rwa [Ideal.mem_comap, ev]) (Ser.X_mem (.inr ())) fun r m => by
      have k (I : Ideal _) (h : ∀ a, Ser.X O a ∈ I) := Ideal.span_le.2 (Set.range_subset_iff.2 h) (Ser.sub_const_mem r)
      exact (Submodule.sub_mem_iff_left _ (Ideal.mem_sup_left (Ideal.mem_sup_right (o (Ser.const O r) fun u => (Submodule.sub_mem_iff_right _ m).1 (k _ Ser.X_mem) (u.map _))))).1
        (k _ (Sum.forall.2 ⟨fun a => Ideal.mem_sup_left (Ideal.mem_sup_right (co a)), fun _ => Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)⟩))
  have le := le_inf_iff.1 (sup_le ps (Ideal.map_le_iff_le_comap.2 le))
  obtain ⟨I, q, ⟨ps, z⟩, l, l'⟩ : ∃ I : Ideal _, I.IsPrime ∧ (plainSolutionIdeal O (disc n) D.F S ≤ I ∧ Z.map (plainLocalToUniversal O D Unit n) ≤ I) ∧ I ≤ 𝔯 ∧ I ≤ 𝔰 :=
    ⟨_, reg.isPrime_sat, sup_le_iff.1 (le_sat h.prime), sat_le b.prime le.1 l, sat_le b'.prime le.2 l'⟩
  have co (a) : (uP O D Unit n).toLoc.co a ∈ I := Set.mem_of_eq_of_mem (ev (.inl a)).symm (z (Ideal.mem_map_of_mem _ (co a)))
  refine ⟨⟨S, lev⟩, _, q.comap _, parallelDiagonalIdeal_le.2 ⟨(Std.toChain_le ⟨disc_ok, .inr rfl⟩ (by simp [disc, eq_comm])).trans (Ideal.comap_mono ps),
    fun c n => by simpa using z (Ideal.mem_map_of_mem _ (o c n)), fun a => ?_⟩, le_inf (Ideal.comap_mono l) (Ideal.comap_mono l')⟩
  refine Set.mem_of_eq_of_mem (s := I) (Pl.co_map (((uP O D Unit n).toChain (disc n)).hom O) (uP O D Empty n) (.inl (.loc a))).symm ?_
  rw [Pl.map_hom (Pl.toChain_mem disc_ok Pl.uP_mem')]
  generalize uP O D Unit n = P at co
  have sc (y : Mat n _) (i k) (h : (y - 1) i k ∈ I) : (scale (disc n) P.l y - 1 : Mat n _) i k ∈ I := by
    rw [show scale (disc n) P.l y - 1 = scaleLin (disc n) P.l (y - 1) by rw [map_sub]; simp [disc_ok.scale_one]]
    exact I.mul_mem_left _ h
  obtain a | j | ⟨v, g, ⟨i, k⟩ | j⟩ := a
  exacts [co (.par a), co (.t j), sc _ i k (co (.c v g (.y i k))), I.zero_mem]

theorem root_eq (r : Roots O A) (lt : a + n < 3 * D.N) : r.root a n = r.root 0 n := by
  simpa using (r.sub 0 _ a n le_rfl).symm.trans (r.symm _ lt n ⟨sh a, Summands₂.sh_inj le_rfl⟩)

theorem pakin (B : Bases O A) (lt : a + n < 3 * D.N) : IsParallelAkin 0 A (B.pt a n) (B.pt 0 n) .univ := by
  have q {m} (h : m < 3 * D.N) : quiet D m = .univ := by simp [quiet, h]
  obtain ⟨𝔯, l, b, ne, -, e⟩ := B.of_root a n
  obtain ⟨𝔰, l', b', -, -, e'⟩ := B.of_root 0 n
  rw [q (by omega)] at b b'
  rw [← e, ← e']
  exact isParallelAkin_of_root (B.isRoot 0 n) b b' (l.trans (root_eq _ lt).le) l' ne

end ArtinAllFields.EF.LocalAtP.JetLifting

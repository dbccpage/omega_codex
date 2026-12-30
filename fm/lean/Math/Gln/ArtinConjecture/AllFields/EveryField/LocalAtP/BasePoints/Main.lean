import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePoints.ParallelCore
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.BasePoints₂
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function TripodSolutions TripodSolutions.TripodOrigins
open scoped Classical Matrix JetLifting PowerSeries
open RingHom (ker)
variable {p : ℕ} [Fact p.Prime] {O R R' B C J : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n c k : ℕ} {S : D.K.Lev} [Fintype J] {d : Exp J n}
  [CommRing R] [CommRing R'] [Algebra O R] [Algebra O R'] [CommRing B] [Algebra O B] [IsCNL B] [CommRing C] [Algebra O C] [IsCNL C] {L : Loc D.K n R} {X Y : Set (WildPrime D.K)}

theorem charpoly_zero (y : Mat n R) : (toMat 0 y).charpoly = ∏ i, (.X - .C (y i i)) := by
  rw [Matrix.charpoly_of_upperTriangular]
  · simp [toMat_apply]
  · intro i k (l : k < i)
    rw [toMat_apply, wt, Finset.prod_eq_zero (Finset.mem_univ ⟨k, by omega⟩), zero_mul]
    exact if_pos ⟨le_rfl, l⟩

theorem isPl_along_sh_of_t_eq_zero {P : Pl D Unit n R} {H} (s : IsPlainSolution (disc n) H R S P) (u : P.Units (disc n)) (z : P.t = 0) (h : c + k ≤ n) : IsPlainSolution (disc k) H R S (P.along (sh c)) := by
  have inj := Summands₂.sh_inj h
  have val := Summands₂.sh_val h
  generalize (sh c : Fin (k + 1) → Fin (n + 1)) = e at *
  refine isPl_push_modByMonic_charpoly s disc_ok disc_ok u ⟨⟨(·.submatrix e e), fun _ _ => rfl⟩, fun _ _ => rfl⟩ e (Matrix.submatrix_one e inj) (fun x y => ?_) (fun _ _ _ _ => rfl) fun v => ?_
  · ext i j
    show scaledMul (disc n) P.t P.l x y (e i) (e j) = scaledMul (disc k) 0 P.l (x.submatrix e e) (y.submatrix e e) i j
    simp only [Matrix.submatrix_apply, dmul_apply_eq_sum, scaledStructureConst, z, cst_zero, Fin.le_def, val]
    refine (Fintype.sum_of_injective e inj _ _ (fun m h => ?_) (by simp only [disc, inj.eq_iff, val, add_le_add_iff_left, implies_true])).symm
    rw [if_neg fun b => h ⟨⟨m - c, by omega⟩, Fin.ext (by rw [val]; dsimp only; omega)⟩, zero_mul, zero_mul, zero_mul]
  · show _ = (toMat 0 (scale (disc k) P.l ((P.r (frob v.1) - 1).submatrix e e))).charpoly
    simp [charpoly_zero, scale, disc]

theorem sub_toChain {P : Pl D Unit n R} (x : ∀ g, P.x g = ⟨P.r g, 0⟩) (z : P.t = 0) (h : c + k ≤ n) :
    (P.toChain (disc n)).sub c k = (P.along (sh c)).toChain (disc k) := by
  have sc (y : Mat n R) : (scale (disc n) P.l y).submatrix (sh c) (sh c) = scale (disc k) P.l (y.submatrix (sh c) (sh c)) := by
    ext; simp [scale, disc, (Summands₂.sh_inj h).eq_iff]
  have el (y : Mat n R) : submatrixElement c k P.t ⟨scale (disc n) P.l y, 0⟩ = ⟨scale (disc k) P.l (y.submatrix (sh c) (sh c)), 0⟩ := El.ext (sc y) (by ext; simp [submatrixElement, blockParameter₂])
  have t : blockParameter₂ c k P.t = 0 := by ext; simp [blockParameter₂, z]
  have one (y : Mat k R) : toMat 0 y - 1 = toMat 0 (y - 1) := by ext i j; by_cases e : i = j <;> simp [toMat_apply, e]
  refine Pl.ext rfl rfl t (funext₂ fun _ _ => el _) (funext fun _ => el _) (funext₂ fun v i => congrArg (fun χ => (poly (P.η v) %ₘ χ).coeff i) ?_)
    (funext fun _ => el _) rfl (funext fun _ => sc _)
  show (toMat (blockParameter₂ c k P.t) ((scale (disc n) P.l (P.x (frob v.1)).y).submatrix (sh c) (sh c)) - 1).charpoly = _
  rw [t, one, charpoly_zero, x]; simp [scale, disc]

theorem is_sub {P : Pl D Empty n B} {I : Ideal (PlainUniversalRing O D Empty n)} (i : IsSolutionKernel P I) (h : c + k ≤ n) : IsSolutionKernel (P.sub c k) (I.comap (Lo.sb O D n c k)) := by
  obtain ⟨f, l, rfl, rfl⟩ := i
  exact ⟨f.comp (Lo.sb O D n c k), inferInstance, (congrArg (Pl.map f) (Lo.universalSolution_map_eq_sub (O := O) h)).trans (Pl.sub_map f.toRingHom ⟨l.1⟩ _), rfl⟩

variable {P : Pl D Unit n B} {ρ 𝔯 𝔰 : Ideal (PlainUniversalRing O D Unit n)}

theorem exists_pt (q : 𝔯.IsPrime) (l : parallelDiagonalIdeal O (disc n) X S ≤ 𝔯) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (_ : IsDomain B) (P : Pl D Unit n B),
    IsSolutionKernel P 𝔯 ∧ IsPlainSolution (disc n) D.F B S P ∧ IsDiagonalTrivialAt O P.toLoc X := by
  obtain ⟨B, _, _, c, dom, P, h⟩ := exists_is ⟨disc_ok, .inr rfl⟩ q (le_sup_left.trans (parallelDiagonalIdeal_eq.ge.trans l))
  exact ⟨B, _, _, c, dom, P, h, (core_iff h disc_ok).1 l⟩

theorem parallelDiagonalIdeal_le_comap_ch (q : 𝔯.IsPrime) (l : parallelDiagonalIdeal O (disc n) X S ≤ 𝔯) : parallelDiagonalIdeal O 0 X S ≤ 𝔯.comap (ch O D n) := by
  obtain ⟨B, _, _, _, _, P, h, s, q⟩ := exists_pt q l
  exact (core_iff h.ch isAssociativeExponents_zero).2 ⟨h.isPl_toChain s, q.dg.toChain disc_ok, q.modp, q.δ⟩

theorem δ_iff (h : IsSolutionKernel P 𝔯) (v g i) : P.δ v g i = 1 ↔ Ser.X O (.par (.δ v g i)) ∈ 𝔯.comap ((uP O D Unit n).toLoc.hom O) := by
  obtain ⟨f, -, e, rfl⟩ := h
  rw [Ideal.mem_comap, Loc.hom, Ser.ev_X (a := (uP O D Unit n).toLoc.co) fun a => Pl.uP_mem' (.inl (.loc a)), RingHom.mem_ker, ← RankInduction₂.Rep.loc_co_map,
    show (uP O D Unit n).toLoc.map f = P.toLoc from congrArg (·.toLoc) e]
  exact sub_eq_zero.symm

theorem exists_down (sm : SmoothAt (plainLocalToUniversal O D Unit n) (parallelCoreLocalIdeal O (disc n) X) (parallelDiagonalIdeal O (disc n) X S) ρ) (z : (uP O D Unit n).l () ∈ ρ) :
    ∃ 𝔯 ≤ ρ, 𝔯.IsPrime ∧ parallelDiagonalIdeal O (disc n) X S ≤ 𝔯 ∧ (uP O D Unit n).l () ∉ 𝔯 ∧ 𝔯.comap ((uP O D Unit n).toLoc.hom O) = ρ.comap ((uP O D Unit n).toLoc.hom O) := by
  have le := sm.le.trans (Ideal.comap_mono sm.mem)
  have el : (uP O D Unit n).l () = plainLocalToUniversal O D Unit n (Ser.X O (.inr ())) := (plainLocalToUniversal_X (.inr ())).symm
  rw [el] at z ⊢
  obtain ⟨B, _, _, _, f, _, k, dom, -⟩ := JetLifting.exists_quot sm.cnl le (sm.prime.comap _).ne_top
  have := dom (sm.prime.comap _); have := JetLifting.local_alg f; have := JetLifting.local_alg ((cC O B).comp f)
  have kf (x) : plainLocalToUniversal O D Unit n x ∈ ρ ↔ f x = 0 := SetLike.ext_iff.1 k.symm x
  obtain ⟨g, _, eg, gl⟩ := exists_hom O Unit (Pl.uQ_map_co_mem_maximalIdeal ((cC O B).comp f)) (l := .X) (mem_series.2 (by simp))
  have gi : ∀ i, g (Ser.X O (.inl i)) = .C (f (Ser.X O (.inl i))) := Lo.X_eq eg
  have e := Ser.hom_ext f ((c0 O B).comp g) (Sum.forall.2 ⟨by simp [gi], fun _ => ((kf _).1 z).trans (by simp [gl])⟩)
  obtain ⟨𝔯, q, ge, le, e⟩ := sm.goingDown (RingHom.ker_isPrime g)
    (by rw [cloc_le_ker_iff disc_ok, eg, ← cloc_le_ker_iff disc_ok]; exact (le.trans k.ge).trans fun x (z : f x = 0) => by simp [z]) fun x (z : g x = 0) => k.le (by simp [e, z])
  have kg (x) : plainLocalToUniversal O D Unit n x ∈ 𝔯 ↔ g x = 0 := SetLike.ext_iff.1 e x
  obtain ⟨ι, ei⟩ := AnalyticLocalRing.ex (O := O) (fun i : LCo D.K n => (Ser.X O (.inl i) : PlainLocalUniversalRing O D Unit n)) fun _ => Ser.X_mem _
  have a := Ser.hom_ext ((plainLocalToUniversal O D Unit n).comp ι) ((uP O D Unit n).toLoc.hom O) fun i => by
    rw [AlgHom.comp_apply, ei, plainLocalToUniversal_X, Loc.hom, Ser.ev_X (a := (uP O D Unit n).toLoc.co) fun a => Pl.uP_mem' (.inl (.loc a)), Sum.elim_inl]
  have b : ∀ x, g (ι x) = .C (f (ι x)) := AlgHom.congr_fun (Ser.hom_ext (g.comp ι) (((cC O B).comp f).comp ι) (by simp [ei, gi]))
  refine ⟨𝔯, le, q, ge, by rw [kg, gl]; exact PowerSeries.X_ne_zero, Ideal.ext fun x => ?_⟩
  rw [← a, Ideal.mem_comap, Ideal.mem_comap, AlgHom.comp_apply, kf, kg, b, map_eq_zero_iff _ PowerSeries.C_injective]

theorem exists_gen (b : IsPBase (disc n) A ρ X) (z : (uP O D Unit n).l () ∈ ρ) : ∃ 𝔯 ≤ ρ, IsPBase (disc n) A 𝔯 X ∧ (uP O D Unit n).l () ∉ 𝔯 ∧
    𝔯.comap ((uP O D Unit n).toLoc.hom O) = ρ.comap ((uP O D Unit n).toLoc.hom O) ∧ IsPBase 0 A (𝔯.comap (ch O D n)) X := by
  obtain ⟨S, sm, c, lev, -⟩ := ((Lo.far_smooth disc_ok b).and ((b.level.elim (Lo.far_core disc_ok)).and far_isLevel)).exists
  obtain ⟨𝔯, le, pr, ge, ne, e⟩ := exists_down (smoothAt_cloc_parallelDiagonalIdeal sm c) z
  obtain ⟨B, _, _, _, _, P, h, s, q⟩ := exists_pt pr ge
  have w := h.wide b le
  have l : P.l () ≠ 0 := mt (h.prm_mem_iff_eq_zero (.inr ())).2 ne
  have w' : Wide A (P.toChain (disc n)).r := w.mul (fun i j => ∏ u, P.l u ^ disc n u i j) (by simp [l]) (by simp [disc]) fun _ _ _ => rfl
  exact ⟨𝔯, le, ⟨h.isBig disc_ok w q.dg.t, ⟨⟨S, lev⟩, ge⟩, (h.wide_at w).indep⟩, ne, e,
    h.ch.isBig isAssociativeExponents_zero w' q.dg.t, ⟨⟨S, lev⟩, parallelDiagonalIdeal_le_comap_ch pr ge⟩, (h.ch.wide_at w').indep⟩

theorem pakin (b : IsPBase (disc n) A ρ Y) (q : 𝔯.IsPrime) (q' : 𝔰.IsPrime) (c : ∃ T : A.Level, parallelDiagonalIdeal O (disc n) X T.1 ≤ 𝔯) (c' : ∃ T : A.Level, parallelDiagonalIdeal O (disc n) X T.1 ≤ 𝔰)
    (l : 𝔯 ≤ ρ) (l' : 𝔰 ≤ ρ) : IsParallelAkin 0 A (𝔯.comap (ch O D n)) (𝔰.comap (ch O D n)) X := by
  obtain ⟨S, sm, ⟨c, c'⟩, lev, -⟩ := ((Lo.far_smooth disc_ok b).and (((c.elim (Lo.far_core disc_ok)).and (c'.elim (Lo.far_core disc_ok))).and far_isLevel)).exists
  have pr := (regAt_core sm (c.trans l)).isPrime_sat
  exact ⟨⟨S, lev⟩, _, pr.comap (ch O D n), parallelDiagonalIdeal_le_comap_ch pr (le_sat b.prime), le_inf (Ideal.comap_mono (sat_le q c l)) (Ideal.comap_mono (sat_le q' c' l'))⟩

theorem is_along (i : IsSolutionKernel P 𝔯) (h : c + k ≤ n) : IsSolutionKernel (P.along (k := k) (sh c)) (𝔯.comap (((uP O D Unit n).along (sh c)).hom O)) :=
  i.op (along_mem (Summands₂.sh_inj h) Pl.uP_mem') (Pl.along (sh c)) along_map

theorem exists_bases (r : Roots O A) : ∃ B : Bases O A, B.toRoots = r := by
  choose 𝔯 le b ne e b' using fun a n => exists_gen (r.isRoot a n) (r.l_mem a n)
  refine ⟨⟨r, fun a n => (𝔯 a n).comap (ch O D n), b', fun a n => ⟨𝔯 a n, le a n, b a n, ne a n, e a n, by rw [ch]⟩, fun a n c k h => ?_⟩, rfl⟩
  obtain ⟨T, l⟩ := (b a n).level
  obtain ⟨B, _, _, _, _, P, i, s, q⟩ := exists_pt (b a n).prime l
  obtain ⟨B₀, _, _, _, _, P₀, i₀, -⟩ := exists_pt (r.isRoot a n).prime (r.isRoot a n).level.choose_spec
  have q₀ := ((core_iff (is_along i₀ h) disc_ok).1 ((r.isRoot (a + c) k).level.choose_spec.trans (r.sub a n c k h).ge)).2
  have j := is_along i h
  have dg : Dg (P.along (k := k) (sh c)).toLoc := Dg.push (P := P) (e := sh c) q.dg (fun x => Matrix.submatrix_diagonal x (sh c) (Summands₂.sh_inj h)) rfl
  rw [← Lo.sb, (is_sub i.ch h).unique j.ch (sub_toChain s.x q.dg.t h)]
  refine pakin (r.isRoot (a + c) k) j.prime (b _ _).prime ⟨T, (core_iff j disc_ok).2 ⟨isPl_along_sh_of_t_eq_zero s (disc_ok.units i.mem) q.dg.t h,
    dg, q.modp, fun v m g x => ?_⟩⟩ (b _ _).level ((Ideal.comap_mono (le a n)).trans (r.sub a n c k h).le) (le _ _)
  show P.δ v g (sh c x) = 1
  rw [δ_iff i, e, ← δ_iff i₀]
  exact q₀.δ v m g x

end ArtinAllFields.EF.LocalAtP.BasePoints₂

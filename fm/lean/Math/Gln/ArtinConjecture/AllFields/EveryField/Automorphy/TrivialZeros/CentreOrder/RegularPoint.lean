import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CentreOrder.Twist
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.Normalisations
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.GoodPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SheetsNearOrigin
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Normalisation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.BasePoints
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Polynomial
open scoped Classical Matrix
variable {p n : ℕ} [Fact p.Prime] {O R : Type} [CommRing O] [IsScal p O] [CommRing R] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {H : Subgroup (𝔾 p)} {𝔭 : Ideal (PlainUniversalRingEmpty O D n)}

def Cyclic (M : Mat n R) : Prop := ∀ F : R[X], F.natDegree ≤ n → aeval (M - 1) F = 0 → F = 0

theorem cyclic_of_sep {k : Type} [Field k] [IsAlgClosed k] [Algebra R k] (inj : Function.Injective (algebraMap R k)) {M : Mat n R}
    (s : (M.map (algebraMap R k)).charpoly.Separable) : Cyclic M := fun F d z => by
  set N := M.map (algebraMap R k)
  have e : aeval N ((F.comp (X - 1)).map (algebraMap R k)) = 0 := by
    rw [aeval_map_algebraMap, show N = (Algebra.ofId R k).mapMatrix M from rfl, aeval_algHom_apply, aeval_comp]; simp [z]
  refine (Polynomial.map_eq_zero_iff inj).1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun a : N.charpoly.rootSet k => a.1 - 1)
    (sub_left_injective.comp Subtype.val_injective) (fun a => ?_) ?_)
  · have := spectrum.subset_polynomial_aeval N ((F.comp (X - 1)).map (algebraMap R k))
      ⟨a.1, Matrix.mem_spectrum_iff_isRoot_charpoly.2 (aeval_eq_zero_of_mem_rootSet a.2), rfl⟩
    rw [e, spectrum.zero_eq] at this
    simpa [aeval_comp] using this
  · rw [card_rootSet_eq_natDegree s (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.lt_succ_of_le (natDegree_map_le.trans d)

theorem mat_map {B : Type} [CommRing B] (f : B →+* R) (P : Pl D Empty n B) (g) : (P.mat g).map f = (P.map f).mat g := map_toMat ..
theorem mat_map_toK (g) : ((uP O D Empty n).mat g).map (toK O D Empty n).toRingHom = (uP O D Empty n).mat g :=
  (mat_map ..).trans (congrArg (·.mat g) (JetLifting.map_toK_eq_plain (O := O) (D := D) (n := n)))

theorem frac_x (l : plainSolutionIdeal O 0 H S ≤ 𝔭) (g : D.K.G) (i k) : TwistedMatrixFreeness.toFrac 𝔭 ((uP O D Empty n).r g i k) = TwistedMatrixFreeness.toFrac 𝔭 (((uP O D Empty n).x g).y i k) := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, TwistedMatrixFreeness.toFrac_eq_zero]
  exact l (JetLifting.mem_plainSolutionIdeal fun _ _ _ f s => (RingHom.sub_mem_ker_iff f).2 (congrArg (·.y i k) (s.x g)))

theorem sep_at (_ : 𝔭.IsPrime) (l : plainSolutionIdeal O 0 H S ≤ 𝔭) (g : D.K.G) {k : Type} [Field k] (f : PlainUniversalRingEmpty O D n →+* k) (ker : ∀ a, f a = 0 ↔ a ∈ 𝔭) :
    ((atP 𝔭).charpoly 0 g).Separable ↔ (((uP O D Empty n).mat g).map f).charpoly.Separable := by
  have : (atP 𝔭).charpoly 0 g = (((uP O D Empty n).mat g).map (TwistedMatrixFreeness.toFrac 𝔭)).charpoly := by
    rw [mat_map]
    refine congrArg (toMat (atP 𝔭).t · |>.charpoly) (Matrix.ext fun i k => ?_)
    rw [scale, Matrix.of_apply, Fintype.prod_empty, one_mul]; exact frac_x l g i k
  rw [this, Matrix.charpoly_map, Matrix.charpoly_map]
  exact (TwistedMatrixFreeness.sep_iff (Matrix.charpoly_monic _) (TwistedMatrixFreeness.toFrac 𝔭)).trans (TwistedMatrixFreeness.toFrac_eq_zero.not.trans ((TwistedMatrixFreeness.sep_iff (Matrix.charpoly_monic _) f).trans (ker _).not).symm)

theorem isBig_comap_toK₂ (b : IsBig 0 A 𝔭) (l : plainSolutionIdeal O 0 D.F S ≤ 𝔭) : IsBig 0 A (𝔭.comap (toK O D Empty n)) := by
  have := b.prime
  have q := b.prime.comap (toK O D Empty n)
  have l' : plainSolutionIdeal O 0 D.K.G S ≤ 𝔭.comap (toK O D Empty n) := Lo.std.plainSolutionIdeal_le_comap_toK.trans (Ideal.comap_mono l)
  have k (a) : TwistedMatrixFreeness.toFrac 𝔭 (toK O D Empty n a) = 0 ↔ a ∈ 𝔭.comap (toK O D Empty n) := TwistedMatrixFreeness.toFrac_eq_zero
  generalize 𝔭.comap (toK O D Empty n) = 𝔮 at *
  refine ⟨q, (JetLifting.spans_iff q).2 (((JetLifting.spans_iff b.prime).1 b.spans).imp fun g => mt fun m => ?_), fun v m => ?_⟩
  · have x {H} {𝔭 : Ideal (PlainUniversalRingEmpty O D n)} (l : plainSolutionIdeal O 0 H S ≤ 𝔭) (a i k) : TwistedMatrixFreeness.toFrac 𝔭 ((uP O D Empty n).r (g a) i k) = _ := frac_x l ⟨g a, D.Γ_le_K (g a).2⟩ i k
    have := k (Matrix.of fun a b => ((uP O D Empty n).x ⟨g b, D.Γ_le_K (g b).2⟩).y a.1 a.2 : Matrix (Fin (n + 1) × Fin (n + 1)) _ _).det
    rw [← TwistedMatrixFreeness.toFrac_eq_zero] at m this ⊢
    simp only [Matrix.det_apply', map_sum, map_mul, map_prod, map_intCast, Matrix.of_apply, JetLifting.f_x JetLifting.map_toK_eq_plain, x l, x l'] at m this ⊢
    exact this.2 m
  · rw [sep_at q l' _ ((TwistedMatrixFreeness.toFrac 𝔭).comp (toK O D Empty n).toRingHom) k, RingHom.coe_comp, ← Matrix.map_map, mat_map_toK]
    exact (sep_at b.prime l _ (TwistedMatrixFreeness.toFrac 𝔭) fun _ => TwistedMatrixFreeness.toFrac_eq_zero).1 (b.sep v m)

theorem general {B : Bases O A} {𝔜} (un : B.Under 𝔜) (n b) : ∀ᶠ S in high A, ∃ d ∉ B.P 0 n b S,
    ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra O R] (y : PlainUniversalRingEmpty O D n →ₐ[O] R), B.P 0 n b S ≤ RingHom.ker y → y d ≠ 0 →
      RegAt ((sheet 𝔜 S n).comap (plainToLadder O D n)) (RingHom.ker (y.comp (toK O D Empty n))) ∧
        ∀ v : TamePrime D.K, v.1 ∈ S.primes → Cyclic (((uP O D Empty n).map y).mat (frob v.1)) := by
  have h := B.isBase 0 n
  obtain ⟨T, U, lev, -⟩ := ((Lo.eventually_far_un h).and far_isLevel).exists
  have L := U.isLocus (𝔠 := (RankInduction₂.blk D b).diag) Lo.par_blk.diag (le_sup_right.trans (Lo.diag_le (le_sup_left.trans U.core) (Lo.blk_core.trans U.core)))
  generalize parallelLocus 0 (B.pt 0 n) _ T = Δ at L
  have ge : plainSolutionIdeal O 0 D.F T ≤ Δ := le_sup_left.trans L.min.1.2
  have op := TripodSolutions.good_open isAssociativeExponents_zero (isBig_comap_toK₂ (h.toIsBig.mono L.min.1.1 L.le) ge) ⟨⟨T, lev⟩, Lo.std.plainSolutionIdeal_le_comap_toK.trans (Ideal.comap_mono ge)⟩
    (by rw [Ideal.mem_comap, map_natCast]; exact L.p_mem.1) ((JetLifting.f_avoids JetLifting.map_toK_eq_plain).2 L.avoids)
  have up : ∀ᶠ S in far A, T ≤ S := eventually_map.2 (eventually_ge_atTop (⟨T, lev⟩ : A.Level))
  filter_upwards [TripodSolutions.locus_minimal un n, (op.and (up.and ((Lo.eventually_far_un h).and (far_isLevel.and (JetLifting.far_based.and (𝔜.base 0 n).eventually_isUnobstructed))))).filter_mono (inf_le_left : high A ≤ _)]
  rintro S min ⟨⟨d, nd, good⟩, up, U, lev, bs, V⟩
  have dg : conditionSolutionIdeal O 0 D.F (RankInduction₂.blk D b).diag S ≤ Δ := (sup_le_sup_right (Lo.std.anti up) _).trans L.min.1.2
  refine ⟨toK O D Empty n d, fun m => nd (((U.locus_eq Lo.par_blk L.min.1.1 dg L.le L.avoids).trans_le (sat_le L.min.1.1 (Lo.pall_le_pall_diag.trans dg) le_rfl)) m),
    fun R _ _ _ y le ne => ?_⟩
  have c := (Lo.blk_core (b := b)).trans U.core
  obtain ⟨ni, li⟩ := JetLifting.nice_par U bs V (un 0 n) JetLifting.par_nil (JetLifting.empty_cond_ideal_le.trans c)
  have sh : (sheet 𝔜 S n).comap (plainToLadder O D n) ≤ RingHom.ker (y.comp (toK O D Empty n)) := fun a m =>
    le (U.mono Lo.par_blk c JetLifting.par_nil JetLifting.empty_cond_ideal_le (li.le (Ideal.comap_mono ni.ge m)))
  have g := good _ (RingHom.ker_isPrime _) ((le_sup_left.trans (TrivialZeroProductFormula.conditionSolutionIdeal_le V ∅)).trans sh) ne
  refine ⟨(TripodSolutions.IntegralHeckeFunctions.Comp.of_minimal (min ∅) (g.regAt isAssociativeExponents_zero lev.1 ((min ∅).1.2.trans sh)).1 sh).reg, fun v m => ?_⟩
  obtain ⟨k, _, _, _, inj⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : Algebra R k), Function.Injective (algebraMap R k) :=
    ⟨AlgebraicClosure (FractionRing R), inferInstance, inferInstance, inferInstance,
      (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective.comp (IsFractionRing.injective R (FractionRing R))⟩
  have := (sep_at g.prime g.mem _ (((algebraMap R k).comp y.toRingHom).comp (toK O D Empty n).toRingHom) fun _ => map_eq_zero_iff (algebraMap R k) inj).1 (g.sep v m v.2)
  rw [RingHom.coe_comp, ← Matrix.map_map, mat_map_toK, RingHom.coe_comp, ← Matrix.map_map, mat_map] at this
  exact cyclic_of_sep inj this

theorem map_dat [Algebra O R] (y : PlainUniversalRingEmpty O D n →ₐ[O] R) : (uT O D.K n).map (y.comp (plainDataHom O D n)) = ((uP O D Empty n).map y).dat :=
  (congrArg (Dat.map y) (Dat.map_hom (O := O) (RankInduction₂.Rep.dat_mem (P := (uP O D Empty n).toSol) fun a => Pl.uP_mem' (.inl a)))).trans (RankInduction₂.Rep.dat_map _ y.toRingHom).symm

theorem toK_comp_dataP_eq : (toK O D Empty n).comp (plainDataHom O D n) = plainDataHom O D n :=
  (Dat.hom_map _).symm.trans (congrArg (Dat.hom O) ((map_dat _).trans (congrArg (·.dat) (JetLifting.map_toK_eq_plain (O := O) (D := D) (n := n)))))

theorem dat_rev [Nontrivial R] (P : Sol D.K n R) (v i) : P.dat.rev v i = (P.mat (frob v.1)).charpolyRev.coeff i := by
  have : P.dat.Q v = (P.mat (frob v.1) - 1).charpoly := by
    rw [(Matrix.charpoly_monic _).as_sum, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Finset.sum_range]; rfl
  rw [Dat.rev, this, ← (Matrix.scalar _).map_one, Matrix.charpoly_sub_scalar, ← Matrix.reverse_charpoly]; simp [comp_assoc, reverse]

theorem rev_smul (a : R) (M : Mat n R) (i) : (a • M).charpolyRev.coeff i = a ^ i * M.charpolyRev.coeff i := by
  rw [mul_comm, ← comp_C_mul_X_coeff, ← coe_compRingHom_apply, Matrix.charpolyRev, Matrix.charpolyRev, RingHom.map_det, map_sub, map_one]
  congr 3; exact Matrix.ext fun i j => by simp; ring

variable {P Q : Pl D Empty n R}

theorem mat_tau (s : IsPlainSolution 0 H R S P) (v : TamePrime D.K) : aeval (P.mat (frob v.1) - 1) (1 + RankInduction₂.poly (P.η v)) = P.mat (tau v.1) := by
  have e (y) : toMatLin P.t y = toMat P.t y := rfl
  have it (y) (i : ℕ) : toMatLin P.t ((P.mul 0 y)^[i] 1) = toMatLin P.t y ^ i := by
    induction i with
    | zero => simp [e]
    | succ i h => rw [Function.iterate_succ_apply', pow_succ', ← h, Pl.mul, dmul_zero_exp_eq_omul]; simp only [e, toMat_orderMul]
  simp only [Sol.mat, s.x, s.chart, ← e, map_add, map_sum, map_smul, it, map_sub]
  simp [RankInduction₂.poly, e, Algebra.smul_def]

theorem exists_tw [IsCNL R] [IsDomain R] [PComplete p R] (sP : IsPlainSolution 0 D.K.G R S P) (sQ : IsPlainSolution 0 D.K.G R S Q) (mP : ∀ a, P.co a ∈ maximalIdeal R) (mQ : ∀ a, Q.co a ∈ maximalIdeal R)
    (cP : ∀ v g i, (P.c v g).y i i = P.δ v g i) (cQ : ∀ v g i, (Q.c v g).y i i = Q.δ v g i) (sep : ∀ v : TamePrime D.K, v.1 ∈ S.primes → Cyclic (Q.mat (frob v.1)))
    {e : ∀ v : WildPrime D.K, Dec v.1 → R} (h : P.t = Q.t ∧ (∀ g, ∃ a : R, (P.x g).y = a • (Q.x g).y) ∧ (∀ v, ∃ a : R, (P.j v).y = a • (Q.j v).y) ∧ ∀ v g, (P.c v g).y = e v g • (Q.c v g).y) :
    ∃ a, IsTw S a Q.dat P.dat ∧ ∀ v g, e v g = a g.1 := by
  obtain ⟨t, x, j, c⟩ := h
  choose a x using x
  simp only [sP.x, sQ.x] at x
  have l : P.l = Q.l := Subsingleton.elim ..
  have can {y} (u : IsScaledMulUnit 0 Q.t Q.l y) {a b : R} (e : a • y = b • y) : a = b := by
    obtain ⟨z, h⟩ := u
    simpa [dmul_smul_left, h] using congrArg (scaledMul 0 Q.t Q.l · z 0 0) e
  have near (I : Ideal R) (g : D.K.G) (h : P.r g 0 0 - 1 ∈ I) (k : Q.r g 0 0 - 1 ∈ I) : a g - 1 ∈ I := by
    convert I.sub_mem h (I.mul_mem_left (a g) k) using 1; rw [x, Matrix.smul_apply, smul_eq_mul]; ring
  have one (g : D.K.G) (h : P.r g = 1) (k : Q.r g = 1) : a g = 1 := sub_eq_zero.1 (near ⊥ g (by simp [h]) (by simp [k]))
  have mul (g h : D.K.G) : a (g * h) = a g * a h := can (sQ.unit_r isAssociativeExponents_zero (g * h : D.K.G)) <| by
    rw [← x, Subgroup.coe_mul, sP.mul _ g.2 _ h.2, sQ.mul _ g.2 _ h.2]
    simp only [star_of_mem (D.K.le g.2), Pl.mul, t, l, x, dmul_smul_left, dmul_smul_right, smul_smul, mul_comm]
  have loc (v g) : e v g = a g.1 := by
    obtain ⟨b, j⟩ := j v
    refine can (isAssociativeExponents_zero.unit_mul (isAssociativeExponents_zero.unit_of_res (y := (P.j v).y) fun i k => mP (.inl (.j v (.y i k)))) (sQ.unit_c v g)) ?_
    have q := sQ.frame v g
    unfold Pl.mul at q
    simpa only [Pl.mul, t, l, x, c, j, dmul_smul_left, dmul_smul_right, smul_smul, mul_comm, q] using (sP.frame v g).symm
  have sm (g) : a g - 1 ∈ maximalIdeal R := near _ g (by simpa [Pl.co, Sol.co, ElementCoordinate.val, sP.x] using mP (.inl (.x g (.y 0 0))))
    (by simpa [Pl.co, Sol.co, ElementCoordinate.val, sQ.x] using mQ (.inl (.x g (.y 0 0))))
  have mat (g) : P.mat g = a g • Q.mat g := by simp only [Sol.mat, sP.x, sQ.x, t, x]; exact (toMatLin Q.t).map_smul ..
  have p1 := sP.junk 1 (.inr (.inl rfl))
  have q1 := sQ.junk 1 (.inr (.inl rfl))
  refine ⟨MonoidHom.toHomUnits ⟨⟨a, one 1 p1 q1⟩, mul⟩, ⟨S.has_of_adic _ (PComplete.mem_maximalIdeal p R) sm (fun k => ?_) fun w hw g hg => ?_, sm,
    fun v g i => ?_, fun v m => ?_, fun v i => by rw [dat_rev, dat_rev, mat, rev_smul]; rfl⟩, loc⟩
  · filter_upwards [isCont_self_iff.1 (sP.cont 0 0) k 1, isCont_self_iff.1 (sQ.cont 0 0) k 1] with g h k
    exact near _ g (by simpa [p1] using h) (by simpa [q1] using k)
  · exact Units.ext (one g (sP.unr g ⟨w, hw, hg⟩) (sQ.unr g ⟨w, hw, hg⟩))
  · change P.δ v g i = a g.1 * Q.δ v g i
    rw [← cP, ← cQ, c, loc]; rfl
  · change (1 + RankInduction₂.poly (P.η v)).comp (.C (a _) * _ - 1) = .C (a _) * (1 + RankInduction₂.poly (Q.η v))
    have d (η : Fin (n + 1) → R) : (1 + RankInduction₂.poly η).natDegree ≤ n := natDegree_add_le_of_degree_le (by simp)
      (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le ..).trans i.is_le)
    refine sub_eq_zero.1 (sep v m _ ((natDegree_sub_le ..).trans (max_le (natDegree_comp_le.trans ((Nat.mul_le_mul (d _) (?_ : _ ≤ 1)).trans n.mul_one.le))
      ((natDegree_C_mul_le ..).trans (d _)))) ?_)
    · compute_degree
    · rw [map_sub, map_mul, mat_tau sQ, aeval_C, ← Algebra.smul_def, ← mat, ← mat_tau sP, aeval_comp, mat, sub_eq_zero]
      congr 2; simp [Algebra.smul_def]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw

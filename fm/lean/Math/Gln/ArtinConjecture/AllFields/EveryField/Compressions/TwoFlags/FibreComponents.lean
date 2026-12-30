import Gln.ArtinConjecture.AllFields.EveryField.Compressions.TwoFlags.UniqueBranch
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisRibbon
noncomputable section
namespace ArtinAllFields.EF.Rat.Two
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O B B' Λ J : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] [CommRing B'] [CommRing Λ] [Algebra Λ B]
  {D : Setting p} {n b m : ℕ} {S : D.K.Lev} {v : WildPrime D.K}
open ArtinAllFieldsProofs.SmoothAdjoinEquations (lo hi bl qm shift1 lo_val hi_val)
open RingHom (ker)

theorem toMat_low (ζ : B) (t : Fin (n + n + 1) → B) : toMat t (1 + RealPair.lowerShiftMatrix ζ t) = 1 + (ζ * ∏ j, t j) • shift1 B n := by
  refine ((toMatLin t).map_add _ _).trans (congrArg₂ _ (toMat_one t) (Matrix.ext fun i k => (toMat_apply ..).trans ?_))
  simp only [RealPair.lowerShiftMatrix, shift1, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [show (n + n + 1) / 2 = n by omega, Gal.wt, ← Finset.prod_filter, mul_left_comm, Finset.prod_filter_mul_prod_filter_not]

theorem upper {P : Loc D.K n B} {𝔠 : Cond D.K} (z : 𝔠.ideal O P = ⊥) (g) : ArtinAllFieldsProofs.SmoothAdjoinEquations.fl (up v.1) (P.c v g).y ∈ Gal.tri n B true := fun i k o => by
  have := fun i k o => Ideal.span_eq_bot.1 z _ (.tri v g i k o)
  revert this; cases up v.1; exacts [fun h => h k i o, fun h => h i k o]

theorem tied_of {P : Pl D Unit (n + n + 1) B} {𝔠 𝔠' : Cond D.K} (reg : ∀ x, (P.l () * ∏ j, P.t j) * x = 0 → x = 0) (z : 𝔠.ideal O (bare P).toLoc = ⊥)
    (z' : 𝔠'.ideal O (P.turn (P.l ())).toLoc = ⊥) (tors : ∀ (v : WildPrime D.K) (g : Dec v.1) i, g.1 ∈ Tors v.1 → P.δ v g i = 1) : AllTied P := fun v hv => by
  have eq (g a c) : (P.c v g).y (hi a) (hi c) = (P.c v g).y (lo a) (lo c) + (P.l () * ∏ j, P.t j) * corner v (P.c v g).y a c := by
    have u₁ : ArtinAllFieldsProofs.SmoothAdjoinEquations.fl (up v.1) (P.c v g).y ∈ _ := upper z g
    have e : ArtinAllFieldsProofs.SmoothAdjoinEquations.fl (up v.1) ((P.turn (P.l ())).c v g).y =
        triangularAlgebraMul P.t (triangularAlgebraMul P.t (1 + RealPair.lowerShiftMatrix (-P.l ()) P.t) (ArtinAllFieldsProofs.SmoothAdjoinEquations.fl (up v.1) (P.c v g).y)) (1 + RealPair.lowerShiftMatrix (P.l ()) P.t) := by
      simp only [Pl.turn, RealPair.turnMat_eq, ArtinAllFieldsProofs.SmoothAdjoinEquations.fl]
      split_ifs <;> simp only [orderMul_transpose, orderMul_assoc, Matrix.transpose_transpose, neg_neg]
    have e := congrArg (fun M => bl (toMat P.t M) hi lo) e
    have mul := RealPair.toMat_mul P.t 1
    simp only [mul_one, RealPair.omul_one_eq_mul] at mul
    simp only [mul, toMat_low, RealPair.toMat_upper _ u₁, RealPair.toMat_upper _ (upper z' g), neg_mul, neg_smul, ← sub_eq_add_neg] at e
    have e := congrFun₂ (e.trans (ArtinAllFieldsProofs.SmoothAdjoinEquations.conj_blocks _ _).2.1)
    have o (a c : Fin (n + 1)) := (out_halves true a c).2.2.1.2 rfl
    simp only [qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, u₁ _ _ (o _ _), upper z' g _ _ (o _ _)] at e
    refine sub_eq_zero.1 (reg _ ?_)
    rw [corner_apply]; unfold ArtinAllFieldsProofs.SmoothAdjoinEquations.fl at e; split_ifs at e ⊢
    · linear_combination -e a c
    · simp only [Matrix.transpose_apply] at e; linear_combination -e c a
  have tri (g i k o) : (P.c v g).y i k = 0 := Ideal.span_eq_bot.1 z _ (.tri v g i k o)
  have chr (g i o) : (P.c v g).y i i = 1 := (sub_eq_zero.1 (Ideal.span_eq_bot.1 z _ (.chr v g i))).trans (tors v g i o)
  exact ⟨eq, fun g a c o => reg _ (by linear_combination tri g _ _ ((out_halves _ a c).2.1.2 o) - tri g _ _ ((out_halves _ a c).1.2 o) - eq g a c),
    fun g a o => reg _ (by linear_combination chr g (hi a) o - chr g (lo a) o - eq g a a)⟩

variable (O D n) in
def centralCoordinateIdeal : Ideal (PlainUniversalRing O D Unit n) := .span {r | ∃ v i, r = ((uP O D Unit n).j v).e i ∨ ∃ g, r = ((uP O D Unit n).c v g).e i}
variable (O D n) in
def ess : PlainUniversalRing O D Unit n := zeta O D n * ∏ j, (uP O D Unit n).t j

theorem map_ess (f : PlainUniversalRing O D Unit n →ₐ[O] B) : f (ess O D n) = ((uP O D Unit n).map f).l () * ∏ j, ((uP O D Unit n).map f).t j := by rw [ess, map_mul, map_prod]; rfl
theorem cent_le_ker_iff (f : PlainUniversalRing O D Unit n →ₐ[O] B) : centralCoordinateIdeal O D n ≤ ker f ↔ (∀ v, (((uP O D Unit n).map f).j v).e = 0) ∧ ∀ v g, (((uP O D Unit n).map f).c v g).e = 0 :=
  Ideal.span_le.trans ⟨fun h => ⟨fun v => funext fun i => h ⟨v, i, .inl rfl⟩, fun v g => funext fun i => h ⟨v, i, .inr ⟨g, rfl⟩⟩⟩,
    by rintro h _ ⟨v, i, rfl | ⟨g, rfl⟩⟩; exacts [congrFun (h.1 v) i, congrFun (h.2 v g) i]⟩

theorem two_le_of {I : Ideal (PlainUniversalRing O D Unit (n + n + 1))} {𝔠} (reg : ∀ x, ess O D _ * x ∈ I → x ∈ I) (e : centralCoordinateIdeal O D _ ≤ I)
    (l : conditionSolutionIdeal O 0 D.K.G (RankInduction₂.blk D b) S ≤ I.comap (inc O D _)) (l' : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ I.comap (zetaTurnAlgHom O D _)) : two O n b S ≤ I := by
  obtain ⟨B, _, _, f, rfl, su⟩ := exists_ker (O := O) I
  rw [cent_le_ker_iff] at e
  have x := bare_eq (f := f.comp (zetaTurnAlgHom O D _)) (le_sup_left.trans l')
  have z {𝔠} (g : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] B) (l : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ ker g) : 𝔠.ideal O ((uP O D Empty _).map g).toLoc = ⊥ := (cond_le g).1 (le_sup_right.trans l)
  have z₁ := z (f.comp (inc O D _)) l; have z₂ := z (f.comp (zetaTurnAlgHom O D _)) l'
  rw [map_comp_trn_eq_turn] at x z₂; rw [comp_inc] at z₁
  refine (two_le f).2 ⟨l, ?_, tied_of (su.forall.2 fun x => by rw [← map_ess, ← map_mul]; exact reg x) z₁ z₂ fun v g i t => ?_⟩
  · rw [comp_inc]
    exact Pl.ext rfl rfl rfl (funext₂ fun v g => El.ext rfl (e.2 v g)) (congrArg (·.x) x.symm) rfl (funext fun v => El.ext rfl (e.1 v)) rfl rfl
  · have : (uP O D Empty _).δ v g i - 1 ∈ ker (f.comp (inc O D _)) := l (Ideal.mem_sup_left (JetLifting.mem_plainSolutionIdeal fun _ _ _ _ s => by rw [map_sub, map_one, sub_eq_zero]; exact s.δ_tors v g i t))
    exact (congrArg (·.δ v g i) (comp_inc f)).symm.trans (((RingHom.sub_mem_ker_iff _).1 this).trans (map_one _))

variable (O D n) in
@[irreducible] def fib (e : ℕ) : PlainUniversalRing O D Unit (n + n + 1) →ₐ[O] 𝒰 O D.K (n + n + 1) := ((plainToLadder O D _).comp (sgn O D n)).comp (put O D _ (-(p : PlainUniversalRingEmpty O D _) ^ (e + 1)))

variable {e : ℕ} {𝔶 G : Ideal (𝒰 O D.K (n + n + 1))}
theorem pow_max : -(p : PlainUniversalRingEmpty O D n) ^ (e + 1) ∈ maximalIdeal _ := neg_mem (Ideal.pow_mem_of_mem _ (by simpa [Ser.mem_max_iff, -mem_maximalIdeal] using IsScal.p_mem (p := p) (O := O)) _ e.succ_pos)
theorem map_fib : (uP O D Unit _).map (fib O D n e) = withParameter (sg (plain (uS O D.K _) Empty.elim)) (-(p : 𝒰 O D.K _) ^ (e + 1)) := by
  rw [fib, map_comp_put_eq_withL pow_max, comp_sgn, JetLifting.map_plainToLadder, map_neg, map_pow, map_natCast]
theorem fib_zeta : fib O D n e (zeta O D _) = -(p : 𝒰 O D.K _) ^ (e + 1) := show ((uP O D Unit _).map (fib O D n e)).l () = _ by rw [map_fib]
theorem fib_inc : (fib O D n e).comp (inc O D _) = (plainToLadder O D _).comp (sgn O D n) := JetLifting.hom_ext _ _ (by rw [comp_inc, map_fib, comp_sgn, JetLifting.map_plainToLadder]; rfl)
theorem uinv_turnMat_eq_turnMat_neg (ζ : B) (t : Fin n → B) (v) : uinv t (turnMat D ζ t v) = turnMat D (-ζ) t v := by
  have : triangularAlgebraMul t (uinv t (turnMat D ζ t v)) (turnMat D ζ t v) = 1 := congrArg El.y ((ArtinAllFieldsProofs.FrameExchangeSubstitution.turnMat_uni D ζ t v).uinv t).2.1
  simpa only [orderMul_assoc, RealPair.turnMat_inv (add_neg_cancel ζ), orderMul_one, one_orderMul] using congrArg (triangularAlgebraMul t · (turnMat D (-ζ) t v)) this
theorem fib_comp_trn : (fib O D n e).comp (zetaTurnAlgHom O D _) = ((RankInduction₂.turn O D _ e).comp (plainToLadder O D _)).comp (sgn O D n) := JetLifting.hom_ext _ _ <| by
  rw [map_comp_trn_eq_turn, fib_zeta, map_fib, comp_sgn, JetLifting.map_comp, JetLifting.map_plainToLadder, JetLifting.map_plain, RankInduction₂.map_turn,
    ← sg_plain_turn_neg _ _ (uinv_turnMat_eq_turnMat_neg _ _)]; rfl
theorem sg_dat_eq (P : Pl D Empty (n + n + 1) B) : (sg P).dat = P.dat := by
  have this (g) : (sg P).mat g = P.mat g := (RealPair.toMat_toMat ..).trans (congrArg (toMat · (P.x g).y) ((mul_comm ..).trans mid_mid))
  simp only [Sol.dat, this]; rfl
theorem fib_data : (fib O D n e).comp ((inc O D _).comp (plainDataHom O D _)) = data O D.K _ := by
  rw [← AlgHom.comp_assoc, fib_inc, ← JetLifting.plainToLadder_data, AlgHom.comp_assoc]
  refine congrArg _ (ArtinAllFieldsProofs.FrameExchangeSubstitution.dat_ext_hom (D := D) (f := (sgn O D n).comp (plainDataHom O D _)) (g := (AlgHom.id O _).comp (plainDataHom O D _)) ?_)
  rw [TripodSolutions.FigureSolutions.uT_map_comp_dataP, TripodSolutions.FigureSolutions.uT_map_comp_dataP, map_sgn, sg_dat_eq]; rfl

section
variable (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n)
include U
theorem at_blk : (RankInduction₂.blk D b).At 𝔶 := U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ a => a.elim⟩
include h
theorem at_tied : (tied D b).At 𝔶 := U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ a => ⟨a, ⟨n, by omega⟩, not_false, .inl (by omega)⟩⟩

theorem twoFlags_spec (e) : (twoFlags 𝔶 S b e).IsPrime ∧ twoFlags 𝔶 S b e ≤ (tied D b).locus 𝔶 S ∧
    (RankInduction₂.blk D b).locus 𝔶 S ⊔ ((RankInduction₂.blk D (n + 1 + b)).locus 𝔶 S).map (RankInduction₂.turn O D _ e) ≤ twoFlags 𝔶 S b e := by
  have r := U.regAt_twoFlags h e; have q := (U.nice (at_tied U h)).prime
  rw [twoFlags, show (n + n + 1) / 2 = n by omega]
  exact ⟨r.isPrime_sat, sat_le q r.le le_rfl, le_sat q⟩

theorem twoFlags_le (q : G.IsPrime) (ge : (RankInduction₂.blk D b).all O _ S ≤ G) (eq : ArtinAllFieldsProofs.SmoothAdjoinEquations.eqs O D n e ⊆ G) (le : G ≤ twoFlags 𝔶 S b e) : twoFlags 𝔶 S b e ≤ G := by
  obtain ⟨V, hV⟩ := (uniserial_ordinaryBlockComponent (O := O) (D := D)).exists_isLocal
  obtain ⟨-, l, l'⟩ := twoFlags_spec U h e
  have le := le.trans l; have l' := l'.trans l; have hd := at_tied U h; have N := U.nice hd; have cT := U.comap_turn_tied h e
  have h0 : (p : 𝒰 O D.K _) ∉ (tied D b).locus 𝔶 S := (U.p_mem hd).1
  have ht (j) : (uS O D.K _).t j ∉ (tied D b).locus 𝔶 S := (U.t_mem hd j).1
  have key (c) (hc : c = b ∨ c = n + 1 + b) (l : (RankInduction₂.blk D c).locus 𝔶 S ≤ (tied D b).locus 𝔶 S) (et : (tied D c).locus 𝔶 S = (tied D b).locus 𝔶 S) :
      (RankInduction₂.blk D c).locus 𝔶 S = sat (blockTriangularIdeal O D _ c S ⊔ (V 1).map (blockMap O D _ c)) ((tied D b).locus 𝔶 S) :=
    (hV.ribbon U (b := c) (by omega)).one.symm.trans ((hV.flat_galois U (by omega) ⟨N.prime, l, N.le, N.avoids⟩ h0 (fun j _ _ => ht j)
      (et ▸ (U.comap_blockMap (b := c) (𝔠 := tied D c) (by omega) ⟨fun _ _ _ => rfl, fun _ a => ⟨a, ⟨n, by omega⟩, not_false, by omega⟩⟩ not_false fun _ _ _ a => a.elim).le)).2 1)
  have y₁ := (U.sat_eq (at_blk U) ⟨N.prime, le_sup_left.trans l', N.le, N.avoids⟩).ge.trans (sat_le q ge le)
  have g₁ := (le_sat N.prime).trans ((key b (.inl rfl) (y₁.trans le) rfl).ge.trans y₁)
  obtain ⟨a, c⟩ := ArtinAllFieldsProofs.SmoothAdjoinEquations.flip_le h (le_sup_left.trans g₁) eq q.ne_top (fun u n x m => (q.2 m).resolve_left fun a => n (le a)) N.prime (ArtinAllFieldsProofs.SmoothAdjoinEquations.cc_notMem N.prime h0 ht) ht
  have et := (tied_eq (𝔶 := 𝔶) (S := S) (j := 0) (b := b) ⟨n, by omega⟩ (by omega)).1
  rw [twoFlags]; rw [show (n + n + 1) / 2 = n by omega] at et ⊢
  refine sat_le q (sup_le y₁ (Ideal.map_le_iff_le_comap.2 ?_)) le
  rw [key _ (.inr rfl) ((Ideal.map_le_iff_le_comap.1 (le_sup_right.trans l')).trans cT.le) et]
  exact sat_le (q.comap _) (sup_le (Ideal.map_le_iff_le_comap.1 a) (Ideal.map_le_iff_le_comap.2 fun x m =>
    (Submodule.sub_mem_iff_left G (g₁ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ m)))).1 (c x))) ((Ideal.comap_mono le).trans cT.le)

theorem fib_ess : fib O D n e (ess O D _) ∉ twoFlags 𝔶 S b e := fun m => by
  have hd := at_tied U h
  have {B : Type} [CommRing B] (P : Pl D Empty (n + n + 1) B) (c) : (withParameter (sg P) (-c)).l () * ∏ j, (withParameter (sg P) (-c)).t j = c * ∏ j, P.t j :=
    (congrArg _ prod_mid).trans (neg_mul_neg ..)
  rw [map_ess, map_fib, this] at m
  exact ArtinAllFieldsProofs.SmoothAdjoinEquations.cc_notMem (U.nice hd).prime (U.p_mem hd).1 (fun j => (U.t_mem hd j).1) ((twoFlags_spec U h e).2.1 m)

omit h in
theorem parallelIdeal_le_comap_block_locus : conditionSolutionIdeal O 0 D.K.G (RankInduction₂.blk D b) S ≤ ((RankInduction₂.blk D b).locus 𝔶 S).comap (plainToLadder O D _) :=
  (JetLifting.pall_le_comap_sup_ideal JetLifting.map_plainToLadder plainSolutionIdeal_plainToLadder).trans (Ideal.comap_mono (U.nice (at_blk U)).ge)
end

def qe (c : B) (P : Pl D Empty (n + n + 1) B) (g : Dec v.1) : Mat n B :=
  qm (if up v.1 then c * ∏ j, P.t j else -(c * ∏ j, P.t j)) (toMat P.t (ArtinAllFieldsProofs.SmoothAdjoinEquations.fl (up v.1) (P.c v g).y))
theorem map_qe [Algebra O B'] (f : B →ₐ[O] B') (c) (P : Pl D Empty (n + n + 1) B) (g : Dec v.1) (i j) : f (qe c P g i j) = qe (f c) (P.map f) g i j := by
  unfold qe ArtinAllFieldsProofs.SmoothAdjoinEquations.fl; split_ifs <;> simp [qm, toMat_apply, Gal.wt, apply_ite f, Pl.map]
theorem qe_sg_eq_zero {c : B} {P : Pl D Empty (n + n + 1) B} (z : (RankInduction₂.blk D b).ideal O P.toLoc = ⊥) (t : Tied (-c * ∏ j, P.t j) fun g => (P.c v g).y) (g : Dec v.1) (i j) :
    qe c (sg P) g i j = 0 := by
  have is := t.is g fun i k o => Ideal.span_eq_bot.1 z _ (.tri v g i k o)
  rw [qe, RealPair.toMat_upper _ (upper (P := (sg P).toLoc) (eq_bot_mono (sc_ideal rfl) z) g), show ∏ j, (sg P).t j = _ from prod_mid, sg, sc_c, ArtinAllFieldsProofs.SmoothAdjoinEquations.fl]
  have o (a : Fin (n + 1)) : (lo a).1 ≤ n ∧ ¬ n < (lo a).1 ∧ ¬ (hi a).1 ≤ n ∧ n < (hi a).1 := by rw [lo_val, hi_val]; omega
  split_ifs with u <;> simp [qm, sc_apply, o, is.2, is.3, is.4, u] <;> ring

theorem fib_minimal (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (ba : JetLifting.Based S) (e) :
    (twoFlags 𝔶 S b e).comap (fib O D n e) ∈ (two O n b S ⊔ .span {zeta O D _ + (p : PlainUniversalRing O D Unit _) ^ (e + 1)}).minimalPrimes := by
  obtain ⟨q, le, ge⟩ := twoFlags_spec U h e
  have ζ {B : Type} [CommRing B] [Algebra O B] (f : PlainUniversalRing O D Unit (n + n + 1) →ₐ[O] B) :
      .span {zeta O D _ + (p : PlainUniversalRing O D Unit _) ^ (e + 1)} ≤ ker f ↔ f (zeta O D _) = -(p : B) ^ (e + 1) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_add, map_pow, map_natCast, add_eq_zero_iff_eq_neg]
  refine ⟨⟨q.comap _, sup_le (two_le_of (𝔠 := RankInduction₂.blk D (n + 1 + b)) (fun x m => ((q.comap _).2 m).resolve_left (fib_ess U h))
    (((cent_le_ker_iff _).2 (by rw [map_fib]; exact ⟨fun _ => rfl, fun _ _ => rfl⟩)).trans (Ideal.ker_le_comap _)) ?_ ?_)
    (((ζ _).2 fib_zeta).trans (Ideal.ker_le_comap _))⟩, fun I ⟨qI, l⟩ lI => ?_⟩
  · rw [Ideal.comap_comapₐ, fib_inc]; exact fun _ m => ge (Ideal.mem_sup_left (parallelIdeal_le_comap_block_locus U (pall_le_comap_sgn rfl m)))
  · rw [Ideal.comap_comapₐ, fib_comp_trn]; exact fun _ m => ge (Ideal.mem_sup_right (Ideal.mem_map_of_mem (RankInduction₂.turn O D _ e) (parallelIdeal_le_comap_block_locus U (pall_le_comap_sgn rfl m))))
  obtain ⟨B, _, _, f, rfl, -⟩ := exists_ker (O := O) I
  obtain ⟨⟨pa, eq, ti⟩, fζ⟩ := (sup_le_iff.1 l).imp (two_le f).1 (ζ f).1
  have qψ : (ker ((f.comp (inc O D _)).comp (sgn O D n))).IsPrime := (qI.comap (inc O D _)).comap (sgn O D n)
  have lψ : ker ((f.comp (inc O D _)).comp (sgn O D n)) ≤ (twoFlags 𝔶 S b e).comap (plainToLadder O D _) := by
    rw [JetLifting.hom_ext (plainToLadder O D _) (((fib O D n e).comp (inc O D _)).comp (sgn O D n)) (by rw [fib_inc, comp_sgn, comp_sgn, signInvolution_signInvolution, JetLifting.map_plainToLadder]; rfl)]
    exact fun _ m => lI m
  have back : (f.comp (inc O D _)).comp (put O D _ (-(p : PlainUniversalRingEmpty O D _) ^ (e + 1))) = f :=
    comp_ext_of_map_universal f ((inc O D _).comp (put O D _ _)) (.id O _) (by rw [← AlgHom.comp_assoc, map_comp_put_eq_withL pow_max, map_neg, map_pow, map_natCast, ← fζ, ← eq, AlgHom.comp_id])
  generalize f.comp (inc O D _) = φ at pa eq qψ lψ back
  rw [eq, fζ] at ti
  have pψ : conditionSolutionIdeal O 0 D.K.G (RankInduction₂.blk D b) S ≤ ker (φ.comp (sgn O D n)) := fun _ m => pa (pall_le_comap_sgn rfl m)
  obtain ⟨qG, eG⟩ := ba.prime qψ ⟨_, le_rfl, qψ, (sup_le_sup_left JetLifting.empty_cond_ideal_le _).trans pψ, fun j m =>
    (U.t_mem (at_tied U h) j).1 (by rw [← JetLifting.f_t JetLifting.map_plainToLadder]; exact le (lψ m))⟩
  have := twoFlags_le U h qG (JetLifting.all_le pψ) ?_ (JetLifting.lifts_le.2 ⟨JetLifting.flag_le.trans ((U.nice (at_blk U)).ge.trans (le_sup_left.trans ge)), lψ⟩)
  · rw [← back, ← sgn_sgn (le_sup_left.trans pa), fib]; exact fun r m => eG.le (this m)
  rintro _ ⟨v, hv, g, i, j, rfl⟩
  have := Ideal.mem_map_of_mem (plainToLadder O D _) (show qe ((p : PlainUniversalRingEmpty O D _) ^ (e + 1)) (uP O D Empty _) g i j ∈ ker (φ.comp (sgn O D n)) by
    rw [RingHom.mem_ker, map_qe, map_pow, map_natCast, comp_sgn]; exact qe_sg_eq_zero ((cond_le φ).1 (le_sup_right.trans pa)) (ti v hv) g i j)
  rw [map_qe, map_pow, map_natCast, JetLifting.map_plainToLadder] at this
  exact Ideal.mem_sup_right this

end ArtinAllFields.EF.Rat.Two

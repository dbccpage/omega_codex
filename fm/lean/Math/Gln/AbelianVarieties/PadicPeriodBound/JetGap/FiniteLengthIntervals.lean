import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Ground
import Gln.AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic
import Gln.AbcConjecture.Foundations.Places.Torsion.Determinant
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.Matrices.SmithNormalFormZMod

open Filter Topology Matrix Fintype NumberField
open scoped NNReal ENNReal
noncomputable section
namespace PeriodBoundJetGap
namespace Wi
open AbcFoundations HeightLimitLattices PP FiniteLengthSystem HeightLimitLattices.Gr

structure FiniteLengthInterval (M : Len.{0} ℤ) (ι : Type) [Fintype ι] where
  b : M.toPP.Sub ι
  O : M.toPP.Sub ι
  le : b ≤ O
  fin : M.rel O b ≠ ∞
  c : ℝ
  pos : 0 < c
namespace FiniteLengthInterval
variable {M : Len.{0} ℤ} {ι : Type} [Fintype ι] (w : FiniteLengthInterval M ι)
def L : Type := Set.Icc w.b w.O
instance : Lattice w.L := Set.Icc.lattice
instance : BoundedOrder w.L where
  top := ⟨w.O, w.le, le_rfl⟩
  le_top x := x.2.2
  bot := ⟨w.b, le_rfl, w.le⟩
  bot_le x := x.2.1
variable {w}
theorem ne_top {X Y : M.toPP.Sub ι} (h : X ≤ w.O) (h' : w.b ≤ Y) : M.rel X Y ≠ ∞ :=
  ne_top_of_le_ne_top w.fin ((M.rel_mono_left h _).trans (M.rel_anti_right _ h'))
def v (X : w.L) : ℝ := w.c * (M.rel X.1 w.b).toReal
theorem v_sub {X Y : w.L} (h : Y ≤ X) : v X = w.c * (M.rel X.1 Y.1).toReal + v Y := by
  rw [v, v, M.rel_add Y.2.1 h, ENNReal.toReal_add (ne_top X.2.2 Y.2.1) (ne_top Y.2.2 le_rfl), mul_add]
theorem to0 {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) : Tendsto (fun n => w.c * (f n).toReal) atTop (𝓝 0) := by
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul w.c
@[reducible] def vl : ValLat w.L where
  val := v
  modular X Y := by
    rw [v_sub (le_sup_right : Y ≤ X ⊔ Y), v_sub (inf_le_left : X ⊓ Y ≤ X)]
    change w.c * (M.rel (X.1 ⊔ Y.1) Y.1).toReal + _ + _ = w.c * (M.rel X.1 (X.1 ⊓ Y.1)).toReal + _ + _
    rw [M.rel_sup_left, M.rel_inf]; ring
  strict X Y h := by
    rw [v_sub h.le]
    exact lt_add_of_pos_left _ (mul_pos w.pos (ENNReal.toReal_pos (fun e => h.not_ge (M.strict e)) (ne_top Y.2.2 X.2.1)))
  up a h _ := by
    obtain ⟨B, h₁, h₂⟩ := M.complete.up (fun n => (a n).1) h (ne_top_of_le_ne_top w.fin (iSup_le fun n =>
      (M.rel_mono_left (a n).2.2 _).trans (M.rel_anti_right _ (a 0).2.1)))
    have l : B ≤ w.O := M.strict (le_antisymm (ge_of_tendsto' h₂ fun n => M.rel_anti_right _ (a n).2.2) zero_le)
    refine ⟨⟨B, (a 0).2.1.trans (M.strict (h₁ 0)), l⟩, fun n => M.strict (h₁ n), ?_⟩
    have := (to0 (w := w) h₂).const_sub (v (w := w) ⟨B, (a 0).2.1.trans (M.strict (h₁ 0)), l⟩)
    rw [sub_zero] at this
    exact this.congr fun n => by rw [v_sub (X := ⟨B, (a 0).2.1.trans (M.strict (h₁ 0)), l⟩) (Y := a n) (M.strict (h₁ n))]; ring
  down a h _ := by
    obtain ⟨B, h₁, h₂⟩ := M.complete.down (fun n => (a n).1) h (ne_top_of_le_ne_top w.fin (iSup_le fun n =>
      (M.rel_mono_left (a 0).2.2 _).trans (M.rel_anti_right _ (a n).2.1)))
    have l : w.b ≤ B := M.strict (le_antisymm (ge_of_tendsto' h₂ fun n => M.rel_mono_left (a n).2.1 _) zero_le)
    refine ⟨⟨B, l, (M.strict (h₁ 0)).trans (a 0).2.2⟩, fun n => M.strict (h₁ n), ?_⟩
    have := (to0 (w := w) h₂).add_const (v (w := w) ⟨B, l, (M.strict (h₁ 0)).trans (a 0).2.2⟩)
    rw [zero_add] at this
    exact this.congr fun n => (v_sub (X := a n) (Y := ⟨B, l, (M.strict (h₁ 0)).trans (a 0).2.2⟩) (M.strict (h₁ n))).symm
instance : RkLat w.L := @RkLat.ofValLat _ _ _ vl (by change w.c * (M.rel w.b w.b).toReal = 0; simp [M.rel_self])
theorem rel_eq (X Y : w.L) : ValLat.rel X Y = w.c * (M.rel X.1 Y.1).toReal := by
  change v X - v (X ⊓ Y) = _
  rw [v_sub (inf_le_left : X ⊓ Y ≤ X), add_sub_cancel_right]
  exact congrArg (fun a => w.c * a.toReal) (M.rel_inf X.1 Y.1)
def mk' (X : M.toPP.Sub ι) (h : X ≤ w.O) : w.L := ⟨X ⊔ w.b, le_sup_right, sup_le h w.le⟩
theorem val_mk (X h) : val (mk' (w := w) X h) = w.c * (M.rel X w.b).toReal := by
  change w.c * (M.rel (X ⊔ w.b) w.b).toReal = _
  rw [M.rel_sup_left]
def mp (u : Matrix ι ι ℤ) (h : w.O.map u ≤ w.O) : w.L →o w.L :=
  ⟨fun X => mk' (X.1.map u) ((Sub.map_mono u X.2.2).trans h), fun _ _ l => sup_le_sup_right (Sub.map_mono u l) _⟩
theorem mp_rel (u h) (X Y : w.L) : ValLat.rel (mp u h X) (mp u h Y) ≤ ValLat.rel X Y := by
  rw [rel_eq, rel_eq]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (ne_top X.2.2 Y.2.1)
    ((M.rel_sup_le _ _ _).trans (M.rel_map_le _ _ _))) w.pos.le
end FiniteLengthInterval

theorem map_add_le {R : Type} [CommRing R] {M : PP.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι R)
    (X : M.Sub ι) : X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [act_add]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

section
variable (A : Arith) (q : Nat.Primes) (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
abbrev oo := (A.pl q).T.o.pow ι
omit [Nonempty ι] in
theorem b_eq : (oo A q ι).map ((q.1 ^ d : ℤ) • (1 : Matrix ι ι ℤ)) = PlaceTorsion.win (A.pl q).T d ι := by
  have := Fact.mk q.2
  rw [A.ell q _ (PlaceTorsion.o_mem_C _) _ (pow_ne_zero _ (by exact_mod_cast q.2.ne_zero))]
  congr 2
  rw [padicValInt, Int.natAbs_pow, Int.natAbs_natCast, padicValNat.prime_pow]
variable {d} (hd : 0 < d)
def iv : FiniteLengthInterval (A.pl q).T.toLen ι where
  b := PlaceTorsion.win (A.pl q).T d ι
  O := oo A q ι
  le := b_eq A q d ι ▸ Sub.map_pow_le _ _
  fin := PlaceTorsion.rel_window_ne_top_of_pure PlaceTorsion.pure_o (Nat.cast_nonneg _)
  c := ((d : ℝ) * card ι)⁻¹
  pos := inv_pos.2 (mul_pos (Nat.cast_pos.2 hd) (Nat.cast_pos.2 card_pos))
variable {A q ι hd}
def mp (t : Matrix ι ι ℤ) : (iv A q ι hd).L →o (iv A q ι hd).L := FiniteLengthInterval.mp t (Sub.map_pow_le _ _)
theorem mp_val (t) (x : (iv A q ι hd).L) : (mp t x).1 = x.1.map t ⊔ PlaceTorsion.win (A.pl q).T d ι := rfl
def kr' (t : Matrix ι ι ℤ) : (iv A q ι hd).L := ⟨oo A q ι ⊓ (PlaceTorsion.win (A.pl q).T d ι).comap t,
  le_inf (iv A q ι hd).le (Sub.map_le_iff_le_comap.1 (PlaceTorsion.map_window_le_window _ _)), inf_le_left⟩
theorem mp_one (x : (iv A q ι hd).L) : mp 1 x = x := Subtype.ext (by rw [mp_val, Sub.map_one]; exact sup_eq_left.2 x.2.1)
theorem mp_mul (s t) (x : (iv A q ι hd).L) : mp (s * t) x = mp s (mp t x) := Subtype.ext (by
  rw [mp_val, mp_val, mp_val, Sub.map_sup, Sub.map_map, sup_assoc, sup_eq_right.2 (PlaceTorsion.map_window_le_window _ _)])
theorem mp_add (s t) (x : (iv A q ι hd).L) : mp (s + t) x ≤ mp s x ⊔ mp t x :=
  show _ ⊔ _ ≤ (mp s x).1 ⊔ (mp t x).1 from sup_le ((map_add_le _ _ _).trans (sup_le_sup le_sup_left le_sup_left))
    (le_sup_of_le_left le_sup_right)
theorem mp_pow (t) (x : (iv A q ι hd).L) : mp ((q.1 ^ d : ℤ) • t) x = ⊥ := Subtype.ext (by
  refine sup_eq_right.2 ?_
  rw [← Matrix.one_mul t, ← Matrix.smul_mul, ← Sub.map_map]
  exact (Sub.map_mono _ ((Sub.map_mono _ x.2.2).trans (Sub.map_pow_le _ _))).trans (b_eq A q d ι).le)
theorem rank (t) (x : (iv A q ι hd).L) : val (mp t x) + val (x ⊓ kr' t) = val x := by
  have a := FiniteLengthInterval.rel_eq x (kr' t)
  have b : val (mp t x) = _ := FiniteLengthInterval.val_mk (x.1.map t) ((Sub.map_mono t x.2.2).trans (Sub.map_pow_le _ _))
  have c : (A.pl q).T.rel x.1 (kr' (hd := hd) t).1 = (A.pl q).T.rel (x.1.map t) (PlaceTorsion.win (A.pl q).T d ι) := by
    have e : x.1 ⊓ (kr' (hd := hd) t).1 = x.1 ⊓ (PlaceTorsion.win (A.pl q).T d ι).comap t :=
      (inf_assoc _ _ _).symm.trans (congrArg (· ⊓ _) (inf_eq_left.2 x.2.2))
    rw [← PreLen.rel_inf, e, PreLen.rel_inf, ← PreLen.rel_map, PreLen.rel_sup_left]
  rw [c, ValLat.rel] at a
  exact eq_sub_iff_add_eq.1 (b.trans a.symm)
theorem mp_cong {s t : Matrix ι ι ℤ} (h : intCastMatrix₂ (ZMod (q.1 ^ d)) s = intCastMatrix₂ _ t) (x : (iv A q ι hd).L) : mp s x = mp t x := by
  have k : ∀ {s t : Matrix ι ι ℤ}, intCastMatrix₂ (ZMod (q.1 ^ d)) s = intCastMatrix₂ _ t → mp t x ≤ mp s x := fun {s t} h => by
    choose u hu using fun a b => (ZMod.intCast_eq_intCast_iff_dvd_sub (s a b) (t a b) _).1 (congrFun (congrFun h a) b)
    have : t = s + (q.1 ^ d : ℤ) • Matrix.of u := by
      ext a b
      have := hu a b
      simp only [Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
      push_cast at this
      linarith
    rw [this]
    exact (mp_add _ _ _).trans (by rw [mp_pow, sup_bot_eq])
  exact le_antisymm (k h.symm) (k h)
theorem val_le (t) (x : (iv A q ι hd).L) : val (mp t x) ≤ val x := by
  have := rank t x
  have : val (⊥ : (iv A q ι hd).L) ≤ val (x ⊓ kr' t) := ValLat.strict.monotone bot_le
  rw [RkLat.val_bot] at this
  linarith
theorem top (t) : val (mp t (⊤ : (iv A q ι hd).L)) = jetGapDef4 (AddMonoidHom.range (lin (intCastMatrix₂ (ZMod (q.1 ^ d)) t))) := by
  have := Fact.mk q.2
  obtain ⟨U, V, k, kd, e, cd⟩ := MumfordTateTateForms.T.exists_smithNormalForm_zmod_prime_pow q.1 d q.2 ι (intCastMatrix₂ _ t)
  have lf : ∀ a : Matrix ι ι (ZMod (q.1 ^ d)), ∃ a', intCastMatrix₂ _ a' = a := fun a => by
    choose f hf using fun x y => ZMod.intCast_surjective (a x y)
    exact ⟨.of f, Matrix.ext hf⟩
  obtain ⟨u, hu⟩ := lf U.1
  obtain ⟨u', hu'⟩ := lf U⁻¹.1
  obtain ⟨v, hv⟩ := lf V.1
  obtain ⟨v', hv'⟩ := lf V⁻¹.1
  let D : Matrix ι ι ℤ := diagonal fun i => (q.1 : ℤ) ^ k i
  have e₁ : mp v (⊤ : (iv A q ι hd).L) = ⊤ := top_unique (by
    conv_lhs => rw [← mp_one ⊤, ← mp_cong (s := v * v') (by rw [castM_mul, hv, hv', V.mul_inv, castM_one]), mp_mul]
    exact (mp v).monotone le_top)
  have e₂ : ∀ x : (iv A q ι hd).L, val (mp u x) = val x := fun x => le_antisymm (val_le _ _) (by
    conv_lhs => rw [← mp_one x, ← mp_cong (s := u' * u) (by rw [castM_mul, hu, hu', U.inv_mul, castM_one]), mp_mul]
    exact val_le _ _)
  have q0 : (q.1 : ℤ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  have l : PlaceTorsion.win (A.pl q).T d ι ≤ (oo A q ι).map D := by
    rw [← b_eq, show (q.1 ^ d : ℤ) • (1 : Matrix ι ι ℤ) = D * diagonal fun i => (q.1 : ℤ) ^ (d - k i) by
      rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
      exact congrArg _ (funext fun i => by rw [← pow_add, Nat.add_sub_cancel' (kd i)]), ← Sub.map_map]
    exact Sub.map_mono _ (Sub.map_pow_le _ _)
  have r := (A.pl q).T.rel_add l (Sub.map_pow_le D _)
  rw [PlaceTorsion.rel_o_pow_window _ (Nat.cast_nonneg _), PlaceTorsion.rel_o_det A q (by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ q0), det_diagonal, Finset.prod_pow_eq_pow_sum,
    padicValInt, Int.natAbs_pow, Int.natAbs_natCast, padicValNat.prime_pow] at r
  have r' := congrArg ENNReal.toReal r
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) (show (A.pl q).T.rel (Sub.map D (oo A q ι)) (PlaceTorsion.win (A.pl q).T d ι) ≠ ⊤ from
    FiniteLengthInterval.ne_top (w := iv A q ι hd) (Sub.map_pow_le D _) le_rfl),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast] at r'
  rw [mp_cong (t := u * D * v) (by
    rw [castM_mul, castM_mul, hu, hv, e]; congr 2
    rw [intCastMatrix₂, diagonal_map (by simp)]; simp), mp_mul, mp_mul, e₁, e₂]
  refine (FiniteLengthInterval.val_mk (w := iv A q ι hd) _ (Sub.map_pow_le D _)).trans ?_
  have s : ((∑ i, (d - k i) : ℕ) : ℝ) = d * card ι - (∑ i, k i : ℕ) := by
    push_cast [Nat.cast_sub (kd _)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have lq : Real.log q.1 ≠ 0 := (Real.log_pos (by exact_mod_cast q.2.one_lt)).ne'
  unfold jetGapDef4
  erw [cd]
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, s, ← mul_assoc, mul_div_mul_right _ _ lq, div_eq_inv_mul, mul_comm (card ι : ℝ)]
  exact congrArg _ (eq_sub_of_add_eq' r'.symm)
def rd (S : A.M.Sub ι) : (iv A q ι hd).L := FiniteLengthInterval.mk' (A.bar q S) (A.bar_pure q S).1.2.1
theorem val_auxMap_eq (S : A.M.Sub ι) : val (rd (q := q) (hd := hd) S) = (card ι : ℝ)⁻¹ * lg S := by
  refine (FiniteLengthInterval.val_mk (w := iv A q ι hd) _ (A.bar_pure q S).1.2.1).trans ?_
  change ((d : ℝ) * card ι)⁻¹ * ((A.pl q).T.rel _ (PlaceTorsion.win _ _ _)).toReal = _
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [PlaceTorsion.rel_window_of_pure₂ (A.bar_pure q S).1 (Nat.cast_nonneg _), (A.bar_pure q S).2,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (length_nonneg₃ _))]
  field_simp
theorem gap {x y : (iv A q ι hd).L} {X Y} (l : y ≤ x) (hx : x.1 = X ⊔ PlaceTorsion.win (A.pl q).T d ι)
    (hy : y.1 = Y ⊔ PlaceTorsion.win (A.pl q).T d ι) (f : (A.pl q).T.rel X Y ≠ ⊤) :
    val x ≤ val y + ((A.pl q).T.rel X Y).toReal / (d * card ι) := by
  change FiniteLengthInterval.v _ ≤ FiniteLengthInterval.v _ + _
  rw [FiniteLengthInterval.v_sub l, add_comm, hx, hy, div_eq_inv_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono f (PreLen.rel_sup_le _ _ _ _)) (iv A q ι hd).pos.le)
theorem interval_map_reduction (t) (S : A.M.Sub ι) : (mp t (rd (q := q) (hd := hd) S)).1 = (A.bar q S).map t ⊔ PlaceTorsion.win (A.pl q).T d ι := by
  change Sub.map t (_ ⊔ PlaceTorsion.win _ _ _) ⊔ PlaceTorsion.win _ _ _ = _
  rw [Sub.map_sup, sup_assoc, sup_eq_right.2 (PlaceTorsion.map_window_le_window _ _)]
theorem le_iff {x y : (iv A q ι hd).L} : x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl
theorem sup_val (x y : (iv A q ι hd).L) : (x ⊔ y).1 = x.1 ⊔ y.1 := rfl
theorem interval_reduction_spec (S : A.M.Sub ι) : (rd (q := q) (hd := hd) S).1 = A.bar q S ⊔ PlaceTorsion.win (A.pl q).T d ι := rfl
theorem rd_mono {S S' : A.M.Sub ι} (l : S ≤ S') : rd (q := q) (hd := hd) S ≤ rd S' := by
  rw [le_iff, interval_reduction_spec, interval_reduction_spec]; exact sup_le_sup_right ((A.bar q).monotone l) _
theorem rm (t) (S : A.M.Sub ι) : mp t (rd (q := q) (hd := hd) S) ≤ rd (Arith.img t S) := by
  rw [le_iff, interval_map_reduction, interval_reduction_spec]; exact sup_le_sup_right (A.bar_map q t S) _
def red : LengthPreservingMonotoneMap (Tm A.toLeveledPartitionPartyModel ι) (iv A q ι hd).L where
  f := ⟨fun x => rd (x ()), fun _ _ l => rd_mono (l ())⟩
  hv x := (val_auxMap_eq _).trans (val_eq_inv_card_mul_length x).symm
  ht := top_unique (le_iff.2 (le_trans (Arith.bar_top q).ge (le_sup_left.trans (interval_reduction_spec ⊤).ge)))
theorem le_ker (t) (x : (iv A q ι hd).L) : x ≤ kr' t ↔ mp t x = ⊥ := by
  rw [← le_bot_iff, le_iff, le_iff, mp_val]
  change x.1 ≤ oo A q ι ⊓ (PlaceTorsion.win (A.pl q).T d ι).comap t ↔ _ ≤ PlaceTorsion.win (A.pl q).T d ι
  rw [le_inf_iff, sup_le_iff, Sub.map_le_iff_le_comap]
  exact ⟨fun h => ⟨h.2, le_rfl⟩, fun h => ⟨x.2.2, h.1⟩⟩
theorem mp_sup (t) (x y : (iv A q ι hd).L) : mp t (x ⊔ y) = mp t x ⊔ mp t y := Subtype.ext (by
  rw [sup_val, mp_val, mp_val, mp_val, sup_val, Sub.map_sup, sup_sup_distrib_right])
theorem mp_smul (c : ℤ) (t) (x : (iv A q ι hd).L) : mp (c • t) x ≤ mp t x := by
  rw [le_iff, mp_val, mp_val]; exact sup_le_sup_right (Sub.map_smul_le c t x.1) _
theorem val_reduction_sup (S S' : A.M.Sub ι) (f : A.tauAtE q (fromCols (1 : Matrix ι ι ℤ) 1) (Arith.subDirectSum S S') ≠ ⊤) :
    val (rd (q := q) (hd := hd) (S ⊔ S')) ≤ val (rd (q := q) (hd := hd) S ⊔ rd S') + A.supDef q S S' / (d * card ι) := by
  have e : intCastMatrix₂ ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    rw [intCastMatrix₂, fromCols_map, ← intCastMatrix₂, castM_one]
  rw [Arith.tauAtE, e, Sub.map_fromCols, A.bar_oplus, Sub.map_fromCols] at f
  simp only [Sub.map_one] at f
  exact gap (sup_le (rd_mono le_sup_left) (rd_mono le_sup_right)) (interval_reduction_spec _)
    (by rw [sup_val, interval_reduction_spec, interval_reduction_spec, ← sup_sup_distrib_right]) f
theorem val_auxMap_map (t) (S : A.M.Sub ι) (f : A.tauAtE q t S ≠ ⊤) : val (rd (q := q) (hd := hd) (Arith.img t S)) ≤
    val (mp t (rd (q := q) (hd := hd) S)) + A.tauAt q t S / (d * card ι) := gap (rm t S) (interval_reduction_spec _) (interval_map_reduction t S) f
end
end Wi
open Wi in
theorem window_proposition : WnStmt := fun A q _ ι _ _ _ hd =>
  ⟨{ T := (iv A q ι hd).L, red := red, mp := mp, ker := kr', le_ker := le_ker, mp_sup := mp_sup, mp_one := mp_one
     mp_mul := mp_mul, mp_add := mp_add, mp_smul := mp_smul, mp_pow := mp_pow, rank := Wi.rank, top := Wi.top
     red_map := fun t S => ⟨rm t S, val_auxMap_map t S⟩, red_sup := val_reduction_sup }⟩

end PeriodBoundJetGap

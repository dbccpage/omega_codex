import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic
import Gln.AbcConjecture.Foundations.Places.Volume
import Gln.AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus
import Gln.AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Elements

open Matrix
open scoped ENNReal
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Arith PP
variable {A : Arith} (dg : Degree A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem cast_num (g : Matrix κ ι ℚ) : intCastMatrix₂ ℚ g.num = (g.den : ℚ) • g := by
  ext i j
  have h : (g.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 g.den_ne_zero
  have := g.num_div_den i j
  rw [div_eq_iff h] at this
  simp [intCastMatrix₂, this, mul_comm]
theorem map_smul' {q : ℚ} (hq : q ≠ 0) (g : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (S.map (q • g) : A.M.Sub κ) = S.map g := Sub.map_smul_of_isUnit hq.isUnit g S
theorem rationalKer_smul {q : ℚ} (hq : q ≠ 0) (g : Matrix κ ι ℚ) (S : A.M.Sub ι) : kerQ (q • g) S = kerQ g S := by
  have : (Sub.comap (q • g) ⊥ : A.M.Sub ι) = Sub.comap g ⊥ :=
    eq_of_forall_le_iff fun T => by rw [← Sub.map_le_iff, ← Sub.map_le_iff, map_smul' hq]
  rw [kerQ, this]
omit [Fintype ι] [Fintype μ] in
theorem castMatrix_rat_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intCastMatrix₂ ℚ (s * t) = intCastMatrix₂ ℚ s * intCastMatrix₂ ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
omit [Fintype ι] [Fintype κ] in
theorem castMatrix_rat_smul (q : ℤ) (t : Matrix κ ι ℤ) : intCastMatrix₂ ℚ (q • t) = (q : ℚ) • intCastMatrix₂ ℚ t := by ext; simp [intCastMatrix₂]
omit [Fintype ι] [Fintype κ] in
theorem castMatrix_rat_inj {t t' : Matrix κ ι ℤ} (h : intCastMatrix₂ ℚ t = intCastMatrix₂ ℚ t') : t = t' := by
  ext i j
  have := congrFun (congrFun h i) j
  simpa [intCastMatrix₂] using this
theorem map_rationalKer_mul (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    ((kerQ (s * t) S).map t : A.M.Sub κ) = kerQ s (S.map t) := by
  rw [kerQ, ← Sub.comap_comap, Sub.map_inf_comap]
theorem word_kerQ (g : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.Word S) : A.Word (kerQ g S) :=
  word_inf h (word_comap _ word_bot)

include dg
theorem tau_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Word S) :
    A.tau (q • t) S = A.tau t S + lg (img t S) * Real.log |(q : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  rw [tau_eq (dg.summable _ _ h), tau_eq (dg.summable _ _ h), torsionENNReal_smul hq,
    ENNReal.toReal_add (dg.summable _ _ h) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (length_nonneg₃ _) (Real.log_nonneg h1))]
theorem rationalIndex_eq_sub_log {q : ℚ} (hq : q ≠ 0) {t : Matrix κ ι ℤ} {g : Matrix κ ι ℚ} (e : intCastMatrix₂ ℚ t = q • g)
    {S : A.M.Sub ι} (h : A.Word S) :
    tauQ g S = A.tau t S - lg (S.map g : A.M.Sub κ) * Real.log |(q : ℝ)| := by
  have hd : (g.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 g.den_ne_zero
  have e' : ((q.den : ℤ) * (g.den : ℤ)) • t = q.num • g.num := castMatrix_rat_inj (by
    rw [castMatrix_rat_smul, castMatrix_rat_smul, e, cast_num, smul_smul, smul_smul]
    congr 1
    push_cast
    rw [← Rat.mul_den_eq_num]; ring)
  have h₁ := tau_smul dg (q := (q.den : ℤ) * (g.den : ℤ))
    (mul_ne_zero (Nat.cast_ne_zero.2 q.den_nz) (Nat.cast_ne_zero.2 g.den_ne_zero)) t h
  have h₂ := tau_smul dg (Rat.num_ne_zero.2 hq) g.num h
  rw [e', h₂, img, img, e, cast_num, map_smul' hq, map_smul' hd] at h₁
  have hn : (q.num : ℝ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hqd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have hd' : (g.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 g.den_ne_zero
  simp only [Real.log_abs] at h₁ ⊢
  push_cast at h₁
  rw [hn, Real.log_mul hq' hqd, Real.log_mul hqd hd'] at h₁
  rw [tauQ]
  linarith
theorem tau_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Word S) :
    A.tau (s * t) S + A.tau t (Arith.ker (s * t) S) = A.tau s (img t S) + A.tau t S := by
  have hk := word_ker (s * t) h
  have hi : A.Word (img t S) := word_map _ h
  have e : (Arith.ker (s * t) S).map (intCastMatrix₂ ℚ t) = Arith.ker s (img t S) := by
    rw [Arith.ker, castMatrix_rat_mul]; exact map_rationalKer_mul _ _ S
  rw [tau_eq (dg.summable _ _ h), tau_eq (dg.summable _ _ h), tau_eq (dg.summable _ _ hk),
    tau_eq (dg.summable _ _ hi), ← ENNReal.toReal_add (dg.summable _ _ h) (dg.summable _ _ hk),
    ← ENNReal.toReal_add (dg.summable _ _ hi) (dg.summable _ _ h)]
  congr 1
  simp only [eTotalTorsion, ← ENNReal.tsum_add, ← mul_add]
  refine tsum_congr fun ℓ => ?_
  rw [← tauAtE_mul ℓ s t S, tauAtE.eq_1 A ℓ t, e]
theorem rationalIndex_mul (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.Word S) :
    tauQ (s * t) S + tauQ t (kerQ (s * t) S) = tauQ s (S.map t : A.M.Sub κ) + tauQ t S := by
  have hs : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 s.den_ne_zero
  have ht : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 t.den_ne_zero
  have e : intCastMatrix₂ ℚ (s.num * t.num) = ((s.den : ℚ) * t.den) • (s * t) := by
    rw [castMatrix_rat_mul, cast_num, cast_num, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h₁ := tau_mul dg s.num t.num h
  have ek : Arith.ker (s.num * t.num) S = kerQ (s * t) S := by
    rw [← rationalKer_smul (mul_ne_zero hs ht), ← e]
  rw [ek, img, cast_num, map_smul' ht] at h₁
  have h₂ := length_eq_map_add_ker s (S.map t : A.M.Sub κ)
  rw [rationalIndex_eq_sub_log dg (mul_ne_zero hs ht) e h, tauQ, tauQ, tauQ, map_rationalKer_mul, Real.log_abs, h₂, Sub.map_map]
  push_cast
  rw [Real.log_mul (Nat.cast_ne_zero.2 s.den_ne_zero) (Nat.cast_ne_zero.2 t.den_ne_zero)]
  linarith
omit dg in
theorem map_congr' {R : Type} [CommRing R] {M : PP.{0} R} {t t' : Matrix κ ι R} {S : M.Sub ι}
    (h : S ≤ Sub.comap (t - t') ⊥) : S.map t = S.map t' := by
  have e : ∀ x ∈ S.1, act M.W t x = act M.W t' x := fun x hx => by
    have : act M.W (t - t') x = 0 := h hx
    rwa [act_sub, sub_eq_zero] at this
  exact Sub.ext fun y => ⟨fun ⟨x, hx, e'⟩ => ⟨x, hx, (e x hx).symm.trans e'⟩, fun ⟨x, hx, e'⟩ => ⟨x, hx, (e x hx).trans e'⟩⟩
omit dg in
theorem tau_congr {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : img (t - t') S = ⊥) : A.tau t S = A.tau t' S := by
  have h' : S ≤ Sub.comap (intCastMatrix₂ ℚ (t - t')) ⊥ := Sub.map_le_iff.1 h.le
  have e : intCastMatrix₂ ℚ (t - t') = intCastMatrix₂ ℚ t - intCastMatrix₂ ℚ t' := by ext; simp [intCastMatrix₂]
  refine tsum_congr fun ℓ => ?_
  have hb := bar_ker ℓ (t - t') S
  rw [Arith.ker, inf_eq_left.2 h'] at hb
  rw [tauAt, tauAt, map_congr' (e ▸ h'), map_congr' (hb.le.trans inf_le_right)]
theorem rationalIndex_congr {t t' : Matrix κ ι ℚ} {S : A.M.Sub ι} (h : A.Word S)
    (z : (S.map (t - t') : A.M.Sub κ) = ⊥) : tauQ t S = tauQ t' S := by
  have hq : (t.den : ℚ) * t'.den ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero) (Nat.cast_ne_zero.2 t'.den_ne_zero)
  have e : intCastMatrix₂ ℚ ((t'.den : ℤ) • t.num) = ((t.den : ℚ) * t'.den) • t := by
    rw [castMatrix_rat_smul, cast_num, smul_smul, mul_comm]; rfl
  have e' : intCastMatrix₂ ℚ ((t.den : ℤ) • t'.num) = ((t.den : ℚ) * t'.den) • t' := by
    rw [castMatrix_rat_smul, cast_num, smul_smul]; rfl
  have e'' : intCastMatrix₂ ℚ ((t'.den : ℤ) • t.num - (t.den : ℤ) • t'.num) = ((t.den : ℚ) * t'.den) • (t - t') := by
    rw [smul_sub, ← e, ← e']; ext; simp [intCastMatrix₂]
  rw [rationalIndex_eq_sub_log dg hq e h, rationalIndex_eq_sub_log dg hq e' h, map_congr' (Sub.map_le_iff.1 z.le),
    tau_congr (by rw [img, e'', map_smul' hq, z])]
omit dg in
theorem rationalIndex_eq_zero_of_map_eq_bot {t : Matrix κ ι ℚ} {S : A.M.Sub ι} (z : (S.map t : A.M.Sub κ) = ⊥) : tauQ t S = 0 := by
  have e : ∀ ℓ, A.tauAt ℓ t.num S = 0 := fun ℓ => by
    rw [tauAt, cast_num, map_smul' (Nat.cast_ne_zero.2 t.den_ne_zero), z, bar_bot, (A.pl ℓ).T.rel_of_le bot_le]
    rfl
  simp [tauQ, tau, e, z, length_bot₂]
omit dg in
theorem rationalIndex_intCast (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : tauQ (intCastMatrix₂ ℚ t) S = A.tau t S := by
  have h₁ : (intCastMatrix₂ ℚ t).den = 1 := den_map_intCast t
  have h₂ : (intCastMatrix₂ ℚ t).num = t := num_map_intCast t
  simp [tauQ, h₁, h₂]
theorem rationalIndex_fromBlocks {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.Word S) (h' : A.Word S') :
    tauQ (fromBlocks t 0 0 t') (S.oplus S' : A.M.Sub (ι ⊕ ι')) = tauQ t S + tauQ t' S' := by
  have hq : (t.den : ℚ) * t'.den ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero) (Nat.cast_ne_zero.2 t'.den_ne_zero)
  have e : intCastMatrix₂ ℚ ((t'.den : ℤ) • t.num) = ((t.den : ℚ) * t'.den) • t := by
    rw [castMatrix_rat_smul, cast_num, smul_smul, mul_comm]; rfl
  have e' : intCastMatrix₂ ℚ ((t.den : ℤ) • t'.num) = ((t.den : ℚ) * t'.den) • t' := by
    rw [castMatrix_rat_smul, cast_num, smul_smul]; rfl
  have e'' : intCastMatrix₂ ℚ (fromBlocks ((t'.den : ℤ) • t.num) 0 0 ((t.den : ℤ) • t'.num)) =
      ((t.den : ℚ) * t'.den) • fromBlocks t 0 0 t' := by
    rw [fromBlocks_smul, ← e, ← e']; ext (i | i) (j | j) <;> simp [intCastMatrix₂]
  have ho := word_osum_of_word h h'
  have key : ∀ (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
      A.tau (fromBlocks u 0 0 u') (subDirectSum S S') = A.tau u S + A.tau u' S' := fun u u' => by
    rw [tau_eq (dg.summable _ _ ho), tau_eq (dg.summable _ _ h), tau_eq (dg.summable _ _ h'),
      ← ENNReal.toReal_add (dg.summable _ _ h) (dg.summable _ _ h')]
    simp only [eTotalTorsion, tauAtE_fromBlocks_osum, mul_add, ENNReal.tsum_add]
  rw [rationalIndex_eq_sub_log dg hq e h, rationalIndex_eq_sub_log dg hq e' h', rationalIndex_eq_sub_log dg hq e'' ho, key, Sub.map_fromBlocks, length_oplus]
  ring

theorem tauLaws : TauLaws dg where
  int t S h := ⟨rationalIndex_intCast t S, by rw [tau_eq (dg.summable _ _ h)]; exact ENNReal.toReal_nonneg⟩
  smul q g S h hq := by
    have hd : ((q • g).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q • g).den_ne_zero
    rw [rationalIndex_eq_sub_log dg (mul_ne_zero hd hq) ((cast_num (q • g)).trans (smul_smul ..)) h, tauQ, map_smul' hq]
    simp only [Real.log_abs]
    push_cast
    rw [Real.log_mul (Nat.cast_ne_zero.2 (q • g).den_ne_zero) (by exact_mod_cast hq)]
    ring
  mul s t S h := rationalIndex_mul dg s t h
  mul_inj s t S h z := by rw [← rationalIndex_mul dg s t h, rationalIndex_eq_zero_of_map_eq_bot ((map_rationalKer_mul s t S).trans z), add_zero]
  congr t t' S h z := rationalIndex_congr dg h z
  zero t S _ z := rationalIndex_eq_zero_of_map_eq_bot z
  split t s S _ e := by simp [rationalIndex_intCast, tau, tauAt_eq, tauAtE_split _ e]
  osum t t' S S' h h' := rationalIndex_fromBlocks dg t t' h h'
  act g t S := by
    rw [tauQ, tauQ, ← (A.act.hom g).app_map, A.act_length]
    simp only [tau, tauAt_eq, tauAtE_act]
  deg_bot _ _ := dg.deg_bot
  deg_pi _ h := dg.deg_pi h
  deg_dsum _ h := dg.deg_tensorDirectSum h
  deg_step U h := (neg_le_neg Real.binEntropy_le_log_two).trans (dg.step U h)

end HeightLimitLattices

import Gln.ForMathlib.WittVector.SecondCoeff
import Gln.GaussianModel.AbcAndZeta.WittVanishing.ForcedRelation
import Gln.GaussianModel.AbcAndZeta.WittVanishing.VanishingRange
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetElimination.Main
import Gln.GaussianModel.AbcAndZeta.Vojta.Abc.AuxiliaryPolynomial
import Gln.GaussianModel.AbcAndZeta.Vojta.Abc.Chart
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet Real Module NumberField WittVanishing WittVanishing.Atlas OrderWithModulus
  Size

noncomputable section

namespace Abc

section Roots

open Valuation WittVector

variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CommRing S] [Algebra K S]

variable {v : Valuation S NNReal} [v.IsTrivialOn K] {m i : ℕ} {s t : ℝ}

theorem _root_.Valuation.SizeLEUpToDerivatives.add {z a : WittVector p S}
    (hz : v.SizeLEUpToDerivatives K (m + 1) s t z) (ht : 0 ≤ t) (ha : v.WittSizeLE K (m + 1) s a) :
    v.SizeLEUpToDerivatives K (m + 1) s t (z + a) :=
  ⟨hz.first.add fun j hj ↦ ha j (by omega), hz.deriv.add (ha.mono (le_add_of_nonneg_right ht))⟩

variable [CharP S p]

theorem _root_.WittVector.pow_succ_coeff_one (z : WittVector p S) (n : ℕ) :
    (z ^ (n + 1)).coeff 1 = (n + 1) • (z.coeff 0 ^ (p * n) * z.coeff 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_coeff_one, ih, ← constantCoeff_apply, map_pow, constantCoeff_apply]
    ring

theorem sizeLEUpToDerivatives_of_pow [CharP K p] (depth : i = 0 ∨ m = 1)
    (lt : i + 1 < p) (hs : 0 ≤ s)
    {u b : WittVector p S} (ne : v (u.coeff 0) ≠ 0) (hu : v.WittSizeLE K (m + 1) s (u ^ (i + 1)))
    (hub : v.WittSizeLE K (m + 1) s (u ^ i * b)) (hb : v.WittSizeLE K (m + 1) s (b ^ (i + 1))) :
    v.SizeLEUpToDerivatives K (m + 1) s (i * (s - log (v (u.coeff 0)))) u ∧
      v.SizeLEUpToDerivatives K (m + 1) s (i * (s - log (v (u.coeff 0)))) b := by
  have head {z : WittVector p S} (hz : v.WittSizeLE K (m + 1) s (z ^ (i + 1))) :
      z.coeff 0 ∈ v.ball K s := by
    have power : z.coeff 0 ^ (i + 1) ∈ v.ball K s := by
      simpa [← constantCoeff_apply] using hz.coeff_zero_mem_ball m.succ_pos
    exact mem_ball_of_pow_mem i.succ_ne_zero
      (ball_mono (le_mul_of_one_le_left hs (by simp)) power)
  obtain rfl | rfl := depth
  · exact ⟨⟨by simpa [IsIsobaricBelow] using head hu, by simpa using hu⟩,
      ⟨by simpa [IsIsobaricBelow] using head hb, by simpa using hub⟩⟩
  have second {z : WittVector p S} (hz : v.WittSizeLE K 2 s (z ^ (i + 1))) :
      z.coeff 0 ^ (p * i) * z.coeff 1 ∈ v.ball K (p * s) := by
    have unit : ((i + 1 : ℕ) : K) ≠ 0 :=
      mt (CharP.cast_eq_zero_iff K p _).1 (Nat.not_dvd_of_pos_of_lt i.succ_pos lt)
    rw [← Submodule.smul_mem_iff _ unit, Nat.cast_smul_eq_nsmul, ← pow_succ_coeff_one]
    simpa using hz 1 one_lt_two
  have mixed : u.coeff 0 ^ (p * i) * b.coeff 1 ∈ v.ball K (p * s) := by
    obtain le | le := le_total (v (u.coeff 0)) (v (b.coeff 0))
    · refine le_trans (NNReal.coe_le_coe.2 ?_) (second hb)
      grw [map_mul, map_mul, map_pow, map_pow, le]
    have leibniz (z : WittVector p S) : (u ^ i * z).coeff 1 =
        u.coeff 0 ^ (p * i) * z.coeff 1 + z.coeff 0 ^ p * (u ^ i).coeff 1 := by
      simp [mul_coeff_one, ← constantCoeff_apply, ← pow_mul, mul_comm, add_comm]
    have large : u.coeff 0 ^ p * (u ^ i).coeff 1 ∈ v.ball K (p * s) :=
      (add_mem_cancel_left (second hu)).1 (by simpa [pow_succ, leibniz] using hu 1 one_lt_two)
    have small : b.coeff 0 ^ p * (u ^ i).coeff 1 ∈ v.ball K (p * s) := by
      refine le_trans (NNReal.coe_le_coe.2 ?_) large
      grw [map_mul, map_mul, map_pow, map_pow, le]
    exact (add_mem_cancel_right small).1 (by simpa [leibniz] using hub 1 one_lt_two)
  have nonneg : 0 ≤ i * (s - log (v (u.coeff 0))) := by
    positivity [sub_nonneg.2 (log_le_of_mem_ball ne (head hu))]
  have size {z : WittVector p S} (first : z.coeff 0 ∈ v.ball K s)
      (mem : u.coeff 0 ^ (p * i) * z.coeff 1 ∈ v.ball K (p * s)) :
      v.SizeLEUpToDerivatives K 2 s (i * (s - log (v (u.coeff 0)))) z := by
    refine ⟨by simpa [IsIsobaricBelow], ?_⟩
    rintro (_ | _ | _) hj
    · exact ball_mono (by simpa) first
    · refine ball_mono ?_ (mem_ball_sub_log_of_mul_mem (by simp [ne]) mem)
      simp
      nlinarith [show 0 ≤ p * (i * s) by positivity]
    · omega
  exact ⟨size (head hu) (second hu), size (head hb) mixed⟩

end Roots

structure FormBounds where
  m : ℕ
  (D M : ℕ)
  (r e : ℕ)
  X : ℕ
  D_le : D ≤ M
  M_mem : M ∈ Set.Ioc 0 X
  le_r : 32 ≤ r
  e_mem : e ∈ Set.Ioc 0 r
  mul_le : (2 * r + m) * e ≤ X
  pole_le : D + (2 * r + 1) * M ≤ X ^ 2
  exists_isAuxiliary (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : X < p →
    ∃ P : JetRing K fun _ : Unit ↦ m + 1,
      IsAuxiliary p M r (fun (c : Fin 2) j ↦ C (Nat.cast c) + MvPolynomial.X j)
        (fun _ ↦ poleOrder D D M) P ∧
      (e = 1 ∨ m = 1 ∧ P ∈ weightLE K (levelWeight p _) (D * p ^ m))

namespace FormBounds

variable (B : FormBounds) (A : Type) [CommRing A]

abbrev atlas : Atlas A (Fin 3) Unit where
  J := Unit
  den _ := .X 2
  chartFamily _ :=
    { ChartIndex := Chart B.r B.e, CoordIndex := Fin 4, coordWeight := 0, γ := 0
      coord f := f.localInteger (.X (.inl 1)) (unitVarPow A 2 () f.scaled 1)
        ((.X (.inl 0) - Nat.cast f.c) * unitVarPow A 2 () f.scaled (-f.k))
      multiplier f := unitVarPow A 2 () f.scaled (B.X ^ 2 * f.poleExponent B.D B.M + B.X) }

variable {A} in
abbrev point (x y : A) (u : Aˣ) : Fin 3 ⊕ Unit → A := Sum.elim ![x, y, u] fun _ ↦ u⁻¹.val

variable {B A}

section Values

variable {R : Type} [CommRing R] (φ : A →+* R) (x y : R) (u : Rˣ) (f : Chart B.r B.e)

theorem eval₂_point_unitVarPow (n : ℤ) :
    eval₂ φ (point x y u) (unitVarPow A 2 () f.scaled n) = (f.scale u ^ n).val :=
  eval₂_unitVarPow _ n φ u rfl rfl

theorem eval₂_coord (l) : eval₂ φ (point x y u) (((B.atlas A).chartFamily ()).coord f l) =
    f.localInteger y (f.scale u).val (f.coordinate x u) l := by
  have shift_eq : eval₂ φ (point x y u) (f.shift (.X (.inl 1))) = f.shift y := by
    cases eq : f.shifted <;> simp [Chart.shift, eq]
  fin_cases l <;>
    simp [Chart.localInteger, Chart.coordinate, shift_eq, eval₂_point_unitVarPow, -zpow_neg]

end Values

variable (B)

theorem mul_le_X : 2 * (B.r * B.e) ≤ B.X := by nlinarith [B.mul_le]

theorem add_le_X : 2 * B.r + B.m ≤ B.X := (Nat.le_mul_of_pos_right _ B.e_mem.1).trans B.mul_le

theorem le_X : 64 ≤ B.X := by linarith [B.add_le_X, B.le_r]

theorem pow_mono {i j : ℕ} (le : i ≤ j := by omega) : B.X ^ i ≤ B.X ^ j :=
  Nat.pow_le_pow_right (B.M_mem.1.trans_le B.M_mem.2) le

abbrev size : ℕ := B.X ^ (2 * B.m + 7)

theorem natAbs_exponent_le (f : Chart B.r B.e) :
    (B.X ^ 2 * f.poleExponent B.D B.M + B.X).natAbs ≤ B.X ^ 6 := by
  have r_le : B.r ≤ B.X := by linarith [B.add_le_X]
  have pole_le : (poleOrder B.D B.D B.M fun _ : Unit ↦ f.k).natAbs ≤ B.D + B.r * B.M := by
    simpa using natAbs_poleOrder_le (e := fun _ : Unit ↦ f.k) B.D_le (by grind)
  calc _ ≤ B.X ^ 2 * (B.X + B.X * B.X + B.X * B.X) + B.X := by
        grw [Int.natAbs_add_le, Int.natAbs_mul, Chart.poleExponent, Int.natAbs_add_le, pole_le]
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        grw [f.i.2, B.e_mem.2, r_le, B.D_le, B.M_mem.2]
    _ ≤ 4 * B.X ^ 5 := by
        linarith [B.pow_mono (i := 1) (j := 5), B.pow_mono (i := 3) (j := 5),
          B.pow_mono (i := 4) (j := 5)]
    _ ≤ B.X ^ 6 := by grw [show 4 ≤ B.X by linarith [B.le_X], ← pow_succ']

theorem sizeLE (C : Set A) : (B.atlas A).SizeLE B.size C (100 * (B.r * B.e)) := by
  have le_r := B.le_r
  have le_X := B.add_le_X
  let ball (g : ℕ) := smallPolysOver g C (Fin 3 ⊕ Unit)
  have mono {g g'} (le : g ≤ g') : ball g ⊆ ball g' := smallPolysOver_mono le subset_rfl
  have coord_mem (f l) : ((B.atlas A).chartFamily ()).coord f l ∈ ball (B.X ^ 2) := by
    have i_lt : f.i < B.X := by nlinarith [f.i.2, B.mul_le_X]
    have shift_mem : f.shift (.X (.inl 1)) ∈ ball 1 := by
      unfold Chart.shift
      cases f.shifted
      exacts [zero_mem_smallPolyValues, X_mem_smallPolysOver _]
    have w_mem : (.X (.inl 0) - (f.c : ℕ)) * unitVarPow A 2 () f.scaled (-f.k) ∈ ball (2 + B.r) :=
      mul_mem_smallPolyValues_add
        (sub_mem_smallPolyValues_succ (X_mem_smallPolysOver _)
          (natCast_mem_smallPolyValues f.c.is_le))
        (unitVarPow_mem_smallPolysOver _ (by grind))
    have b_mem := sub_mem_smallPolyValues_succ w_mem (mono (by omega) shift_mem)
    have power_mem (n : ℕ) : unitVarPow A 2 () f.scaled 1 ^ n ∈ ball (n * 1) :=
      pow_mem_smallPolyValues_mul (unitVarPow_mem_smallPolysOver _ (by simp)) n
    fin_cases l
    · exact mono (by nlinarith) shift_mem
    · exact mono (by nlinarith) (power_mem _)
    · exact mono (by nlinarith) (mul_mem_smallPolyValues_add (power_mem _) b_mem)
    · exact mono (by nlinarith) (pow_mem_smallPolyValues_mul b_mem _)
  have card_eq : Nat.card (Chart B.r B.e) = 8 * (2 * B.r + 1) * B.e := by
    rw [← Nat.card_congr (proxy_equiv% (Chart B.r B.e))]
    simp [show (B.r + 1 + B.r : ℤ).toNat = 2 * B.r + 1 by omega]
    ring
  exact
    { width_le := by
        simp [width, ChartFamily.width, card_eq]
        nlinarith [B.e_mem.1]
      den _ := smallPolysOver_mono (B.pow_mono (i := 0)) subset_rfl (X_mem_smallPolysOver 2)
      coord _ f l := mono B.pow_mono (coord_mem f l)
      mult _ f := unitVarPow_mem_smallPolysOver _ ((B.natAbs_exponent_le f).trans B.pow_mono) }

variable {F : Type} [Field F] [NumberField F] [HasBasesInIntervals F] {E : ℕ}
  {R : OrderWithModulus F}
  (hE : 2 ^ 40 * (100 * (B.r * B.e) + 8) * (B.m + 1) * (2 * B.m + 7) ≤ E)
  (supplied : SmallInterpolantsAbove (B.m + 1) 1 R.toSubring)

include hE supplied in
theorem inVanishingRange {H : ℝ}
    (large : B.X ^ E * (1 + log (finrank ℚ F)) ^ logDegreeExponent (B.m + 1) ≤ H)
    (defect_le : R.minkowskiThreshold ≤ H) :
    InVanishingRange R (100 * (B.r * B.e) + 8) 2 (B.m + 1) B.size 0 H := by
  have le_X : 2 ^ 2 ≤ B.X := by linarith [B.le_X]
  have two_pow_le : 2 ^ (B.m + 1 + 8) ≤ B.size := by
    grw [size, ← le_X, ← pow_mul, show B.m + 1 + 8 ≤ 2 * (2 * B.m + 7) by omega]
  have width_mem : 100 * (B.r * B.e) + 8 ∈ Set.Ioc 2 B.size :=
    ⟨by omega, le_trans (by nlinarith only [B.mul_le_X, B.le_X]) (B.pow_mono (i := 2))⟩
  have pow_le {c} (hc : c ≤ 2 ^ 35) :
      (B.size : ℝ) ^ (c * ((2 + 3) ^ 2 * (100 * (B.r * B.e) + 8) * (B.m + 1))) ≤ B.X ^ E := by
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (mod_cast by omega) (by grw [hc]; lia)
  refine WittVanishing.inVanishingRange B.m.succ_pos two_pow_le width_mem le_rfl
    (supplied := supplied)
    (hμ := le_rfl) (defect_le := defect_le) (large := ?large) (small := ?small)
  case large =>
    grw [pow_le le_rfl]
    exact large
  case small =>
    have le : (B.X : ℝ) ^ E ≤ H := by
      grw [← large, ← log_natCast_nonneg]
      simp
    grw [pow_le (by norm_num), zero_add, mul_one]
    exact le

section Disc

open Valuation

variable {B} {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  [CharP S p] {P : JetRing K fun _ : Unit ↦ B.m + 1}
  (hP : IsAuxiliary p B.M B.r (fun (c : Fin 2) j ↦ C (Nat.cast c) + MvPolynomial.X j)
    (fun _ ↦ poleOrder B.D B.D B.M) P)
include hP

theorem translate_mem_ball (c : Fin 2) {k : ℤ} (k_le : k.natAbs ≤ B.r)
    {v : Valuation S NNReal} [v.IsTrivialOn K] {U : (WittVector p S)ˣ} {w : WittVector p S}
    {s t L η : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (L_eq : log (v (U.val.coeff 0)) = L)
    (hU : v.SizeLEUpToDerivatives K (B.m + 1) s t U.val)
    (hw : v.SizeLEUpToDerivatives K (B.m + 1) s t w)
    (level : t = 0 ∨ P ∈ weightLE K (levelWeight p _) (B.D * p ^ B.m))
    (le_η : (2 * B.r + B.m) * (s + t) - (B.r + B.m) * L ≤ η) :
    WittJet.translate _ (fun _ ↦ Nat.cast c + (U ^ k).val * w) P ∈
      (v.polydiscNorm (coordWeight p _ fun _ ↦ η)).ball K
        ((B.X ^ 2 * s + B.D * t - poleOrder B.D B.D B.M (fun _ : Unit ↦ k) * L) * p ^ B.m) := by
  obtain ⟨n, level_le, mul_eq⟩ :
      ∃ n : ℕ, P ∈ weightLE K (levelWeight p _) (n * p ^ B.m) ∧ n * t = B.D * t := by
    obtain ⟨n, mem⟩ := exists_mem_weightLE (levelWeight p _) P
    obtain rfl | le := level
    · exact ⟨n, weightLE_mono (Nat.le_mul_of_pos_right _ (NeZero.pos _)) mem, by simp⟩
    · exact ⟨B.D, le, rfl⟩
  set V := v.polydiscNorm (coordWeight p (fun _ : Unit ↦ B.m + 1) fun _ ↦ η)
  let φ := WittVector.map (p := p) (C : S →+* JetRing S fun _ : Unit ↦ B.m + 1)
  let u := U.map φ.toMonoidHom
  let ζ := (u ^ (-k)).val * genericWittPoint p S _ ()
  have log_eq : log (V (u.val.coeff 0)) = L := by simp [V, u, φ, L_eq]
  have value_eq : WittJet.translate _ (fun _ ↦ Nat.cast c + (U ^ k).val * w) P =
      WittJet.eval K _ (fun _ ↦ (u ^ k).val * (φ w + ζ))
        (WittJet.translate _ (fun _ ↦ (c : WittVector p K)) P) := by
    have power_eq : WittVector.map C (U ^ k).val = (u ^ k).val := by simp [u, φ, ← map_zpow]
    rw [eval_translate]
    simp [translate_eq_eval, ζ, φ, mul_add, add_assoc, power_eq]
  have hu : V.SizeLEUpToDerivatives K (B.m + 1) s t u.val := ⟨hU.first.map_C, hU.deriv.map_C⟩
  have inverse := hu.deriv.zpow_of_natAbs_le (add_nonneg hs ht) (k.natAbs_neg.trans_le k_le)
  have hζ : V.WittSizeLE K (B.m + 1) s ζ :=
    .mono (inverse.mul (wittSizeLE_genericWittPoint ())) (by rw [log_eq]; linarith)
  have size : ∀ o : Option Unit,
      V.SizeLEUpToDerivatives K (B.m + 1) s t (o.elim u.val fun _ ↦ φ w + ζ)
    | none => hu
    | some _ => .add ⟨hw.first.map_C, hw.deriv.map_C⟩ ht hζ
  have degree : P ∈ totalWeightLE p K _ (B.M * p ^ B.m) := by
    simpa using mem_totalWeightLE_of_multidegree_le hP.degree_le
  have order_le : poleOrder B.D B.D B.M (fun _ : Unit ↦ k) + (B.r + 1) * B.M ≤ (B.X ^ 2 : ℕ) := by
    have abs_le : (poleOrder B.D B.D B.M fun _ : Unit ↦ k).natAbs ≤ B.D + B.r * B.M := by
      simpa using natAbs_poleOrder_le B.D_le fun _ : Unit ↦ k_le
    lia [B.pole_le]
  have value_mem := (hP.pole c (fun _ ↦ k) fun _ ↦ k_le).eval_mem_ball (fun _ ↦ k_le)
    (translate_mem_weightLE bot_le _ degree) order_le
    (pullback_mem_weightLE_levelWeight _ level_le) hs ht size
  simpa [value_eq, log_eq, mul_eq] using! value_mem

theorem clearsPoles (depth : B.e = 1 ∨ B.m = 1 ∧ P ∈ weightLE K (levelWeight p _) (B.D * p ^ B.m))
    (hp : B.X < p) {σ : A →+* WittVector p K}
    {z : Fin 3 ⊕ Unit → WittVector p S} (isPoint : (B.atlas A).IsPoint (baseChange S σ) z)
    (g : BoundedValuation K (B.m + 1) z) {I} (low : WittJet.monomialWeight p I ≤ p ^ B.m) :
    ((B.atlas A).chartFamily ()).ClearsPoles (B.size ^ 2) σ g
      ((WittJet.translate _ (fun _ ↦ z (.inl 0)) (P ^ B.X ^ 2)).coeff I) := by
  obtain ⟨x, y, u, rfl⟩ : ∃ x y u, z = point x y u :=
    ⟨z (.inl 0), z (.inl 1), .mkOfMulEqOne (z (.inl 2)) (z (.inr ())) (by simpa using isPoint ()),
      by simp [funext_iff, Fin.forall_fin_succ, Units.mkOfMulEqOne]⟩
  intro f _ _ s hs le
  let U := f.scale u
  let i := f.i.val
  let a := f.shift y
  let b := f.coordinate x u - a
  have x_eq : Nat.cast f.c + (U ^ f.k.val).val * (b + a) = x := by
    simp [b, U, Chart.coordinate, mul_left_comm _ (_ - _)]
  have size (l : Fin 4) :
      g.v.WittSizeLE K (B.m + 1) s (![a, U.val ^ (i + 1), U.val ^ i * b, b ^ (i + 1)] l) := by
    have value_le := le l
    rw [eval₂_coord] at value_le
    simpa using! value_le
  set L := log (g.v (U.val.coeff 0))
  let t := i * (s - L)
  have i_lt : (2 * B.r + B.m) * (i + 1) ≤ B.X := B.mul_le.trans' (Nat.mul_le_mul_left _ f.i.2)
  have i_eq (eq : B.e = 1) : i = 0 := by grind
  have i_le : i + 1 ≤ B.X := i_lt.trans' (Nat.le_mul_of_pos_left _ (by linarith [B.le_r]))
  obtain ⟨hU, hb⟩ :
      g.v.SizeLEUpToDerivatives K (B.m + 1) s t U.val ∧
        g.v.SizeLEUpToDerivatives K (B.m + 1) s t b :=
    sizeLEUpToDerivatives_of_pow (depth.imp i_eq And.left) (i_le.trans_lt hp) hs
      (apply_coeff_zero_ne_zero_of_mul_eq_one U.mul_inv) (size 1) (size 2) (size 3)
  have nonneg : 0 ≤ s - L := sub_nonneg.2 (hU.first.log_le hs)
  have ht : 0 ≤ t := by positivity
  have hw : g.v.SizeLEUpToDerivatives K (B.m + 1) s t (b + a) := hb.add ht (size 0)
  let η := B.X * (s - L) + B.X * s
  let μ := (B.X ^ 2 * s + B.D * t - poleOrder B.D B.D B.M (fun _ : Unit ↦ f.k) * L) * p ^ B.m
  have le_η : (2 * B.r + B.m) * (s + t) - (B.r + B.m) * L ≤ η :=
    calc _ ≤ ((2 * B.r + B.m) * (i + 1) : ℕ) * (s - L) + B.r * s := by
          push_cast
          linarith [mul_nonneg B.r.cast_nonneg nonneg]
      _ ≤ η := by grw [i_lt, show B.r ≤ B.X by linarith [B.add_le_X]]
  have bounded : WittJet.translate _ (fun _ ↦ x) (P ^ B.X ^ 2) ∈
      (g.v.polydiscNorm (coordWeight p _ fun _ ↦ η)).ball K ((B.X ^ 2 : ℕ) * μ) := by
    have k_le : f.k.val.natAbs ≤ B.r := by grind
    have value_mem := translate_mem_ball hP f.c k_le hs ht rfl hU hw
      (depth.imp (fun eq ↦ by simp [t, i_eq eq]) And.right) le_η
    rw [map_pow]
    exact pow_mem_ball (by rwa [x_eq] at value_mem) _
  have degree_le : B.X ^ 2 * (B.X ^ 2 + B.D * i) + 2 * B.X ≤ B.size ^ 2 :=
    calc _ ≤ B.X ^ 2 * (B.X ^ 2 + B.X * B.X) + 2 * B.X := by
          grw [B.D_le, B.M_mem.2, le_of_add_le_left i_le]
      _ ≤ 4 * B.X ^ 4 := by linarith [B.pow_mono (i := 1) (j := 4)]
      _ ≤ B.X * B.X ^ 4 := Nat.mul_le_mul_right _ (by linarith [B.le_X])
      _ ≤ _ := by simpa only [← pow_succ', ← pow_mul] using B.pow_mono
  have cancel : (B.X ^ 2 * f.poleExponent B.D B.M + B.X) * L * p ^ B.m + B.X ^ 2 * μ + η * p ^ B.m =
      (B.X ^ 2 * (B.X ^ 2 + B.D * i) + 2 * B.X) * s * p ^ B.m := by
    push_cast [μ, η, t, Chart.poleExponent]
    ring
  rw [eval₂_point_unitVarPow]
  refine ball_mono ?_
    (mul_mem_ball (firstCoordPow_zpow_mem_ball U _) (mem_ball_polydiscNorm_const.1 bounded I))
  grw [low, ← degree_le]
  push_cast [atlas]
  linarith only [cancel]

end Disc

variable {B}

open Valuation in
theorem hasDecayingRelation (𝒯 : (B.atlas A).VanishingChain (B.m + 1) 2 (B.size ^ 2))
    (hp : B.size ^ 2 < 𝒯.p) : 𝒯.HasDecayingRelation (fun _ : Unit ↦ 0) (B.size ^ 2) := by
  let k := B.size ^ 2
  let x := 𝒯.x (.inl 0)
  let N := B.X ^ 2 * B.M
  let κ := eliminationDegree (Fintype.card Unit) B.m N
  have le_X : B.m + 64 ≤ B.X := by linarith [B.add_le_X, B.le_r]
  have N_le : (1 * B.m + 1) * N + 3 ≤ B.X ^ 4 :=
    calc _ ≤ (B.m + 1) * (B.X ^ 2 * B.X) + B.X ^ 3 := by
          gcongr
          exacts [by omega, Nat.mul_le_mul_left _ B.M_mem.2, le_trans (by omega) (Nat.le_self_pow three_ne_zero _)]
      _ ≤ B.X ^ 4 := by nlinarith [(B.X ^ 3).zero_le]
  have κ_lt : κ < k :=
    calc κ ≤ (B.X ^ 4) ^ (1 * B.m + 3) := eliminationDegree_le (r := 1) (by omega) (by omega)
      _ < k := by
          rw [← pow_mul, show k = _ from (pow_mul ..).symm]
          exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hX : B.X < 𝒯.p :=
    ((Nat.le_self_pow (by omega) _).trans (Nat.le_self_pow two_ne_zero _)).trans_lt hp
  obtain ⟨P, hP, depth⟩ := B.exists_isAuxiliary 𝒯.p 𝒯.K hX
  have P_degree := mem_totalWeightLE_of_multidegree_le hP.degree_le
  have degree_le : P ^ B.X ^ 2 ∈ totalWeightLE 𝒯.p 𝒯.K _ (N * 𝒯.p ^ B.m) :=
    weightLE_mono
      (by simp [N, mul_assoc]) (weightLE_pow_le _ _ _ (Submodule.pow_mem_pow _ P_degree _))
  have decay (I) (hI : WittJet.monomialWeight 𝒯.p I ≤ 1 * 𝒯.p ^ B.m) :
      ∀ g ∈ 𝒯.T 1, (WittJet.translate _ (fun _ ↦ x) (P ^ B.X ^ 2)).coeff I ∈ g.decayGE k := by
    refine (𝒯.cleared () 0 _ ?_ fun g _ ↦ clearsPoles hP depth hX 𝒯.isPoint g (by omega)).1
    rw [coeff_translate]
    exact valuesDegreeLE_comp_le (fun _ ↦ _) ((le_eliminationDegree ..).trans κ_lt.le)
      (Submodule.mem_map_of_mem (hasseDeriv_mem_totalWeightLE degree_le I))
  obtain ⟨G, G_ne, G_degree, eliminates⟩ :=
    jet_elimination (mul_pos (pow_pos (by omega) 2) B.M_mem.1) (NeZero.pos _)
      (pow_ne_zero _ hP.ne_zero) (κ_lt.trans hp) degree_le
  refine ⟨G, G_ne, G_degree.trans κ_lt.le, fun g hg ↦ ?_⟩
  let q : ℝ := 𝒯.p ^ B.m
  have nonneg := g.nonneg
  have value_mem :
      aeval (fun _ ↦ firstCoordPow (B.m + 1) x) G ∈ g.v.ball 𝒯.K ((κ * g.h - k * g.h) * q) :=
    eliminates 𝒯.S g.v nonneg (by positivity) (fun _ ↦ g.le _) fun I low ↦
      ball_mono (by simpa [mul_sub, mul_comm] using by positivity)
        (decay I (by simpa using mod_cast low.le) g hg)
  have loss_le : (κ + (1 : ℕ) : ℝ) ≤ k := mod_cast κ_lt
  have size_le : (κ * g.h - k * g.h) * q ≤ -((1 : ℕ) * g.h) * q := by
    linear_combination g.h * q * loss_le
  exact ball_mono size_le value_mem

omit [HasBasesInIntervals F] in
theorem hasLargeMultipliers {x y : F} {u : Fˣ} {f : Place F → Chart B.r B.e} {ε : ℝ} (hε : 0 ≤ ε)
    (valid : ∀ v, (f v).IsValidAt R x y u v)
    (height_le : ∀ l, absLogHeight₁ (![x, y, u] l) ≤ 14 * B.X * ε)
    (cost_le : placeAverage (fun v ↦ (f v).poleExponent B.D B.M * (f v).order u v) ≤ -(15 * ε)) :
    (B.atlas (𝓞 F)).HasLargeMultipliers R (B.size * (B.X ^ 2 * ε)) (B.X ^ 2 * ε) (point x y u) := by
  let o (v : Place F) := (f v).order u v
  let g (v : Place F) := (f v).poleExponent B.D B.M
  have o_le (v : Place F) : o v ≤ log⁺ (v.abs u⁻¹.val) := by
    cases eq : (f v).scaled <;> simp [o, Chart.order, Chart.scale, eq, posLog_def]
  have finite : o.HasFiniteSupport := Chart.hasFiniteSupport_order f u
  have mean_le : placeAverage o ≤ 14 * B.X * ε := by
    grw [placeAverage_mono o_le, ← absLogHeight₁_eq_placeAverage, ← height_le 2]
    simp
  let μ (v) := aeval (point x y u) (((B.atlas (𝓞 F)).chartFamily ()).multiplier (f v))
  have μ_eq (v) : μ v = ((f v).scale u ^ (B.X ^ 2 * g v + B.X : ℤ)).val := eval₂_point_unitVarPow ..
  have log_eq (v : Place F) : log (v.abs (μ v)) = -B.X * (B.X * (g v * o v) + o v) := by
    simp [μ_eq, o, Chart.order, log_zpow]
    ring
  have le_mean : 0 + B.X ^ 2 * ε ≤ placeAverage fun v ↦ log (v.abs (μ v)) := by
    rw [funext log_eq, placeAverage_const_mul, placeAverage_add, placeAverage_const_mul]
    linear_combination (B.X : ℝ) ^ 2 * cost_le + (B.X : ℝ) * mean_le
  have le_size : 14 * B.X * ε ≤ B.size * (B.X ^ 2 * ε) := by
    rw [← mul_assoc]
    gcongr ?_ * _
    exact_mod_cast Nat.mul_le_mul (le_trans (by linarith [B.le_X]) (B.pow_mono (i := 1)))
      (Nat.le_self_pow two_ne_zero _)
  exact
    { isPoint := by simp [IsPoint]
      height_le l := (height_le l).trans le_size
      chartFamily _ := ⟨f,
        { abs_τ_le _ := abs_zero.trans_le (by positivity)
          abs_γ_le := abs_zero.trans_le (by positivity)
          mult_ne_zero v := (μ_eq v).trans_ne (Units.ne_zero _)
          isNear v l := by
            rw [aeval_def, eval₂_coord]
            exact valid v l
          le_placeAverage := le_mean }⟩ }

include hE supplied in
theorem mul_sub_lt {x : F} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) {δ : Place F → ℝ}
    (finite : δ.HasFiniteSupport) (le_δ : ∀ v, (R.modulusSize v - v.valueGroupStep)⁺ ≤ δ v)
    (large : B.X ^ E * (1 + log (finrank ℚ F)) ^ logDegreeExponent (B.m + 1) ≤ absLogHeight₁ x) :
    (2 * B.D - B.M) * absLogHeight₁ x < B.D * (logRadical x + placeAverage δ) +
      15 * (B.M + 1) * (absLogHeight₁ x / B.r + R.minkowskiThreshold / B.e + 2) := by
  by_contra! excess
  set h := absLogHeight₁ x
  set φ := R.minkowskiThreshold
  set ε := h / B.r + φ / B.e + 2 with ε_eq
  have h_nonneg : 0 ≤ h := absLogHeight₁_nonneg x
  have φ_nonneg : 0 ≤ φ := zero_le_one.trans R.one_le_minkowskiThreshold
  have ε_nonneg : 0 ≤ ε := by positivity
  obtain ⟨y, u, f, height_le, valid, cost_le⟩ :=
    Chart.exists_isValidAt_placeAverage_le B.e_mem.1 B.e_mem.2 B.D_le hx₀ hx₁ finite le_δ ε_eq.ge
  have le_X : (2 * (B.r * B.e) : ℝ) ≤ B.X := mod_cast B.mul_le_X
  set g := B.X ^ 2 * ε
  have gains : (B.atlas (𝓞 F)).HasLargeMultipliers R (B.size * g) g (point x y u) :=
    hasLargeMultipliers ε_nonneg valid (fun l ↦ by linear_combination height_le l + 14 * ε * le_X)
      (by linarith only [cost_le, excess])
  have threshold_le : 2 * φ ≤ g := by
    have φ_le : φ / B.e ≤ ε := by linarith [show 0 ≤ h / B.r by positivity]
    have e_le : (2 * B.e : ℝ) ≤ B.X ^ 2 := mod_cast by nlinarith only [B.add_le_X, B.e_mem.2]
    grw [(div_le_iff₀' (mod_cast B.e_mem.1)).1 φ_le, ← mul_assoc, e_le]
  have le_mul : g ≤ B.size * g :=
    le_mul_of_one_le_left (by positivity) (mod_cast B.pow_mono (i := 0))
  have range : InVanishingRange R (100 * (B.r * B.e) + 8) 2 (B.m + 1) B.size 0 (B.size * g) :=
    B.inVanishingRange hE supplied (large.trans (gains.height_le 0)) (by linarith)
  have forced : HasForcedRelation R (B.size ^ 2) 8 B.size g fun _ : Unit ↦ x :=
    Atlas.hasForcedRelation hasDecayingRelation gains (B.sizeLE _) le_rfl threshold_le range
  have mul_lt : B.X ^ 2 * h < g := mod_cast forced.mul_absLogHeight₁_lt (B.pow_mono (i := 2))
  have lt : h < ε := lt_of_mul_lt_mul_left mul_lt (by positivity)
  have le_M : (B.D : ℝ) ≤ B.M := mod_cast B.D_le
  have nonneg : 0 ≤ B.D * (logRadical x + placeAverage δ) := by
    positivity [placeAverage_nonneg fun v ↦ (posPart_nonneg _).trans (le_δ v),
      show 0 ≤ logRadical x from truncatedCount_nonneg]
  nlinarith only [excess, lt, le_M, nonneg, h_nonneg, B.D.cast_nonneg (α := ℝ)]

end FormBounds

end Abc

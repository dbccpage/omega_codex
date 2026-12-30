import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.AbelProblem.Pole
import Gln.ForMathlib.Modular.Forms.Specialization
import Gln.ForMathlib.Modular.Hecke.Height
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Modular Finset LaurentSeries regularFunctions
open ZMod (stdAddChar)
open scoped MatrixGroups Manifold

namespace SerreUniformityTheory.HeckeRelation

variable {p n : ℕ} [Fact p.Prime] {ψ : MatMod p} (F : HeckeRelation n ψ) (g : SL(2, ZMod p))

def isogenyMultiplicity (X : MatInt) : ℕ := F.c X.det.toNat (g⁻¹.1 * reduce p X)

open Classical in
noncomputable def expectedOrder (X : MatInt) (M : ℕ) (P τ : ℍ) : ℕ :=
  if IsIsogeny X P τ then ∑ k ∈ Icc 1 M, F.isogenyMultiplicity g ((k : ℤ) • X) else 0

def normExponent (Z : MatInt) : ℕ := ∑ g, F.isogenyMultiplicity g Z

abbrev heckeMatrices : Finset (Σ _ : ℕ, MatInt) := (Icc 1 F.m₀).sigma heckeReps

def normDegree : ℕ := ∑ x ∈ F.heckeMatrices, F.normExponent x.2

noncomputable def expectedNorm (P : ℍ) : QSeriesFunction p :=
  ∏ x ∈ F.heckeMatrices, modularPolynomialFactor p x.2 P ^ F.normExponent x.2

variable {P τ : ℍ} {X : MatInt} {f : SL(2, ZMod p) → QSeriesFunction p}

theorem isogenyMultiplicity_triangular (a d : ℕ) (b : ℤ) :
    F.isogenyMultiplicity g !![a, b; 0, d] = F.graphMultiplicity g a d b := by
  rw [isogenyMultiplicity, eta_fin_two (reduce p _)]
  simp [graphMultiplicity, ← Int.natCast_mul, -Nat.cast_mul]

theorem isogenyMultiplicity_coe_mul (γ : SL(2, ℤ)) (X : MatInt) :
    F.isogenyMultiplicity (γ * g) (γ * X) = F.isogenyMultiplicity g X := by
  have cancel : (γ * g : SL(2, ZMod p))⁻¹.1 * reduce p γ = g⁻¹.1 :=
    congrArg Subtype.val (show (γ * g : SL(2, ZMod p))⁻¹ * γ = g⁻¹ by group)
  rw [isogenyMultiplicity, isogenyMultiplicity, reduce_mul, ← mul_assoc, cancel, det_mul, γ.det_coe,
    one_mul]

theorem normExponent_coe_mul (γ : SL(2, ℤ)) (X : MatInt) :
    F.normExponent (γ * X) = F.normExponent X :=
  (Fintype.sum_equiv (.mulLeft (γ : SL(2, ZMod p))) _ _ fun g =>
    (F.isogenyMultiplicity_coe_mul g γ X).symm).symm

theorem exists_expectedOrder_le_orderAt (P : ℍ) : ∃ f ∈ riemannRochSpace p (F.cuspOrder ·), f ≠ 0 ∧
    ∀ g X M τ, F.expectedOrder g X M P τ ≤ orderAt (f g) τ := by
  obtain ⟨S, S_ne, dvd, mem⟩ := F.exists_series_binomialProduct_dvd
  have := NeZero.mk F.m₀.factorial_ne_zero
  obtain ⟨f, hf, ne_zero, le_order⟩ :=
    exists_le_orderAt_of_formal_solution F.m₀.factorial P S_ne mem
  have triangular (g M) {m Z} (hZ : Z ∈ heckeReps m) :
      ∑ k ∈ Icc 1 M, F.isogenyMultiplicity g ((k : ℕ) • Z) ≤ orderAt (f g) (moebiusAct Z P) := by
    have hm := pos_of_mem_heckeReps hZ
    obtain ⟨a, b, d, rfl, -, rfl⟩ := (mem_heckeReps hm).1 hZ
    obtain ⟨ha, hd⟩ := CanonicallyOrderedAdd.mul_pos.1 hm
    let β : ZMod p := (b : ℤ)
    let e (k : ℕ) := F.graphMultiplicity g (a * k) (d * k) (k • β)
    have polar_eq (k : ℕ) : F.isogenyMultiplicity g (k • !![(a : ℤ), b; 0, d]) = e k := by
      simpa [e, β, mul_comm] using F.isogenyMultiplicity_triangular g (a * k) (d * k) (k * b)
    simp only [polar_eq]
    obtain small | large := le_or_gt d F.m₀
    · have divides : (.C .X ^ d - .C (.C (stdAddChar β)) * .X ^ a) ^ ∑ k ∈ Icc 1 M, e k ∣ S g :=
        (PowerSeries.pow_dvd_binomialProduct
          (F.graphMultiplicity_eq_zero g) stdAddChar ha hd _ _).trans (dvd g)
      exact le_order g a d _ b ha (Nat.dvd_factorial hd small) divides
    · have zero (k) (hk : k ∈ Icc 1 M) : e k = 0 :=
        F.eq_zero (by grw [← (mem_Icc.1 hk).1, ← Nat.succ_le_of_lt ha]; simpa) _
      simp [sum_eq_zero zero]
  refine ⟨f, hf, ne_zero, fun g X M τ => ?_⟩
  obtain none | ⟨det_pos, rfl⟩ := em' (IsIsogeny X P τ)
  · simp [expectedOrder, none]
  rw [expectedOrder, if_pos ⟨det_pos, rfl⟩]
  obtain ⟨Z, hZ, γ, rfl⟩ :=
    exists_eq_mul_heckeReps (X := X) (m := X.det.toNat) (by omega) (by omega)
  obtain ⟨g, rfl⟩ := mul_left_surjective (γ : SL(2, ZMod p)) g
  have same_polar (k : ℕ) : F.isogenyMultiplicity (γ * g) ((k : ℤ) • (γ * Z)) =
      F.isogenyMultiplicity g (k • Z) := by
    rw [natCast_zsmul, ← Matrix.mul_smul, isogenyMultiplicity_coe_mul]
  have same_order : orderAt (f (γ * g)) (moebiusAct (γ * Z) P) =
      orderAt (f g) (moebiusAct Z P) := by
    simp only [moebiusAct_coe_mul γ (det_pos_of_mem_heckeReps hZ), ← orderAt_comp_smul (f _),
      apply_smul hf.1]
  simpa only [same_polar, same_order] using triangular g M hZ

theorem sum_sum_mul_graphMultiplicity (ω : ℕ → ℕ) :
    ∑ g, ∑ x ∈ F.diagonals, ω (x.1 * x.2) * ∑ b, x.2 * F.graphMultiplicity g x.1 x.2 b =
      (∑ x ∈ F.heckeMatrices, ω x.1 * F.normExponent x.2) * p := by
  let μ (a d : ℕ) (b : ZMod p) := ∑ g, F.graphMultiplicity g a d b
  have μ_eq (a d b : ℕ) : μ a d b = F.normExponent !![a, b; 0, d] := by
    simp [μ, normExponent, isogenyMultiplicity_triangular]
  have periodic (a d : ℕ) : Function.Periodic (μ a d) d := by
    refine ZMod.natCast_zmod_surjective.forall.2 fun b => ?_
    calc μ a d (b + d) = F.normExponent !![a, (b + d : ℕ); 0, d] := by rw [← Nat.cast_add, μ_eq]
      _ = F.normExponent (ModularGroup.T * !![(a : ℤ), b; 0, d]) := by simp [ModularGroup.coe_T]
      _ = μ a d b := by rw [normExponent_coe_mul, μ_eq]
  calc _ = ∑ x ∈ F.diagonals, ω (x.1 * x.2) * x.2 • ∑ b, μ x.1 x.2 b := by
        simp only [μ, smul_eq_mul, mul_sum, sum_comm (γ := SL(2, ZMod p))]
    _ = ∑ x ∈ F.diagonals, ω (x.1 * x.2) * p • ∑ b ∈ range x.2, μ x.1 x.2 b := by
        simp only [(periodic _ _).nsmul_sum_range_zmod]
    _ = p * ∑ m ∈ Icc 1 F.m₀, ∑ x ∈ m.divisorsAntidiagonal, ∑ b ∈ range x.2,
          ω (x.1 * x.2) * F.normExponent !![x.1, b; 0, x.2] := by
        simp only [μ_eq, smul_eq_mul, mul_left_comm _ p, ← mul_sum, sum_diagonals]
    _ = p * ∑ m ∈ Icc 1 F.m₀, ∑ Z ∈ heckeReps m, ω m * F.normExponent Z := by
        simp only [sum_heckeReps]
        congr! 5 with m _ x hx
        rw [(Nat.mem_divisorsAntidiagonal.1 hx).1]
    _ = _ := by rw [sum_sigma, mul_comm]

theorem deltaQuotient_ne_zero_of_mem {x} (hx : x ∈ F.heckeMatrices) : deltaQuotient x.2 P ≠ 0 :=
  deltaQuotient_ne_zero (det_pos_of_mem_heckeReps (mem_sigma.1 hx).2) P

theorem exists_startsWith_expectedNorm (P : ℍ) :
    ∃ c ≠ 0, StartsWith (F.expectedNorm P).series (-(F.normDegree * p)) c := by
  refine ⟨∏ x ∈ F.heckeMatrices, (deltaQuotient x.2 P * 1) ^ F.normExponent x.2,
    prod_ne_zero_iff.2 fun x hx => by simp [F.deltaQuotient_ne_zero_of_mem hx], ?_⟩
  simpa [expectedNorm, modularPolynomialFactor, normDegree, sum_mul, -map_sub, -mul_one] using
    StartsWith.prod fun x _ => ((startsWith_jFunction_sub p _).smul _).pow _

open Classical in
theorem orderAt_expectedNorm_le (hP : HasNoComplexMultiplication P) (generator : GeneratesIsogenies X P τ) :
    orderAt (F.expectedNorm P) τ ≤ ∑ g, (F.expectedOrder g X F.m₀ P τ : ℕ∞) := by
  have holo := mdifferentiable_jInvariant_sub
  have factor (x) (hx : x ∈ F.heckeMatrices) : orderAt (modularPolynomialFactor p x.2 P) τ =
      if IsIsogeny X P τ ∧ jInvariant (moebiusAct x.2 P) = jInvariant τ then 1 else 0 := by
    have split : ⇑(modularPolynomialFactor p x.2 P) =
        (fun _ => deltaQuotient x.2 P) * fun τ => jInvariant τ - jInvariant (moebiusAct x.2 P) := by
      simp [funext_iff, modularPolynomialFactor]
    rw [split, orderAt_mul_of_ne_zero mdifferentiable_const (holo _) fun _ =>
      F.deltaQuotient_ne_zero_of_mem hx]
    by_cases eq : jInvariant (moebiusAct x.2 P) = jInvariant τ
    · obtain ⟨γ, hγ⟩ := jInvariant_eq_iff.1 eq
      have hX := generator.isIsogeny
          (hγ ▸ (isIsogeny_coe γ _).mul (isIsogeny_moebiusAct (mem_sigma.1 hx).2 P))
      simp [eq, hX, orderAt_jInvariant_sub_eq_one (hP.of_isIsogeny hX).E₄_mul_E₆_ne_zero]
    · simp [eq, orderAt_eq_zero_iff (holo _), sub_eq_zero, Ne.symm eq]
  have count : ∑ x ∈ F.heckeMatrices
      with jInvariant (moebiusAct x.2 P) = jInvariant τ, F.normExponent x.2 ≤
      ∑ g, ∑ k ∈ Icc 1 F.m₀, F.isogenyMultiplicity g ((k : ℤ) • X) :=
    (generator.sum_heckeReps_le_sum_multiples _ F.normExponent_coe_mul).trans sum_comm.le
  rw [expectedNorm, map_prod, orderAt_prod fun x _ => QSeriesFunction.mdifferentiable _]
  simp +contextual only [map_pow, orderAt_pow (QSeriesFunction.mdifferentiable _), factor]
  by_cases hX : IsIsogeny X P τ
  · simpa [hX, expectedOrder, sum_filter] using ENat.natCast_le_natCast.2 count
  · simp [hX]

theorem prod_eq_smul_expectedNorm_and_orderAt_eq (hP : HasNoComplexMultiplication P)
    (hf : f ∈ riemannRochSpace p (F.cuspOrder ·)) (ne : f ≠ 0)
    (le_order : ∀ g X M τ, F.expectedOrder g X M P τ ≤ orderAt (f g) τ) :
    (∃ c : ℂ, c ≠ 0 ∧ ∏ g, f g = c • F.expectedNorm P) ∧
      ∀ X τ, GeneratesIsogenies X P τ → orderAt (f 1) τ = F.expectedOrder 1 X F.m₀ P τ := by
  obtain ⟨r, r_ne, start⟩ := F.exists_startsWith_expectedNorm P
  set R := F.expectedNorm P
  have order_eq (τ) : orderAt (∏ g, f g :) τ = ∑ g, orderAt (f g) τ := by
    rw [map_prod, orderAt_prod fun g _ => (f g).mdifferentiable]
  have order_le (τ) : orderAt R τ ≤ orderAt (∏ g, f g :) τ := by
    obtain ⟨X, generator⟩ := hP.exists_generatesIsogenies τ
    grw [F.orderAt_expectedNorm_le hP generator, order_eq, le_order]
  have pole_le : PoleOrderLE (F.normDegree * p) (∏ g, f g).series := by
    have total : ∑ g, F.cuspOrder g = F.normDegree * p := by
      simpa using! F.sum_sum_mul_graphMultiplicity 1
    simpa [← Nat.cast_sum, total] using PoleOrderLE.prod (s := univ) fun g _ => hf.2 g
  have R_smul (γ : SL(2, ℤ)) (τ) : R (γ • τ) = R τ := by
    simp [R, expectedNorm, modularPolynomialFactor, jInvariant_smul, -ModularGroup.sl_moeb]
  obtain ⟨c, norm_eq⟩ : ∃ c : ℂ, ∏ g, f g = c • R :=
    exists_eq_smul_of_orderAt_le (prod_apply_smul (regularFunctions_le_weightZeroForms hf.1)) R_smul
      start r_ne pole_le order_le
  have c_ne : c ≠ 0 :=
    fun zero => by simp [zero, Finset.prod_eq_zero_iff, apply_ne_zero hf.1 ne] at norm_eq
  refine ⟨⟨c, c_ne, norm_eq⟩, fun X τ generator => le_antisymm ?_ (le_order ..)⟩
  rw [← ENat.add_le_add_iff_right (k := ∑ g ∈ univ.erase 1, F.expectedOrder g X F.m₀ P τ) (by simp)]
  calc _ ≤ orderAt (∏ g, f g :) τ := by grw [order_eq, ← add_sum_erase _ _ (mem_univ 1), le_order]
    _ = orderAt R τ :=
      norm_eq ▸ orderAt_mul_of_ne_zero (u := fun _ => c) mdifferentiable_const R.mdifferentiable
        (fun _ => c_ne) τ
    _ ≤ _ := (F.orderAt_expectedNorm_le hP generator).trans_eq (add_sum_erase _ _ (mem_univ 1)).symm

variable (P f) in
structure HasHeckeDivisor : Prop where
  mem : f ∈ regularFunctions p
  poleOrderLE (g : SL(2, ZMod p)) : PoleOrderLE (F.N * p) (f g).series
  le_orderAt (X : MatInt) (M : ℕ) (τ : ℍ) : F.expectedOrder 1 X M P τ ≤ orderAt (f 1) τ
  orderAt_eq {X : MatInt} {τ : ℍ} : GeneratesIsogenies X P τ →
    orderAt (f 1) τ = F.expectedOrder 1 X F.m₀ P τ
  prod_eq : ∏ g, f g = F.expectedNorm P

theorem _root_.SerreUniformityTheory.exists_prod_eq_algebraMap_and_poleLE (hψ : ψ ≠ 0) (e : ℕ) (c : ℂ) :
    ∃ w ∈ regularFunctions p, ∏ g, w g = algebraMap ℂ _ c ∧
      ∀ g, PoleOrderLE (e * (2 * p - p * triangularExcess (g.1 * ψ))) (w g).series := by
  obtain ⟨v, hv, order_le⟩ := exists_mul_triangularExcess_le_lineUnitOrder hψ
  obtain ⟨u, hu, u_eq⟩ := exists_coe_eq_lineUnit v
  have u_mem := hu.mem_regularFunctions
  have u_ne (τ) : (∏ g : SL(2, ZMod p), u g) τ ≠ 0 := by
    simpa [u_eq, Finset.prod_eq_zero_iff] using
      fun g : SL(2, ZMod p) => lineUnit_ne_zero hv (by simp) τ
  obtain ⟨c', norm_u⟩ : ∃ c', ∀ τ, (∏ g : SL(2, ZMod p), u g) τ = c' :=
    exists_eq_const_of_ne_zero (prod_apply_smul (regularFunctions_le_weightZeroForms u_mem)) u_ne
  obtain ⟨κ, hκ⟩ : ∃ κ, κ ^ Fintype.card SL(2, ZMod p) = c / c' ^ e :=
    IsAlgClosed.exists_pow_nat_eq _ Fintype.card_pos
  refine ⟨fun g => κ • u g ^ e, Subalgebra.smul_mem _ (pow_mem u_mem e) κ, ?norm, fun g => ?pole⟩
  case norm =>
    ext τ
    simp [prod_smul, prod_pow, hκ, ← norm_u τ, u_ne, -map_prod]
  case pole =>
    obtain ⟨b, start⟩ := startsWith_lineUnit hv (by simp) (u_eq g)
    simpa using ((start.pow e).smul κ).poleOrderLE (by nlinarith [order_le g.1])

theorem sum_mul_normExponent_le : ∑ x ∈ F.heckeMatrices, (p ^ 2 + x.1) * F.normExponent x.2 ≤
    p ^ 2 * (Fintype.card SL(2, ZMod p) * F.N) := by
  have mean : ∑ g : SL(2, ZMod p), p * triangularExcess (g.1 * ψ) ≤
      Fintype.card SL(2, ZMod p) * (2 * p) := by
    obtain ⟨w, -, norm_w, w_le⟩ := exists_prod_eq_algebraMap_and_poleLE F.ne_zero 1 1
    have pole : PoleOrderLE (∑ g : SL(2, ZMod p), (2 * p - p * triangularExcess (g.1 * ψ) : ℤ))
        (1 : ℂ⸨X⸩) := by
      simpa only [← map_prod, norm_w, map_one, Nat.cast_one, one_mul] using
        PoleOrderLE.prod (s := univ) fun g _ => w_le g
    zify
    simpa using pole.neg_le_of_coeff_ne_zero (m := 0) (by simp)
  refine Nat.le_of_mul_le_mul_right ?_ (mul_pos two_pos (NeZero.pos p))
  calc _ = ∑ g, 2 * ∑ x ∈ F.diagonals,
          (p ^ 2 + x.1 * x.2) * ∑ b, x.2 * F.graphMultiplicity g x.1 x.2 b := by
        rw [← mul_sum, F.sum_sum_mul_graphMultiplicity (p ^ 2 + ·), mul_left_comm]
    _ ≤ p ^ 2 * (F.N * ∑ g : SL(2, ZMod p), p * triangularExcess (g.1 * ψ)) := by
        simp only [mul_sum (a := p ^ 2), mul_sum (a := F.N)]
        exact sum_le_sum fun g _ => F.sum_mul_graphMultiplicity_le g
    _ ≤ _ := by
        grw [mean]
        exact le_of_eq (by ring)

theorem normDegree_le : F.normDegree ≤ Fintype.card SL(2, ZMod p) * F.N := by
  refine Nat.le_of_mul_le_mul_left (le_trans ?_ F.sum_mul_normExponent_le)
    (pow_pos (NeZero.pos p) 2)
  grw [← Nat.le_add_right (p ^ 2), ← mul_sum, normDegree]

theorem exists_hasHeckeDivisor (hP : HasNoComplexMultiplication P) : ∃ f, F.HasHeckeDivisor P f := by
  obtain ⟨f, hf, ne, le_order⟩ := F.exists_expectedOrder_le_orderAt P
  obtain ⟨model, order_eq⟩ := F.prod_eq_smul_expectedNorm_and_orderAt_eq hP hf ne le_order
  obtain ⟨c, hc, norm_f⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∏ g, f g = c • F.expectedNorm P := model
  obtain ⟨w, w_mem, norm_w, w_le⟩ :=
    exists_prod_eq_algebraMap_and_poleLE F.ne_zero (5 * 10 ^ 5 * F.L) c⁻¹
  have w_ne (τ) : ∀ g, w g τ ≠ 0 := by
    simpa [Finset.prod_eq_zero_iff] using congr($norm_w τ).trans_ne (inv_ne_zero hc)
  have same_order (τ) : orderAt ((w * f) 1) τ = orderAt (f 1) τ :=
    orderAt_mul_of_ne_zero (w 1).mdifferentiable (f 1).mdifferentiable (w_ne · 1) τ
  have poleLE (g) : PoleOrderLE (F.N * p) ((w * f) g).series := by
    refine ((w_le g).mul (hf.2 g)).mono ?_
    have le := F.cuspOrder_le g
    rw [F.N_eq] at le ⊢
    push_cast
    linarith
  have norm_eq : ∏ g, (w * f) g = F.expectedNorm P := by
    simp only [Pi.mul_apply, prod_mul_distrib, norm_w, norm_f, ← Algebra.smul_def,
      inv_smul_smul₀ hc]
  exact ⟨w * f, {
    mem := mul_mem w_mem hf.1
    poleOrderLE := poleLE
    le_orderAt X M τ := (le_order ..).trans_eq (same_order τ).symm
    orderAt_eq generator := (same_order _).trans (order_eq _ _ generator)
    prod_eq := norm_eq }⟩

namespace HasHeckeDivisor

variable {F} (hf : F.HasHeckeDivisor P f)
include hf

theorem mul_le_orderAt (hX : IsIsogeny X P τ) (orthogonal : detPairing (reduce p X) ψ = 0) {k : ℕ}
    (det_le : k ^ 2 * X.det ≤ n ^ 2) : (F.L * k : ℕ) ≤ orderAt (f 1) τ := by
  have det_pos := hX.1
  have le_polar (i) (hi : i ∈ Icc 1 k) : F.L ≤ F.isogenyMultiplicity 1 ((i : ℤ) • X) := by
    refine F.le_c ?_
      (by simp [reduce_smul, detPairing_smul_left, orthogonal, -zsmul_eq_mul, -natCast_zsmul])
    grw [Int.toNat_le, det_smul, Fintype.card_fin, (mem_Icc.1 hi).2, det_le, Nat.cast_pow]
  grw [← hf.le_orderAt X k, expectedOrder, if_pos hX, ← sum_le_sum le_polar]
  simp [mul_comm]

theorem exists_orderAt_le_of_sum_isogenyWeight_le {W : ℝ} (hW : 0 ≤ W)
    (generator : GeneratesIsogenies X P τ) (weight_le : IsIsogeny X P τ →
      ∑ k ∈ Icc 1 F.m₀, isogenyWeight ψ n (reduce p ((k : ℤ) • X)) ((k : ℤ) • X).det ≤ W) :
    ∃ μ : ℕ, orderAt (f 1) τ = μ ∧ μ ≤ F.N / 50 * W := by
  refine ⟨_, hf.orderAt_eq generator, ?_⟩
  unfold expectedOrder
  split_ifs with hX
  · grw [← weight_le hX, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ((isIsogeny_smul_iff (k := i) (by grind)).2 hX).1.le
    simpa only [isogenyMultiplicity, hm, inv_one, Matrix.SpecialLinearGroup.coe_one, one_mul] using!
      F.c_le m _
  · rw [Nat.cast_zero]; positivity

end HasHeckeDivisor

end SerreUniformityTheory.HeckeRelation

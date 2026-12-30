import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (SetSubgroupPairCondition RotatesByRootOfOrder)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} {γ γ' : ℝ} {a b c d : F} {σ : RingAut F}
def nhC (v : AbsoluteValue F ℝ) (γ : ℝ) (a b : F) : Prop := v (a - b) < γ * v b
theorem ne_zero_of_valuationClose (h : nhC v γ a b) : b ≠ 0 := fun e => by
  rw [nhC, e, map_zero, mul_zero] at h
  exact h.not_ge (v.nonneg _)
theorem isNearWithin_mono (h : nhC v γ a b) (l : γ ≤ γ') : nhC v γ' a b := h.trans_le (mul_le_mul_of_nonneg_right l (v.nonneg _))
theorem valuationClose_map_of_isometry (k : ∀ a, v (σ a) = v a) (h : nhC v γ a b) : nhC v γ (σ a) (σ b) := by rwa [nhC, ← map_sub, k, k]
theorem isNearWithin_mul_right (h : nhC v γ a b) (c0 : c ≠ 0) : nhC v γ (a * c) (b * c) := by
  rw [nhC, ← sub_mul, map_mul, map_mul, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h (v.pos c0)
theorem valuationClose_map_self_of_inertial (k : ∀ a, v a ≤ 1 → v (σ a - a) < 1) (e : v a = 1) : nhC v 1 (σ a) a := by
  rw [nhC, e, one_mul]
  exact k a e.le
theorem isNearWithin_one_map_of_fixed_value_eq (k : ∀ a, v a ≤ 1 → v (σ a - a) < 1) (a0 : a ≠ 0) (e : v a = v c) (f : σ c = c) : nhC v 1 (σ a) a := by
  have c0 : c ≠ 0 := v.pos_iff.1 (e ▸ v.pos a0)
  have := isNearWithin_mul_right (valuationClose_map_self_of_inertial k (a := a / c) (by rw [map_div₀, e, div_self (v.ne_zero c0)])) c0
  rwa [map_div₀, f, div_mul_cancel₀ _ c0, div_mul_cancel₀ _ c0] at this
variable (n : IsNonarchimedean v)
include n
theorem valuation_finset_sum_lt {I : Type} (s : Finset I) {f : I → F} {r : ℝ} (r0 : 0 < r) (h : ∀ i ∈ s, v (f i) < r) : v (∑ i ∈ s, f i) < r :=
  Finset.sum_induction f (v · < r) (fun _ _ a b => (n _ _).trans_lt (max_lt a b)) (by simpa) h
variable (g : γ ≤ 1)
include g
theorem valuation_eq_of_valuationClose (h : nhC v γ a b) : v a = v b := by
  have := (CompatibilityTheory.IsNonarchimedean.add_eq_right_of_lt n) (h.trans_le (mul_le_of_le_one_left (v.nonneg _) g))
  rwa [sub_add_cancel] at this
theorem isNearWithin_symm (h : nhC v γ a b) : nhC v γ b a := by rwa [nhC, v.map_sub, valuation_eq_of_valuationClose n g h]
theorem valuationClose_trans (h : nhC v γ a b) (k : nhC v γ b c) : nhC v γ a c := by
  rw [nhC, ← sub_add_sub_cancel _ b]
  exact (n _ _).trans_lt (max_lt (valuation_eq_of_valuationClose n g k ▸ h) k)
theorem valuationClose_mul (h : nhC v γ a b) (k : nhC v γ c d) : nhC v γ (a * c) (b * d) :=
  valuationClose_trans n g (isNearWithin_mul_right h (ne_zero_of_valuationClose (isNearWithin_symm n g k))) (mul_comm c b ▸ mul_comm d b ▸ isNearWithin_mul_right k (ne_zero_of_valuationClose h))
theorem isNearWithin_prod (g0 : 0 < γ) {I : Type} (s : Finset I) {f f' : I → F} (h : ∀ i ∈ s, nhC v γ (f i) (f' i)) : nhC v γ (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [nhC]
  | insert i s o ih =>
    rw [Finset.prod_insert o, Finset.prod_insert o]
    exact valuationClose_mul n g (h i (by simp)) (ih fun j m => h j (by simp [m]))
theorem isNearWithin_pow (g0 : 0 < γ) (h : nhC v γ a b) (k : ℕ) : nhC v γ (a ^ k) (b ^ k) := by
  simpa using isNearWithin_prod n g g0 (Finset.range k) (f := fun _ => a) (f' := fun _ => b) fun _ _ => h
end
theorem logDeriv_prod_zpow_eq_sum {K F I : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (s : Finset I) (y : I → F) (x : I → ℤ) (y0 : ∀ i, y i ≠ 0) :
    D (∏ i ∈ s, y i ^ x i) / ∏ i ∈ s, y i ^ x i = ∑ i ∈ s, x i * (D (y i) / y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s o ih =>
    have : ∏ i ∈ s, y i ^ x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (y0 i)
    have := zpow_ne_zero (x i) (y0 i)
    have := y0 i
    rw [Finset.prod_insert o, Finset.sum_insert o, ← ih, D.leibniz, D.leibniz_zpow, zpow_sub_one₀ this]
    simp only [smul_eq_mul, zsmul_eq_mul]
    field_simp
    ring
open Polynomial in
theorem formNorm_key {K k F : Type} [Field K] [Field k] [Field F] [Algebra K F] [Algebra k F] {D : Derivation k F F} {θ : RingAut F} (h : ∀ m, D (θ (algebraMap K F m)) = θ (D (algebraMap K F m))) (a : F) (P : K[X]) :
    D (θ (aeval a P)) - θ (D (aeval a P)) = θ (aeval a (derivative P)) * (D (θ a) - θ (D a)) := by
  induction P using Polynomial.induction_on with
  | C m => simp [h]
  | add P R h1 h2 => simp only [map_add]; linear_combination h1 + h2
  | monomial n m ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C m * X ^ n = P at ih
    simp only [derivative_mul, derivative_X, map_mul, map_add, aeval_X, mul_one, Derivation.leibniz, smul_eq_mul]
    linear_combination (θ a) * ih
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p} {θ : RingAut X.T.KK}
theorem valuation_map_eq_of_sub_lt_one (h : ∀ a, X.v a ≤ 1 → X.v (θ a - a) < 1) : ∀ a, X.v (θ a) = X.v a := by
  have k : ∀ a, X.v a ≤ 1 → X.v (θ a) ≤ 1 ∧ (X.v a < 1 → X.v (θ a) < 1) := fun a o => by
    have := X.gd.1 (θ a - a) a
    rw [sub_add_cancel] at this
    exact ⟨this.trans (max_le (h a o).le o), fun q => this.trans_lt (max_lt (h a o) q)⟩
  refine a5_iso (θ : X.T.KK →+* X.T.KK) (X.v.pos_iff.1 (val_prime_pos_and_lt_one tower_value_normalized).1) (val_prime_pos_and_lt_one tower_value_normalized).2 (map_natCast _ p) fun a => ⟨fun o => not_le.1 fun l => ?_, fun o => (k a o.le).2 o⟩
  have a0 : a ≠ 0 := fun q => by norm_num [q] at l
  have := (k a⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ l)).1
  rw [map_inv₀, map_inv₀, inv_le_one₀ (X.v.pos (by simpa using a0))] at this
  exact o.not_ge this
theorem derivation_comm_ringAut_of_fix_coordinate (h : ∀ c, ∃ c', θ (algebraMap (Qb p) _ c) = algebraMap (Qb p) _ c') (x : θ X.x = X.x) (a) : X.D (θ a) = θ (X.D a) := by
  have : CharZero X.T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have := T.B.isAlgebraic_adjoin_branchedGaloisCover X.T (transcendental_coordinate X)
  have k (P : Polynomial (Qb p)) : X.D (θ (P.aeval X.x)) = θ (X.D (P.aeval X.x)) := by
    have := formNorm_key (D := X.D) (fun c => let ⟨c', e⟩ := h c; by rw [e, X.D.map_algebraMap, X.D.map_algebraMap, map_zero]) X.x P
    rwa [x, X.gd.2.2.1, map_one, sub_self, mul_zero, sub_eq_zero] at this
  have := formNorm_key (K := (Qb p)⟮X.x⟯) (D := X.D) (θ := θ) (fun ⟨m, o⟩ => by
    obtain ⟨f, g, rfl⟩ := (mem_adjoin_simple_iff _ m).1 o
    simp [Derivation.leibniz_div, k]) a (minpoly _ a)
  rw [minpoly.aeval] at this
  simp only [map_zero, sub_self] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left ((_root_.map_ne_zero _).2 ((Algebra.IsSeparable.isSeparable _ a).aeval_derivative_ne_zero (minpoly.aeval _ a))))
theorem fix_rootsOfUnity_of_prime_to_p_order (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (h : θ (algebraMap _ _ (ζ 1)) = algebraMap _ _ (ζ 1)) (o : ∀ a, ∃ m, ¬ p ∣ m ∧ (θ ^ m) a = a) (k) :
    θ (algebraMap _ _ (ζ k)) = algebraMap _ _ (ζ k) := by
  induction k with
  | zero => simp [IsPrimitiveRoot.one_right_iff.1 (z 0).1]
  | succ k ih =>
    have := NeZero.mk hp.out.ne_zero
    have z1 := (pow_one p ▸ (z 1).1).map_of_injective (algebraMap (Qb p) X.T.KK).injective
    rw [← (z k).2, map_pow, map_pow] at ih
    have y0 : algebraMap _ X.T.KK (ζ (k + 1)) ≠ 0 := (map_ne_zero _).2 ((z _).1.ne_zero (pow_ne_zero _ this.1))
    generalize algebraMap _ X.T.KK (ζ (k + 1)) = y at *
    obtain ⟨i, -, e⟩ := z1.eq_pow_of_pow_eq_one (ξ := θ y / y) (by rw [div_pow, ih, div_self (pow_ne_zero _ y0)])
    rw [eq_div_iff y0] at e
    obtain ⟨m, m1, m2⟩ := o y
    have q (m : ℕ) : (θ ^ m) y = algebraMap _ _ (ζ 1) ^ (i * m) * y := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', RingAut.mul_apply, ih, map_mul, map_pow, h, ← e]; ring
    rw [q, mul_eq_right₀ y0, z1.pow_eq_one_iff_dvd, hp.out.dvd_mul, or_iff_left m1, ← z1.pow_eq_one_iff_dvd] at m2
    rw [← e, m2, one_mul]
theorem exists_primitiveRoot_isNearWithin_mul (h : ∀ a, X.v a ≤ 1 → X.v (θ a - a) < 1) {n : ℕ} (n0 : n ≠ 0) {η} (k : X.v ((Polynomial.cyclotomic n ℤ).sum fun i x => x * (θ ^ i) η) < X.v η) :
    ∃ ω : Qb p, IsPrimitiveRoot ω n ∧ nhC X.v 1 (θ η) (algebraMap _ _ ω * η) := by
  have na := X.gd.1
  have η0 : η ≠ 0 := X.v.pos_iff.1 ((X.v.nonneg _).trans_lt k)
  obtain ⟨ρ, e⟩ : ∃ ρ, θ η = ρ * η := ⟨_, (div_mul_cancel₀ _ η0).symm⟩
  have ρ1 : X.v ρ = 1 := by simpa [e, η0] using valuation_map_eq_of_sub_lt_one h η
  have q (i : ℕ) : nhC X.v 1 ((θ ^ i) η) (ρ ^ i * η) := by
    induction i with
    | zero => simpa [nhC] using η0
    | succ i ih =>
      rw [pow_succ', RingAut.mul_apply, pow_succ, mul_assoc, ← e]
      exact valuationClose_trans na le_rfl (map_mul θ _ _ ▸ valuationClose_map_of_isometry (valuation_map_eq_of_sub_lt_one h) ih) (isNearWithin_mul_right (valuationClose_map_self_of_inertial h (by simp [ρ1])) ((map_ne_zero _).2 η0))
  have := NeZero.mk n0
  obtain ⟨ω, w⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n
  have s : (Polynomial.cyclotomic n ℤ).aeval ρ * η = (Polynomial.cyclotomic n ℤ).sum (fun i x => x * (θ ^ i) η) + (Polynomial.cyclotomic n ℤ).sum (fun i x => x * (ρ ^ i * η - (θ ^ i) η)) := by
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.sum_mul, ← Finset.sum_add_distrib, eq_intCast]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have t : X.v ((Polynomial.cyclotomic n ℤ).aeval ρ * η) < X.v η := by
    rw [s]
    refine (na _ _).trans_lt (max_lt k (valuation_finset_sum_lt na _ (X.v.pos η0) fun i _ => ?_))
    rw [map_mul, X.v.map_sub]
    exact (mul_le_of_le_one_left (X.v.nonneg _) (CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one na)).trans_lt (by simpa [nhC, ρ1] using q i)
  rw [map_mul, mul_lt_iff_lt_one_left (X.v.pos η0), ← Polynomial.aeval_map_algebraMap (Qb p), Polynomial.map_cyclotomic, Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots w, map_prod] at t
  obtain ⟨μ, m, l⟩ := Z.exists_abv_lt_one_of_prod_lt_one _ _ _ t
  refine ⟨μ, isPrimitiveRoot_of_mem_primitiveRoots m, e ▸ isNearWithin_mul_right (isNearWithin_symm na le_rfl ?_) η0⟩
  rw [nhC, ρ1, one_mul, X.v.map_sub]
  simpa using l
end ProPGrothendieck.MotivicMarkedExtensions.T1.M

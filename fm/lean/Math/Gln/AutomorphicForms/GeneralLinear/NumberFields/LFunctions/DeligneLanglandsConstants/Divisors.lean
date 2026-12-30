import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.UnramifiedTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.InverseRoots

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalBijection (Irr)

namespace DivisorShapes
open EpsilonFactors₂.Loc LocalBijection.BoundedParameterInverseRoots Polynomial
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {F G : ℂ → ℂ} {c c' : ℂ} {A A' : Multiset ℂ}

variable (v) in
def Shape (F : ℂ → ℂ) (c : ℂ) (A : Multiset ℂ) : Prop := ‖c‖ = 1 ∧ 0 ∉ A ∧ ∃ r > (0 : ℝ), ∃ j : ℤ, ∀ s, F s = r * c * (qs v s)⁻¹ ^ j * (A.map ((qs v s)⁻¹ - ·)).prod

theorem Shape.mul : Shape v F c A → Shape v G c' A' → Shape v (F * G) (c * c') (A + A') := fun ⟨a, b, r, r0, j, h⟩ ⟨a', b', r', r0', j', h'⟩ =>
  ⟨by simp [a, a'], by simp [b, b'], r * r', mul_pos r0 r0', j + j', fun s => by simp [h, h', zpow_add₀ (residueCpow_ne_zero s)]; ring⟩
theorem Shape.prod {ι : Type} {S : Multiset ι} {F : ι → ℂ → ℂ} {c A} (h : ∀ y ∈ S, Shape v (F y) (c y) (A y)) : Shape v (S.map F).prod (S.map c).prod (S.bind A) := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨by simp, by simp, 1, one_pos, 0, by simp⟩
  | cons a S ih => simpa using (h a (by simp)).mul (ih fun y m => h y (by simp [m]))
theorem Shape.unique : Shape v F c A → Shape v F c' A' → c = c' ∧ A = A' := fun ⟨a, b, r, r0, j, h⟩ ⟨a', b', r', r0', j', h'⟩ => by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j + (j.natAbs + j'.natAbs) by omega)
  obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j' + (j.natAbs + j'.natAbs) by omega)
  have e : C (r * c) * ((k • {0} + A).map (X - C ·)).prod = C (r' * c') * ((k' • {0} + A').map (X - C ·)).prod := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun T (T0 : T ≠ 0) => ?_)
    have := (h (log T / Real.log (q v))).symm.trans (h' _)
    rw [show (qs v (log T / Real.log (q v)))⁻¹ = T by rw [residueCpow_eq_exp, ← Complex.exp_neg, mul_neg, neg_neg, mul_div_cancel₀ _ (ofReal_ne_zero.2 (Real.log_pos (q1 v)).ne'), exp_log T0]] at this
    simp only [Set.mem_ofPred_eq, eval_mul, eval_multiset_prod, Multiset.map_map, Multiset.map_add, Multiset.prod_add, Multiset.map_nsmul, Multiset.prod_nsmul]
    simp [← zpow_natCast T, ← hk, ← hk', zpow_add₀ T0]
    linear_combination T ^ |j| * T ^ |j'| * this
  have l := congrArg leadingCoeff e
  simp only [(monic_multisetProd_X_sub_C _).leadingCoeff_C_mul] at l
  obtain rfl : r = r' := by simpa [a, a', abs_of_pos, r0, r0'] using congrArg norm l
  obtain rfl := mul_left_cancel₀ (ofReal_ne_zero.2 r0.ne') l
  have := congrArg (fun P => P.roots.filter (· ≠ 0)) (mul_left_cancel₀ (C_ne_zero.2 (mul_ne_zero (ofReal_ne_zero.2 r0.ne') (by rintro rfl; simp at a))) e)
  simp only [roots_multiset_prod_X_sub_C] at this
  have f {A : Multiset ℂ} (b : 0 ∉ A) : A.filter (¬ · = 0) = A := Multiset.filter_eq_self.2 fun _ m e => b (e ▸ m)
  simpa [Multiset.filter_nsmul, Multiset.filter_singleton, f b, f b'] using this

variable (v) in
def pt (u : ℂ) (r : ℝ) : ℂ := u * (q v ^ r : ℝ)
section
variable {u : ℂ} (h : ‖u‖ = 1) (r x : ℝ)
include h
theorem norm_pt : ‖pt v u r‖ = q v ^ r := by simp [pt, h, abs_of_pos (Real.rpow_pos_of_pos (one_pos.trans (q1 v)) r)]
theorem pt_ne : 0 ≠ pt v u r := fun e => by simpa [← e] using (Real.rpow_pos_of_pos (one_pos.trans (q1 v)) r).trans_eq (norm_pt h r).symm
theorem polar (f : ℂ → ℝ → ℂ) : f (pt v u r / ‖pt v u r‖) (Real.logb (q v) ‖pt v u r‖) = f u r := by
  have := one_pos.trans (q1 v)
  rw [norm_pt h, Real.logb_rpow this (q1 v).ne', pt, mul_div_cancel_right₀ _ (ofReal_ne_zero.2 (by positivity))]
omit h in
theorem residueCpow_add_real (s : ℂ) : qs v (s + x) = qs v s / (q v ^ x : ℝ) := by rw [qs, qs, neg_add', cpow_sub _ _ (q0 v), ofReal_cpow (zero_le_one.trans (q1 v).le)]
theorem zero : Shape v (fun s => 1 - pt v u r * qs v (s + x)) 1 {pt v u (r - x)} := ⟨norm_one, by simpa using pt_ne h _, 1, one_pos, -1, fun s => by
  have := residueCpow_ne_zero (v := v) s
  simp [pt, residueCpow_add_real, Real.rpow_sub (one_pos.trans (q1 v))]; field⟩
theorem pole : Shape v (fun s => conj (1 - pt v u r * conj (1 / (q v * qs v (s + x))))) (-u)⁻¹ {pt v u (1 - r - x)} :=
  have a := one_pos.trans (q1 v)
  ⟨by simp [h], by simpa using pt_ne h _, q v ^ r * q v ^ x / q v, by positivity, 0, fun s => by
    have := residueCpow_ne_zero (v := v) s
    have := q0 v
    have : u ≠ 0 := by rintro rfl; simp at h
    have b y : ((q v ^ (y : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have := b r; have := b x
    simp [pt, residueCpow_add_real, Real.rpow_sub a, ← inv_eq_conj h]; field⟩
end

variable [AdeleTopologyProperties K] {Y : RealIsobaricSum K} {D : (Ad K)ˣ}
theorem eps (L : EpsilonFactors₂.LocalDataRules K) (hY : IsSum Y) (hD : IsDif D) (x : ℝ) : Shape v (fun s => Pairs.epsilon Y D v (s + x)) (EpsilonFactors₂.root Y v) 0 := by
  obtain ⟨d, hd, -⟩ := L.dif
  have a := one_pos.trans (q1 v)
  refine ⟨?_, by simp, .exp ((EpsilonFactors₂.cond Y v + Y.rank * d v) * Real.log (q v) * (1 / 2 - x)), Real.exp_pos _, -(EpsilonFactors₂.cond Y v + Y.rank * d v), fun s => ?_⟩
  · rw [EpsilonFactors₂.root, norm_prod]
    exact Finset.prod_eq_one fun i _ => ((L.loc _ v ((ArtinMapAndLocalConstantLaws.members hY).1 i) _ _ _).2 ⟨rfl, rfl⟩).2.1
  · simp only [Pairs.epsilon, hd D hD v, NormTwistShift.cpow_eq a (pow_pos a _), residueCpow_eq_exp, ← Complex.exp_neg, ← exp_int_mul, ofReal_exp, Real.log_pow, mul_comm _ (EpsilonFactors₂.root Y v), mul_assoc,
      Multiset.map_zero, Multiset.prod_zero, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring

variable (v) in
def jump (f : ℂ → ℝ → ℂ) (x : ℝ) (z : ℂ) : ℂ := f (z / ‖z‖) (-(wt v z : ℝ) / 2 - x) - f (z / ‖z‖) (1 - -(wt v z : ℝ) / 2 - x)
omit [AdeleTopologyProperties K] in
theorem unit {β} (h : HasHalfIntegralWeights (q v) β) {z} (m : z ∈ β) : ‖z / ‖z‖‖ = 1 ∧ pt v (z / ‖z‖) (-(wt v z : ℝ) / 2) = z := by
  have : z ≠ 0 := norm_pos_iff.1 (norm_eq h m ▸ Real.rpow_pos_of_pos (one_pos.trans (q1 v)) _)
  simp [pt, ← norm_eq h m, this]

theorem divisor (L : EpsilonFactors₂.LocalDataRules K) (H : ∀ Y, IsSum Y → HasHalfIntegralWeights (q v) (lr (systemOf Y) v)) {S} (hY : IsSum Y) (hS : ∀ y ∈ S, IsSum y.1) (h : Multiplies v Y S) :
    EpsilonFactors₂.root Y v * (S.map fun y => ((lr (systemOf y.1) v).map fun z : ℂ => (-(z / ‖z‖))⁻¹).prod).prod =
      ((lr (systemOf Y) v).map fun z : ℂ => (-(z / ‖z‖))⁻¹).prod * (S.map (EpsilonFactors₂.root ·.1 v)).prod ∧
    ∀ f, ((lr (systemOf Y) v).map (jump v f 0)).sum = (S.map fun y => ((lr (systemOf y.1) v).map (jump v f y.2)).sum).sum := by
  obtain ⟨D, hD⟩ := Main.Top.adelic_analysis_aux_one K
  have n {Y} (hY : IsSum Y) x : Shape v (numer v D Y x) (EpsilonFactors₂.root Y v) ((lr (systemOf Y) v).map fun z : ℂ => pt v (z / ‖z‖) (-(wt v z : ℝ) / 2 - x)) := by
    convert (eps L hY hD x).mul (Shape.prod fun z m => zero (unit (H Y hY) m).1 (-(wt v z : ℝ) / 2) x) using 1
    · ext s
      simp only [numer, eulerFactorPolynomial, Pi.mul_apply, Pi.multiset_prod_apply, Multiset.map_map, Function.comp_apply]
      exact congrArg _ (congrArg _ (Multiset.map_congr rfl fun z m => by rw [(unit (H Y hY) m).2]))
    all_goals simp
  have d {Y} (hY : IsSum Y) x : Shape v (denom v Y x) ((lr (systemOf Y) v).map fun z : ℂ => (-(z / ‖z‖))⁻¹).prod ((lr (systemOf Y) v).map fun z : ℂ => pt v (z / ‖z‖) (1 - -(wt v z : ℝ) / 2 - x)) := by
    convert Shape.prod fun z m => pole (v := v) (unit (H Y hY) m).1 (-(wt v z : ℝ) / 2) x using 1
    · ext s
      simp only [denom, EpsilonFactors₂.eul', eulerFactorPolynomial, map_multiset_prod, Pi.multiset_prod_apply, Multiset.map_map, Function.comp_apply]
      exact congrArg _ (Multiset.map_congr rfl fun z m => by rw [(unit (H Y hY) m).2])
    · simp
  obtain ⟨a, b⟩ := ((n hY 0).mul (Shape.prod fun y m => d (hS y m) y.2)).unique (h D hD ▸ (d hY 0).mul (Shape.prod fun y m => n (hS y m) y.2))
  refine ⟨a, fun f => ?_⟩
  have c {Y} (hY : IsSum Y) x : ((lr (systemOf Y) v).map (jump v f x)).sum = _ :=
    (congrArg _ (Multiset.map_congr rfl fun z m => congrArg₂ _ (polar (v := v) (unit (H Y hY) m).1 _ f).symm (polar (v := v) (unit (H Y hY) m).1 _ f).symm)).trans Multiset.sum_map_sub
  have := congrArg (fun A => (A.map fun z : ℂ => f (z / ‖z‖) (Real.logb (q v) ‖z‖)).sum) b
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_apply] at this
  rw [c hY, Multiset.map_congr rfl fun y m => c (hS y m) y.2, Multiset.sum_map_sub]
  linear_combination this
end DivisorShapes
open DivisorShapes LocalBijection.BoundedParameterInverseRoots Polynomial

theorem s_divisors (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_divisors K := by
  intro k R p t v ⟨r, A, H⟩ hp Y S hY hS h
  obtain ⟨H, -, l⟩ := H K
  have := Main.Top.s_Ra_adelesLocallyCompact ℚ
  have L Y (hY : IsSum Y) := (r K p t Y _ hY (.inl k)).2 v hp
  obtain ⟨a, b⟩ := divisor (H k).2.1.2.1 (fun Y hY => (L Y hY).1) hY hS h
  refine ⟨?_, fun g hg θ d c => ?_⟩
  · have e {Y} (hY : IsSum Y) x : plain v Y = EpsilonFactors₂.root Y v / ((lr (systemOf Y) v).map fun z : ℂ => (-(z / ‖z‖))⁻¹).prod *
        exp ((lr (systemOf Y) v).map (jump v (fun u r => r * log (-u)) x)).sum := by
      rw [plain, monodromy, exp_multiset_sum, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← Multiset.prod_map_inv, ← Multiset.prod_map_inv, Multiset.map_map, ← Multiset.prod_map_mul]
      refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun z m => ?_))
      have n : -(z / ‖z‖) ≠ 0 := norm_pos_iff.1 (by rw [norm_neg, (unit (L Y hY).1 m).1]; exact one_pos)
      rw [Function.comp_apply, show jump v _ x z = -((wt v z + 1 : ℕ) * log (-(z / ‖z‖))) by rw [jump]; push_cast; ring, Complex.exp_neg, exp_nat_mul, exp_log n, neg_div, wt]
      field
    have n {Y} (hY : IsSum Y) : ((lr (systemOf Y) v).map fun z : ℂ => (-(z / ‖z‖))⁻¹).prod ≠ 0 := Multiset.prod_ne_zero fun m => by
      obtain ⟨z, m, e⟩ := Multiset.mem_map.1 m
      simpa [neg_eq_zero.1 (inv_eq_zero.1 e)] using (unit (L Y hY).1 m).1
    rw [e hY 0, b, Multiset.map_congr rfl fun y m => e (hS y m) y.2, Multiset.prod_map_mul, Multiset.prod_map_div, exp_multiset_sum, Multiset.map_map,
      (div_eq_div_iff (n hY) (Multiset.prod_ne_zero fun m => have ⟨y, m, e⟩ := Multiset.mem_map.1 m; n (hS y m) e)).2 (a.trans (mul_comm ..))]
    rfl
  · obtain ⟨j, hj⟩ := ((l p t).deg v hp).1 g hg
    lift j to ℕ+ using pos_of_mul_pos_right (hj ▸ d) (Nat.cast_nonneg _)
    let M Y (θ : ℝ) : ℂ := ((lr (systemOf Y) v).map fun z : ℂ => (z / ‖z‖) ^ (j : ℕ) * ((Chebyshev.U ℝ (wt v z)).eval θ.cos : ℝ)).sum
    have e {Y} (hY : IsSum Y) : cosetMean t (R t (systemOf Y)) g = M Y θ := ((L Y hY).2 g hg j hj).trans (by simp only [M, ← c]; rfl)
    have cM Y : Continuous (M Y) := continuous_multiset_sum _ fun z _ => by fun_prop
    have c2 : Continuous fun θ : ℝ => (S.map fun y => exp (2 * θ * y.2 * I) * M y.1 θ).sum := by
      clear_value M
      exact continuous_multiset_sum S fun y _ => by fun_prop
    rw [e hY, Multiset.map_congr rfl fun y m => congrArg _ (e (hS y m))]
    refine congrFun (Continuous.ext_on (s := {θ : ℝ | θ.sin = 0}ᶜ) ?_ (cM Y) c2 fun θ s => ?_) θ
    · exact ((Set.countable_range fun n : ℤ => n * Real.pi).mono fun θ => Real.sin_eq_zero_iff.1).dense_compl ℝ
    · have u Y (x : ℝ) : ((lr (systemOf Y) v).map (jump v (fun u r => u ^ (j : ℕ) * exp (θ * (1 - 2 * r) * I)) x)).sum = exp (2 * θ * x * I) * M Y θ * (2 * θ.sin * I) := by
        rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_right]
        refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
        have := congrArg ofReal (Chebyshev.U_real_cos θ (wt v z))
        rw [ofReal_mul, ofReal_sin (_ * _), Complex.sin] at this
        rw [jump, ← mul_sub, show θ * (1 - 2 * ((-(wt v z : ℝ) / 2 - x : ℝ) : ℂ)) * I = 2 * θ * x * I + (((wt v z : ℤ) + 1) * θ : ℝ) * I by push_cast; ring,
          show θ * (1 - 2 * ((1 - -(wt v z : ℝ) / 2 - x : ℝ) : ℂ)) * I = 2 * θ * x * I + -(((wt v z : ℤ) + 1) * θ : ℝ) * I by push_cast; ring, Complex.exp_add, Complex.exp_add]
        linear_combination -(2 * I * exp (2 * θ * x * I) * (z / ‖z‖) ^ (j : ℕ)) * this - (exp (2 * θ * x * I) * (z / ‖z‖) ^ (j : ℕ) * (exp (-(((wt v z : ℤ) + 1) * θ : ℝ) * I) - exp ((((wt v z : ℤ) + 1) * θ : ℝ) * I))) * I_mul_I
      have := b fun u r => u ^ (j : ℕ) * exp (θ * (1 - 2 * r) * I)
      simp only [u, Multiset.sum_map_mul_right] at this
      simpa using mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 s)) I_ne_zero) this

end GeneralLinearForms.Deligne

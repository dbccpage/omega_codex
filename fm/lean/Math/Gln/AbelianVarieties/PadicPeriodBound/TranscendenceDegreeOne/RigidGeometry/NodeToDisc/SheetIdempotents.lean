import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ClassesModuloPowersEnv
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ValuesAtPoint

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MvPowerSeries (coeff constantCoeff)
namespace Dd
variable {n p : ℕ} [Fact p.Prime] {R G : Type} [CommRing R] [Fintype G] [DecidableEq G] {o o' m : Fin n → ℕ}
def ShiftedMonomialSeries (d : Fin n → R) (γ : Fin n → ℕ) : PS n R := ∏ i, (.C (d i) + .X i) ^ γ i
theorem shiftedMonomial_add (d : Fin n → R) (γ γ' : Fin n →₀ ℕ) : ShiftedMonomialSeries d (γ + γ' : Fin n →₀ ℕ) = ShiftedMonomialSeries d γ * ShiftedMonomialSeries d γ' := by simp [ShiftedMonomialSeries, pow_add, Finset.prod_mul_distrib]
variable (o m) in
def Tm (d : Fin n → R) : Matrix (ExponentBox₅ o) (ExponentBox₅ m) R := fun y x => coeff (mon y) (ShiftedMonomialSeries d (mon x))
theorem jetMatrix_mul_shiftMatrix_apply (F : PS n R) (d : Fin n → R) (y x) : (jm o F * Tm o m d) y x = coeff (mon y) (F * ShiftedMonomialSeries d (mon x)) := (cut_ser o _ _ _).symm
theorem shiftMatrix_commutator_apply (F F' : PS n R) (d : Fin n → R) (y x) : (Tm o m d * jH m (F, F').1 - jH o (F, F').2 * Tm o m d) y x =
    ∑ γ : ExponentBox₅ m, coeff (mon γ) (F * .monomial (mon x) 1) * coeff (mon y) (ShiftedMonomialSeries d (mon γ)) - coeff (mon y) (F' * ShiftedMonomialSeries d (mon x)) :=
  congrArg₂ _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (jetMatrix_mul_shiftMatrix_apply _ _ _ _)
theorem ex_ge {γ : Fin n →₀ ℕ} (u : ∀ x : ExponentBox₅ m, mon x ≠ γ) : ∃ v, m v ≤ γ v := by
  by_contra! l; exact u (fun v => ⟨_, l v⟩) (Finsupp.ext fun _ => rfl)
theorem translationMatrix_zero₂ (y : ExponentBox₅ o) (x : ExponentBox₅ m) : Tm o m (0 : Fin n → R) y x = if mon y = mon x then 1 else 0 := by
  rw [Tm, show ShiftedMonomialSeries (0 : Fin n → R) (mon x) = .monomial (mon x) 1 by simp [ShiftedMonomialSeries, MvPowerSeries.monomial_one_eq, Finsupp.prod_fintype], MvPowerSeries.coeff_monomial]
def inc (h : ∀ i, o i ≤ m i) (y : ExponentBox₅ o) : ExponentBox₅ m := fun i => (y i).castLE (h i)
theorem shiftMatrix_zero_eq_transpose_inclusion (h : ∀ i, o i ≤ m i) : Tm o m (0 : Fin n → R) = (mx R (inc h))ᵀ := by
  ext y x; rw [translationMatrix_zero₂, transpose_apply, mx]; by_cases e : x = inc h y
  exacts [by rw [if_pos e, if_pos (e ▸ rfl)], by rw [if_neg e, if_neg fun u => e (mon_inj' u.symm)]]
theorem shiftMatrix_zero_mul_jetMatrix (h : ∀ i, o i ≤ m i) (F : PS n R) : Tm o m 0 * jm m F = jm o F * Tm o m 0 := by
  ext y x; rw [jetMatrix_mul_shiftMatrix_apply, shiftMatrix_zero_eq_transpose_inclusion h, show ShiftedMonomialSeries (0 : Fin n → R) (mon x) = .monomial (mon x) 1 by simp [ShiftedMonomialSeries, MvPowerSeries.monomial_one_eq, Finsupp.prod_fintype]]
  exact (Finset.sum_eq_single (inc h y) (fun _ _ u => mul_eq_zero_of_left (if_neg u) _) (by simp)).trans ((congrArg (· * _) (if_pos rfl)).trans (one_mul _))
theorem exists_rightInverse_shiftMatrix (h : ∀ i, o i ≤ m i) (d : Fin n → R) : ∃ U : Matrix (ExponentBox₅ m) (ExponentBox₅ o) R, Tm o m d * U = 1 := by
  have a : (Tm o o d).det = 1 := by
    letI := LinearOrder.lift' (fun y : ExponentBox₅ o => lex y) fun _ _ => lex_inj.1
    have := det_of_upperTriangular (M := Tm o o d) fun y x l => by
      obtain ⟨i, l⟩ := not_forall.1 (mt (lex_le (a := y) (c := x)) (not_le.2 l))
      rw [Tm, ShiftedMonomialSeries, coeff_tr, Finset.prod_eq_zero (Finset.mem_univ i)]
      rw [Nat.choose_eq_zero_of_lt (not_le.1 l)]; simp
    convert this using 1
    simp [Tm, ShiftedMonomialSeries, coeff_tr]
  refine ⟨mx R (inc h) * (Tm o o d)⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, show Tm o m d * mx R (inc h) = Tm o o d by ext; simp [Matrix.mul_apply, mx]; rfl, mul_nonsing_inv _ (by simp [a])]
variable {d : Fin n → ℂ_[p]} {F F' : PS n ℂ_[p]} {ε : ℝ} {s : ℕ}
variable (d F F') in
def Shf : Prop := ∀ β, HasSum (fun γ : Fin n →₀ ℕ => coeff γ F * coeff β (ShiftedMonomialSeries d γ)) (coeff β F')
theorem Shf.mul (h : Shf d F F') (x : Fin n →₀ ℕ) : Shf d (F * .monomial x 1) (F' * ShiftedMonomialSeries d x) := fun β => by
  refine ((add_left_injective x).hasSum_iff fun γ a => ?_).1 ?_
  · rw [MvPowerSeries.coeff_mul_monomial, if_neg fun l => a ⟨γ - x, tsub_add_cancel_of_le l⟩, zero_mul]
  · rw [MvPowerSeries.coeff_mul]
    refine (congrArg (HasSum · _) (funext fun γ => ?_)).mpr (hasSum_sum (s := Finset.HasAntidiagonal.antidiagonal β) fun (q : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) _ => (h q.1).mul_right (coeff q.2 (ShiftedMonomialSeries d x)))
    simp [shiftedMonomial_add, MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_mul β, Finset.mul_sum, mul_assoc, -Finsupp.coe_add]
theorem shift_residueDiscTaylorSeries {K₀ : IntermediateField ℚ ℂ} {g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} (X : Tow Φ K N) (h : Std Φ K l) {φ φ' : X.S →+* ℂ_[p]}
    (i : ∀ f, ‖φ f‖ ≤ 1) (hd : ∀ i, ‖d i‖ < 1) (e : ∀ f, φ' f = evS d (X.residueDiscTaylorSeries φ f)) (f) : Shf d (X.residueDiscTaylorSeries φ f) (X.residueDiscTaylorSeries φ' f) := fun β => by
  refine ((add_left_injective β).hasSum_iff fun γ a => ?_).1 ?_
  · obtain ⟨i, l⟩ := not_forall.1 fun l : ∀ i, β i ≤ γ i => a ⟨γ - β, tsub_add_cancel_of_le l⟩
    rw [ShiftedMonomialSeries, coeff_tr, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt (not_le.1 l)]; simp), mul_zero]
  · rw [X.coeff_residueDiscTaylorSeries, e]
    refine (congrArg (HasSum · _) (funext fun γ => ?_)).mpr ((HasPolynomialGrowthCoeff.summable hd (polynomialGrowth_of_mem_integralSeries (X.tay_int φ h i (X.D β f)))).hasSum.div_const ((∏ i, (β i).factorial : ℕ) : ℂ_[p]))
    have z : ∀ γ : Fin n →₀ ℕ, ((∏ i, (γ i).factorial : ℕ) : ℂ_[p]) ≠ 0 := fun γ => Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
    have w : ((∏ i, ((γ + β) i).factorial : ℕ) : ℂ_[p]) = (∏ i, (((γ + β) i).choose (β i) : ℂ_[p])) * (∏ i, (γ i).factorial : ℕ) * (∏ i, (β i).factorial : ℕ) := by
      rw [← Nat.cast_prod, ← Nat.cast_mul, ← Nat.cast_mul, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact congrArg _ (Finset.prod_congr rfl fun i _ => (Nat.add_choose_mul_factorial_mul_factorial _ _).symm)
    have := z (γ + β)
    rw [Function.comp, X.coeff_residueDiscTaylorSeries, X.tay_coeff, X.D_D h.fam, ShiftedMonomialSeries, coeff_tr, Finset.prod_mul_distrib, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div,
      div_eq_div_iff this (mul_ne_zero (z _) (z _)), w]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.add_sub_cancel]; ring
variable (ε) in
def SheetPadicMatrixCondition {I J : Type} (t : Matrix I J ℂ_[p]) : Prop := ∀ y x, ‖t y x‖ ≤ ε
theorem SheetPadicMatrixCondition.mul {I J L : Type} [Fintype J] {t : Matrix I J ℂ_[p]} {t' : Matrix J L ℂ_[p]} {ε'} (h : SheetPadicMatrixCondition ε t) (h' : SheetPadicMatrixCondition ε' t') (z : 0 ≤ ε) (z' : 0 ≤ ε') : SheetPadicMatrixCondition (ε * ε') (t * t') := fun y x =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg z z') fun a _ => (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) z)
theorem SheetPadicMatrixCondition.add {I J : Type} {t t' : Matrix I J ℂ_[p]} (h : SheetPadicMatrixCondition ε t) (h' : SheetPadicMatrixCondition ε t') : SheetPadicMatrixCondition ε (t + t') := fun _ _ => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h _ _) (h' _ _))
theorem jetHom_bounded_of_integral (h : F ∈ IntS p n) : SheetPadicMatrixCondition 1 (jH o F) := fun y x => by rw [show jH o F y x = _ from jetMatrix_apply₂ _ _ _]; split_ifs; exacts [h _, by simp]
variable (o m d) in
def ShiftRelatedSeriesPairs (ε : ℝ≥0) : Subring (PS n ℂ_[p] × PS n ℂ_[p]) where
  carrier := {F | F.1 ∈ IntS p n ∧ F.2 ∈ IntS p n ∧ SheetPadicMatrixCondition ε (Tm o m d * jH m F.1 - jH o F.2 * Tm o m d)}
  mul_mem' {F H} h k := ⟨mul_mem h.1 k.1, mul_mem h.2.1 k.2.1, by
    have := ((h.2.2.mul (jetHom_bounded_of_integral k.1) ε.2 one_pos.le).add (mul_comm (1 : ℝ) _ ▸ (jetHom_bounded_of_integral h.2.1).mul k.2.2 one_pos.le ε.2))
    rw [mul_one] at this
    convert this using 1
    simp [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub]⟩
  one_mem' := ⟨one_mem _, one_mem _, by simp [SheetPadicMatrixCondition]⟩
  add_mem' h k := ⟨add_mem h.1 k.1, add_mem h.2.1 k.2.1, by convert h.2.2.add k.2.2 using 1; simp [Matrix.mul_add, Matrix.add_mul]; abel⟩
  zero_mem' := ⟨zero_mem _, zero_mem _, by simp [SheetPadicMatrixCondition]⟩
  neg_mem' h := ⟨neg_mem h.1, neg_mem h.2.1, fun y x => by
    rw [← norm_neg]; convert h.2.2 y x using 2; simp [Matrix.mul_neg, Matrix.neg_mul]; abel⟩
variable {ε : ℝ≥0}
theorem const_pair_mem_shiftRelatedSeriesPairs {a : ℂ_[p]} (h : ‖a‖ ≤ 1) : (.C a, .C a) ∈ ShiftRelatedSeriesPairs o m d ε := ⟨C_mem_integralSeries h, C_mem_integralSeries h, by simp [jetHom_C, SheetPadicMatrixCondition]⟩
theorem hs_tail {I J : Type} [Fintype J] {f : I → ℂ_[p]} {a} (h : HasSum f a) (e : J ↪ I) (b : ∀ γ, (∀ x, e x ≠ γ) → ‖f γ‖ ≤ ε) : ‖∑ x, f (e x) - a‖ ≤ ε := by
  rw [← h.tsum_eq, ← h.summable.sum_add_tsum_compl (s := Finset.univ.map e), Finset.sum_map, sub_add_cancel_left, norm_neg]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg ε.2 fun γ => b _ fun x k => γ.2 (Finset.mem_map.2 ⟨x, Finset.mem_univ _, k⟩)
theorem norm_coeff_shiftedMonomial_le (hd : ∀ i, ‖d i‖ ≤ 1) (β : Fin n →₀ ℕ) (γ : Fin n → ℕ) (v) : ‖coeff β (ShiftedMonomialSeries d γ)‖ ≤ ‖d v‖ ^ (γ v - β v) := by
  have t : ∀ v, ‖((γ v).choose (β v) * d v ^ (γ v - β v) : ℂ_[p])‖ ≤ ‖d v‖ ^ (γ v - β v) := fun v => by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)
  rw [ShiftedMonomialSeries, coeff_tr, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => (t v).trans (pow_le_one₀ (norm_nonneg _) (hd v)))).trans (t v)
theorem int_mon (i : F ∈ IntS p n) (x γ) : ‖coeff γ (F * .monomial x 1)‖ ≤ 1 := by
  rw [MvPowerSeries.coeff_mul_monomial]; split_ifs; exacts [by rw [mul_one]; exact i _, by simp]
theorem Shf.rl (h : Shf d F F') (i : F ∈ IntS p n) (i' : F' ∈ IntS p n) (hd : ∀ i, ‖d i‖ ≤ 1 ∧ ‖d i‖ ^ s ≤ ε ∧ o i + s ≤ m i) : (F, F') ∈ ShiftRelatedSeriesPairs o m d ε := by
  refine ⟨i, i', fun y x => ?_⟩
  rw [shiftMatrix_commutator_apply]
  have a := hs_tail (ε := ε) (h.mul (mon x) (mon y)) (J := ExponentBox₅ m) ⟨mon, fun _ _ => mon_inj'⟩
  simp only [Function.Embedding.coeFn_mk] at a
  refine a fun γ u => ?_
  obtain ⟨v, l⟩ := ex_ge u
  have b : s ≤ γ v - mon y v := by
    have : mon y v < o v := (y v).2
    have := (hd v).2.2; omega
  have f := (norm_coeff_shiftedMonomial_le (fun i => (hd i).1) (mon y) γ v).trans ((pow_le_pow_of_le_one (norm_nonneg _) (hd v).1 b).trans (hd v).2.1)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (int_mon i _ _)).trans f
theorem int_inv (i : F ∈ IntS p n) (u : ‖constantCoeff F‖ = 1) : F⁻¹ ∈ IntS p n ∧ F * F⁻¹ = 1 := by
  have a : F * F⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ fun e => by simp [e] at u
  refine ⟨hensel_int _ (.C F * .X - 1) (fun k => ?_) (by simp [a]) (by simp [u]) (by simp [u]), a⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  exact sub_mem (by split_ifs; exacts [i, zero_mem _]) (by split_ifs; exacts [one_mem _, zero_mem _])
theorem exists_inv_mem_shiftRelatedSeriesPairs {F : PS n ℂ_[p] × PS n ℂ_[p]} (h : F ∈ ShiftRelatedSeriesPairs o m d ε) (u : ‖constantCoeff F.1‖ = 1) (u' : ‖constantCoeff F.2‖ = 1) : ∃ H ∈ ShiftRelatedSeriesPairs o m d ε, F * H = 1 := by
  obtain ⟨a, b⟩ := int_inv h.1 u
  obtain ⟨a', b'⟩ := int_inv h.2.1 u'
  refine ⟨(_, _), ⟨a, a', fun y x => ?_⟩, Prod.ext b b'⟩
  have := ((jetHom_bounded_of_integral a').mul h.2.2 one_pos.le ε.2).mul (jetHom_bounded_of_integral a) (by simp) one_pos.le y x
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (jH o _) (jH o _), Matrix.mul_assoc _ (_ * _), Matrix.mul_assoc _ (jH m _), ← map_mul, ← map_mul, b, mul_comm _ F.2, b'] at this
  simpa [norm_sub_rev] using this
abbrev f1 : ShiftRelatedSeriesPairs o m d ε →+* PS n ℂ_[p] := (RingHom.fst _ _).comp (Subring.subtype _)
abbrev f2 : ShiftRelatedSeriesPairs o m d ε →+* PS n ℂ_[p] := (RingHom.snd _ _).comp (Subring.subtype _)
abbrev vi (o : Fin n → ℕ) : Matrix G G (PS n R) →+* Matrix (G × ExponentBox₅ o) (G × ExponentBox₅ o) R := blockMatrixHom (jH o) G
abbrev T1 (G : Type) [DecidableEq G] (o m : Fin n → ℕ) (d : Fin n → R) : Matrix (G × ExponentBox₅ o) (G × ExponentBox₅ m) R := (1 : Matrix G G R) ⊗ₖ Tm o m d
theorem key {B C : Matrix G G (ShiftRelatedSeriesPairs o m d ε)} {H U V F : G → ShiftRelatedSeriesPairs o m d ε} (e : B * C = diagonal (H * U)) (v : ∀ σ, U σ * V σ = 1)
    {t : Matrix (G × ExponentBox₅ m) (G × ExponentBox₅ m) ℂ_[p]} (u : IsUnit (vi m (B.map f1))) (h : vi m (B.map f1) * t = vi m (diagonal fun σ => f1 (H σ * F σ)) * vi m (B.map f1)) :
    SheetPadicMatrixCondition 1 t ∧ SheetPadicMatrixCondition ε (vi o (B.map f2) * T1 G o m d * t - vi o (diagonal fun σ => f2 (H σ * F σ)) * (vi o (B.map f2) * T1 G o m d)) := by
  obtain ⟨M, a⟩ : ∃ M, B * M = diagonal (H * F) * B := ⟨C * diagonal (V * F) * B, by
    rw [← mul_assoc, ← mul_assoc, e, diagonal_mul_diagonal]; congr 2; funext σ; simp only [Pi.mul_apply]; linear_combination (H σ * F σ) * v σ⟩
  have b : ∀ f : ShiftRelatedSeriesPairs o m d ε →+* PS n ℂ_[p], B.map f * M.map f = (diagonal fun σ => f (H σ * F σ)) * B.map f := fun f => by
    rw [← Matrix.map_mul, a, Matrix.map_mul, diagonal_map (map_zero _)]; rfl
  obtain rfl : t = vi m (M.map f1) := u.mul_left_cancel (by rw [h, ← map_mul, ← map_mul, b])
  refine ⟨fun y x => jetHom_bounded_of_integral (M _ _).2.1 _ _, ?_⟩
  rw [← Matrix.mul_assoc, ← map_mul, ← b, map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub, ← one_mul (ε : ℝ)]
  refine SheetPadicMatrixCondition.mul (fun y x => jetHom_bounded_of_integral (B _ _).2.2.1 _ _) (fun y x => ?_) one_pos.le ε.2
  convert (M y.1 x.1).2.2.2 y.2 x.2 using 2
  simp [Matrix.mul_apply, sum_prod_type, one_apply, blockMatrixHom, via]
theorem exC {K₀ : IntermediateField ℚ ℂ} {g N t s : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {X : Tow Φ K N} (B : X.Frame t s) (ι : G ≃ X.G) {φ : X.S →+* ℂ_[p]}
    (i : ∀ f, ‖φ f‖ ≤ 1) (sheet : p ≠ 2 ∨ ‖φ ⟨_, X.le a_mem⟩‖ < 1) : ∃ (C : Matrix G G X.S) (u : G → X.S), (Matrix.of fun σ a => (ι σ).1 (B.b (ι a))) * C = diagonal ((fun σ => (ι σ).1 B.h) * u) ∧ ∀ σ, ‖φ (u σ)‖ = 1 := by
  have a : ∀ σ σ' : G, ∃ f, σ' ≠ σ → ‖φ ((ι σ).1 f - (ι σ').1 f)‖ = 1 := fun σ σ' => by
    by_contra! k
    refine (k 0).1 (ι.injective (mul_inv_eq_one.1 (Subtype.ext (X.sep_sheet φ i sheet _ (ι σ * (ι σ')⁻¹).2 fun f => ?_))).symm)
    simpa using (i _).lt_of_ne (k ((ι σ').1.symm f)).2
  choose f a using a
  let E : X.S →+* G → X.S := Pi.ringHom fun σ => (ι σ).1.toRingHom
  have b : ∀ v ∈ Algebra.adjoin X.S (Set.range E), ∃ c, (Matrix.of fun σ a => (ι σ).1 (B.b (ι a))) *ᵥ c = E B.h * v := fun v k => by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, show Set.range E = (MonoidHom.mrange E : Set _) from rfl, Submonoid.closure_eq] at k
    induction k using Submodule.span_induction with
    | mem v k =>
      obtain ⟨f, rfl⟩ := k
      refine ⟨fun a => B.co f (ι a), funext fun σ => ?_⟩
      rw [← map_mul, B.sum, map_sum, Finset.sum_apply, ← ι.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      change _ = (ι σ).1 _
      rw [map_mul, (X.fixed _).2 (B.mem _ _) _ (ι σ).2, mul_comm]; rfl
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ k k' => exact ⟨k.choose + k'.choose, by rw [mulVec_add, k.choose_spec, k'.choose_spec, mul_add]⟩
    | smul r _ _ k => exact ⟨r • k.choose, by rw [mulVec_smul, k.choose_spec, mul_smul_comm]⟩
  choose C b using fun σ => b (∏ σ' ∈ Finset.univ.erase σ, (E (f σ σ') - algebraMap _ _ ((ι σ').1 (f σ σ'))))
    (prod_mem fun _ _ => sub_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (algebraMap_mem _ _))
  refine ⟨.of fun a σ => C σ a, fun σ => ∏ σ' ∈ Finset.univ.erase σ, ((ι σ).1 (f σ σ') - (ι σ').1 (f σ σ')), ?_, fun σ => ?_⟩
  · ext1 σ' σ
    refine (congrFun (b σ) σ').trans ?_
    rw [Pi.mul_apply, Finset.prod_apply, diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩) (sub_self _))
  · rw [map_prod, norm_prod]; exact Finset.prod_eq_one fun σ' h => a _ _ (Finset.mem_erase.1 h).1
end Dd

end TranscendenceDegreeOne.E

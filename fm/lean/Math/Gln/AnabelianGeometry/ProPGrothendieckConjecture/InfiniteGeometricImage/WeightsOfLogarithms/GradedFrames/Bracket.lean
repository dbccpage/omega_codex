import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.HomogeneousEigenvectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open scoped Classical
variable {k I J : Type} [Field k] [Fintype I] {β ε κ τ : k} {f e : PolynomialPowerSeries k⟦X⟧}
theorem g1_c (f e : PolynomialPowerSeries k⟦X⟧) : cf 0 0 0 (f * e) = cf 0 0 0 f * cf 0 0 0 e ∧ cf 1 0 0 (f * e) = cf 0 0 0 f * cf 1 0 0 e + cf 1 0 0 f * cf 0 0 0 e ∧ cf 0 0 1 (f * e) = cf 0 0 0 f * cf 0 0 1 e + cf 0 0 1 f * cf 0 0 0 e := by
  simp [polynomialPowerSeries_coeff_mul, Finset.Nat.antidiagonal_succ]
theorem g1_d (d : Module.End k (PolynomialPowerSeries k⟦X⟧)) (h : ∀ f e, d (f * e) = d f * e + f * d e) (M : Matrix J I (PolynomialPowerSeries k⟦X⟧)) (y) : d.compLeft J (M *ᵥ y) = M.map d *ᵥ y + M *ᵥ d.compLeft I y :=
  funext fun a => by simp [mulVec, dotProduct, h, Finset.sum_add_distrib]
theorem g1_1 (d : Module.End k (PolynomialPowerSeries k⟦X⟧)) (h : ∀ f e, d (f * e) = d f * e + f * d e) (c : k) : d (algebraMap k _ c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, show d 1 = 0 by simpa using h 1 1, smul_zero]
theorem g1_E (h : ε * β = 0) (A B : Matrix I I (PolynomialPowerSeries k⟦X⟧)) (θ δ : (I → PolynomialPowerSeries k⟦X⟧) → I → PolynomialPowerSeries k⟦X⟧) (h1 : ∀ z, θ z = (a0 (-1) β).compLeft I z - A *ᵥ z) (h2 : ∀ z, δ z = ε • aw.compLeft I z - B *ᵥ z) (z) :
    θ (δ z) - δ (θ z) - δ z = (A * B - B * A + B - B.map (a0 (-1) β) + ε • A.map aw) *ᵥ z := by
  have : ε • (a0 (-1) β).compLeft I (aw.compLeft I z) = ε • aw.compLeft I ((a0 (-1) β).compLeft I z) + ε • aw.compLeft I z := funext fun a => by
    show ε • a0 (-1) β (aw (z a)) = ε • aw (a0 (-1) β (z a)) + ε • aw (z a)
    rw [a0_aw_comm, smul_add, smul_smul, sub_neg_eq_add, mul_add, h, zero_add, mul_one]
  simp only [h1, h2, map_sub, map_smul, this, g1_d _ a0_mul₂, g1_d _ aw_mul, mulVec_sub, mulVec_smul, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec]
  module
variable (β κ) in
def g1L (f : PolynomialPowerSeries k⟦X⟧) : PolynomialPowerSeries k⟦X⟧ := D0 (-1) β f + κ • f
variable (β κ) in
def g1P : PolynomialPowerSeries k⟦X⟧ → PolynomialPowerSeries k⟦X⟧ := P.mu fun i j => if j * β - i + κ = 0 then 1 else 0
theorem g1_z {i j : ℕ} (o : j * β - i + κ ≠ 0) (m : ℕ) (h : ∀ n, cf i n j ((g1L β κ)^[m] f) = 0) (n) : cf i n j f = 0 := by
  induction m generalizing f n with
  | zero => exact h n
  | succ m ih =>
    obtain ⟨d, hd⟩ := exists_bound_cf_eq_zero f (j + 1)
    refine Nat.decreasingInduction' (P := fun n => cf i n j f = 0) (n := n + d) (fun n _ _ z => ?_) le_self_add (hd _ le_add_self i j j.lt_succ_self)
    have := ih h n
    rw [g1L, polynomialPowerSeries_coeff_add, cf_D0_eq_weight_mul_add, polynomialPowerSeries_coeff_smul, z] at this
    exact (mul_eq_zero.1 (by linear_combination this)).resolve_left o
theorem g1_L (h : D0 (-1) β e = τ • e) : g1L β κ (f * e) = g1L β (κ + τ) f * e := by
  simp only [g1L, D0_mul, h, Algebra.smul_def, map_add]; ring
variable [CharZero k]
theorem g1_P (h : D0 (-1) β e = τ • e) : g1P β κ (f * e) = g1P β (κ + τ) f * e := polynomialPowerSeries_coeff_ext fun i n j => by
  rw [g1P, cf_mu_eq_mul]
  simp only [polynomialPowerSeries_coeff_mul, Finset.mul_sum, g1P, cf_mu_eq_mul]
  refine Finset.sum_congr rfl fun u o => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w o' => ?_
  obtain z | z := eq_or_ne (cf w.2 v.2 u.2 e) 0
  · simp [z]
  rw [← (weight_eq_of_D0_eigenvector (β := β) (c := τ) (fun i m => by rw [h, polynomialPowerSeries_coeff_smul]) z).1, ← Finset.HasAntidiagonal.mem_antidiagonal.1 o, ← Finset.HasAntidiagonal.mem_antidiagonal.1 o', mul_assoc]
  congr 3
  push_cast; ring
variable [IsAlgClosed k]
theorem exists_isUnit_graded_eigenframe [DecidableEq I] (gb : ExistsEigenbasis) (A : Matrix I I (PolynomialPowerSeries k⟦X⟧)) (h : ∀ a b i n, cf i (n + 1) 0 (A a b) = 0) : ∃ (μ : I → k) (g : Matrix I I (PolynomialPowerSeries k⟦X⟧)), IsUnit g ∧ ∀ a b, D0 (-1) β (g a b) - (A * g) a b = μ b • g a b := by
  let e := Fintype.equivFin I
  obtain ⟨μ, g, u, o, -⟩ := gb k (-1) β _ (by simp) (-A.submatrix e.symm e.symm) fun a b i n => by simp [h]
  refine ⟨μ ∘ e, g.submatrix e e, u.map (reindexAlgEquiv k _ e.symm), fun a b => ?_⟩
  have := congrFun₂ o (e a) (e b)
  simp only [Tm, mul_apply, ← e.sum_comp, Matrix.add_apply, of_apply, Matrix.neg_apply, submatrix_apply, e.symm_apply_apply, neg_mul, Matrix.zero_apply, Pi.zero_apply, Function.comp] at this ⊢
  linear_combination (norm := module) this
theorem g1_st (st : ST) (μ : I → k) {ρ : I → PolynomialPowerSeries k⟦X⟧} (r0 : ρ ≠ 0) (h : ∀ y, ρ ⬝ᵥ y = 0 → ρ ⬝ᵥ (fun b => D0 (-1) β (y b) + μ b • y b) = 0) : ∃ (s : ℕ) (ν : Fin s → k) (p : Matrix I (Fin s) (PolynomialPowerSeries k⟦X⟧)) (y : PolynomialPowerSeries k⟦X⟧) (q : I → _) (ω : k),
    ρ = y • q ∧ (∀ b, D0 (-1) β (q b) = (μ b - ω) • q b) ∧ (∀ a c, D0 (-1) β (p a c) = (ν c - μ a) • p a c) ∧ ∀ x, ρ ⬝ᵥ x = 0 ↔ ∃ z, p *ᵥ z = x := by
  let e := Fintype.equivFin I
  have d : ∀ x, (ρ ∘ e.symm) ⬝ᵥ x = ρ ⬝ᵥ (x ∘ e) := fun x => comp_equiv_symm_dotProduct ..
  obtain ⟨S, hS⟩ : ∃ S : Submodule (PolynomialPowerSeries k⟦X⟧) _, ∀ x, x ∈ S ↔ (ρ ∘ e.symm) ⬝ᵥ x = 0 := ⟨LinearMap.ker (dotProductBilin (PolynomialPowerSeries k⟦X⟧) (PolynomialPowerSeries k⟦X⟧) (ρ ∘ e.symm)), fun _ => .rfl⟩
  obtain ⟨s, t, N, ν, ω, p, q, p1, q1, -, p2, q2, q3, q4, -⟩ := st k (-1) β _ (by simp) (μ ∘ e.symm) S fun x => ⟨fun f f0 o => by simpa [hS, f0] using o, fun o => by
    rw [hS, d] at o ⊢
    simpa [Function.comp_def] using h _ o⟩
  obtain ⟨y, hy⟩ := q4 (ρ ∘ e.symm) (funext fun c => (hS _).1 (p2.ge ⟨Pi.single c 1, mulVec_single_one p c⟩))
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (show ρ ∘ e.symm ≠ 0 from fun o => r0 (funext fun a => by simpa using congrFun o (e a)))
  have pr : ∀ i x, (ρ ∘ e.symm) b * (q *ᵥ x) i = q i b * (ρ ∘ e.symm) ⬝ᵥ x := fun i x => by
    have := congrFun (q2.le ((hS ((ρ ∘ e.symm) b • x - Pi.single b ((ρ ∘ e.symm) ⬝ᵥ x))).2 (by rw [dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, sub_self]))) i
    rw [mulVecLin_apply, mulVec_sub, mulVec_smul] at this
    exact sub_eq_zero.1 ((congrArg _ (dotProduct_single ..).symm).trans this)
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, y i * q i b ≠ 0 from (congrFun hy b).symm.trans_ne hb)
  obtain ⟨x, hx⟩ := q3 (Pi.single i (X ^ N * 1)) fun a => by
    by_cases o : a = i
    · rw [o, Pi.single_eq_same]; exact (hasOrderAtLeast_X_pow_mul (n := 0)).2
    · rw [Pi.single_eq_of_ne o]; exact fun _ _ _ _ => polynomialPowerSeries_coeff_zero
  have z : ∀ j ≠ i, ∀ a, q j a = 0 := fun j o a => by
    have u := pr i x
    have v := pr j x
    rw [hx, Pi.single_eq_same] at u
    rw [hx, Pi.single_eq_of_ne o, mul_zero, eq_comm, mul_eq_zero_iff_right (right_ne_zero_of_mul (u ▸ mul_ne_zero hb (by simp [X_ne_zero])))] at v
    simpa only [v, zero_mul, mulVec_single_one, col_apply, mul_eq_zero_iff_left hb] using pr j (Pi.single a 1)
  refine ⟨s, ν, p.submatrix e id, y i, q i ∘ e, ω i, funext fun a => ?_, fun a => ?_, fun a c => ?_, fun x => ?_⟩
  · simpa using (congrFun hy (e a)).trans (show ∑ j, y j * q j (e a) = _ from Finset.sum_eq_single i (fun j _ o => mul_eq_zero_of_right _ (z j o _)) (by simp))
  · have := congrFun₂ (Tm_eq_zero_of_isWeightZeroMatrix q1) i (e a)
    simp only [Tm_apply₂, a0_eq_D0, Function.comp, e.symm_apply_apply, Matrix.zero_apply] at this ⊢
    linear_combination (norm := module) this
  · have := congrFun₂ (Tm_eq_zero_of_isWeightZeroMatrix p1) (e a) c
    simp only [Tm_apply₂, a0_eq_D0, Function.comp, e.symm_apply_apply, Matrix.zero_apply, submatrix_apply, id] at this ⊢
    linear_combination (norm := module) this
  rw [← comp_equiv_dotProduct_comp_equiv _ _ e.symm, ← hS, p2]
  exact exists_congr fun z => ⟨fun o => funext fun a => (congrFun o (e a)).trans (congrArg x (e.symm_apply_apply a)), fun o => funext (e.surjective.forall.2 fun a => (congrFun o a).trans (congrArg x (e.symm_apply_apply a)).symm)⟩
end ProPGrothendieck.SO.F

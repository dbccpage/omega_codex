import Gln.ArtinConjecture.AllFields.EveryField.Operators.StraightCycle.ThetaBounds
import Gln.ArtinConjecture.AllFields.EveryField.Operators.StraightCycle.WeylChambers
noncomputable section
open MeasureTheory Function Matrix Filter Topology NumberField
namespace ArtinAllFields.EF.Op.StraightCycle
open ArtinSoluble.L.Op ArtinSoluble.L.Op.Th
open ArtinSoluble.Z.K (herm gauss)
variable {k J X Y D L : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J] [Nonempty J] [Fintype X] [DecidableEq X] [TopologicalSpace Y]
  [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L] {σ : k →+* ℂ} {ϕ : (J → k) → ℂ} {P R : MvPolynomial J ℂ} (o : J ≃ X)

variable (σ ϕ P R) in
def tm (H : Matrix J J ℂ) (A : X → Matrix J J ℂ) (l : J → k) : ℂ :=
  ϕ l * (P.eval (H *ᵥ star (σ ∘ l)) * (R.eval (star (σ ∘ l)) * (of fun j => A (o j) *ᵥ star (σ ∘ l)).det)) * Complex.exp (-herm H (σ ∘ l) (σ ∘ l))

theorem gauss_eq (H : X → Matrix J J ℂ) : gauss (fun j => H (o j)) (frac σ ϕ P R) = ∫ t, ∑' l, tm σ ϕ P R o (mix t H) H l ∂orth X := by
  rw [gauss, orth_eq, ← (measurePreserving_piCongrLeft (fun _ => volume.restrict (Set.Ioi (0 : ℝ))) o).symm.integral_comp']
  refine congrArg (integral _) (funext fun t => ?_)
  simp only [gaussAt_frac, mix, ← o.sum_comp]; rfl

theorem gauss_perm (H : J → Matrix J J ℂ) (π : Equiv.Perm J) : gauss (fun j => H (π j)) (frac σ ϕ P R) = π.sign • gauss H (frac σ ϕ P R) := by
  rw [gauss_eq π, show gauss H _ = _ from gauss_eq (.refl J) H, Units.smul_def, zsmul_eq_mul, ← integral_const_mul]
  refine congrArg (integral _) (funext fun t => (tsum_congr fun l => ?_).trans tsum_mul_left)
  simp only [tm, Equiv.refl_apply, show (of fun j => H (π j) *ᵥ star (σ ∘ l)).det = _ from det_permute π (of fun j => H j *ᵥ star (σ ∘ l))]
  ring

theorem thetaTerm_eq_zero {H A} {x : X} (h : A x = 0) : tm σ ϕ P R o H A = fun _ => 0 := funext fun l => by
  rw [tm, det_eq_zero_of_row_eq_zero (o.symm x)] <;> simp [h]

theorem thetaTerm_sum_smul_eq_det_mul (H) (A : X → Matrix J J ℂ) (C : Matrix X X ℂ) (l) : tm σ ϕ P R o H (fun x => ∑ y, C x y • A y) l = C.det * tm σ ϕ P R o H A l := by
  have this (z) : (of fun j => (∑ y, C (o j) y • A y) *ᵥ z) = C.submatrix o o * of fun j => A (o j) *ᵥ z := by
    ext; simp [sum_mulVec, smul_mulVec, Matrix.mul_apply, ← o.sum_comp]
  simp only [tm, this, det_mul, det_submatrix_equiv_self]; ring

theorem tm_eq_prod_mul_tm_of_differences {n} (π : X ≃ Fin n) (v : ℕ → Matrix J J ℂ) (c : X → ℂ) {A : X → Matrix J J ℂ} (v0 : v n = 0) (h : ∀ x, v (π x) - v (π x + 1) = c x • A x) (H l) :
    tm σ ϕ P R o H (fun x => v (π x)) l = (∏ x, c x) * tm σ ϕ P R o H A l := by
  rw [show ∏ x, c x = ((low π ℂ)ᵀ * diagonal c).det by simp [det_low], ← thetaTerm_sum_smul_eq_det_mul]
  congr 1; funext x
  simp only [mul_diagonal, mul_smul, ← h]
  have := Finset.sum_range_sub' (fun i => v (max (π x) i)) n
  rw [max_eq_right (π x).2.le, v0, sub_zero, Nat.max_zero, Finset.sum_range, ← π.sum_comp] at this
  refine this.symm.trans (Finset.sum_congr rfl fun y _ => ?_)
  by_cases k : π x ≤ π y
  · rw [max_eq_right (by omega), max_eq_right (by omega)]; simp [low, k]
  · rw [max_eq_left (by omega), max_eq_left (by omega)]; simp [low, k]

theorem tm_mix_eq_sum_prod_mul_tm (o : J ≃ D ⊕ L) (H B) (w : D → J → ℝ) (Q : D → J → Matrix J J ℂ) (l) : tm σ ϕ P R o H (Sum.elim (fun d => mix (w d) (Q d)) B) l =
    ∑ f : D → J, (∏ d, (w d (f d) : ℂ)) * tm σ ϕ P R o H (Sum.elim (fun d => Q d (f d)) B) l := by
  obtain ⟨m, h⟩ : ∃ m : MultilinearMap ℂ (fun _ : D => J → ℂ) (MultilinearMap ℂ (fun _ : L => J → ℂ) ℂ),
      ∀ A z, (of fun j => Sum.elim A B (o j) *ᵥ z).det = m (A · *ᵥ z) (B · *ᵥ z) :=
    ⟨(detRowAlternating.toMultilinearMap.domDomCongr o).currySum, fun A z => congrArg det (funext fun j => congrFun (Sum.comp_elim (· *ᵥ z) A B) (o j))⟩
  simp only [tm, h, mix, sum_mulVec, smul_mulVec, m.map_sum, m.map_smul_univ, MultilinearMap.sum_apply, MultilinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem integral_thetaTerm (o : J ≃ D ⊕ L) {H} (h : ∀ A, Summable (tm σ ϕ P R o H A)) (B) {w : J → ℝ} (w0 : ∀ j, 0 ≤ w j) (Q : D → J → Matrix J J ℂ) :
    ∫ y, ∑' l, tm σ ϕ P R o H (Sum.elim (fun d => mix (fun j => if y d ≤ w j then 1 else 0) (Q d)) B) l ∂orth D =
      ∑' l, tm σ ϕ P R o H (Sum.elim (fun d => mix w (Q d)) B) l := by
  have e (w : D → J → ℝ) := (tsum_congr (tm_mix_eq_sum_prod_mul_tm o H B w Q)).trans (hasSum_sum fun f _ => (h _).hasSum.mul_left _).tsum_eq
  let χ (j) (u : ℝ) : ℂ := (if u ≤ w j then 1 else 0 : ℝ)
  have k (j) : Integrable (χ j) (volume.restrict (Set.Ioi 0)) ∧ ∫ u in Set.Ioi 0, χ j u = w j := by
    rw [show χ j = (Set.Iic (w j)).indicator fun _ => 1 by ext; simp [χ, Set.indicator_apply, apply_ite Complex.ofReal]]
    simp [integrable_indicator_iff, Set.Iic_inter_Ioi, w0]
  simp only [e]
  rw [integral_finsetSum]; swap; · exact fun f _ => (Integrable.fintype_prod fun d => (k (f d)).1).mul_const _
  exact Finset.sum_congr rfl fun f _ => (integral_mul_const _ _).trans (congrArg (· * _)
    ((integral_fintype_prod_eq_prod fun d => χ (f d)).trans (Finset.prod_congr rfl fun d _ => (k _).2)))

variable (hk : Module.finrank ℚ k = 2) (hσ : ¬ ComplexEmbedding.IsReal σ)
include hk hσ

theorem dominated_thetaTerm {U : D → Submodule k (J → k)} {H : Y → D → Matrix J J ℂ} {A : Y → X → Matrix J J ℂ} (cH : ∀ x, Continuous (H · x)) (cA : ∀ x, Continuous (A · x))
    (hH : ∀ x y, IsForm σ (U x) (H y x)) (hU : iInf U = ⊥) (hϕ : IsThetaAdmissible 1 (Set.range U) ϕ) : Dom fun y t => tm σ ϕ P R o (mix t (H y)) (A y) := by
  have row {M : Y → Matrix J J ℂ} (c : Continuous M) (j) : IsContinuousCoeffPolynomial (X := D) fun y _ z => (M y *ᵥ star z) j := .sum fun i => (IsContinuousCoeffPolynomial.c (c.matrix_elem j i)).mul (.bar i)
  refine IsContinuousCoeffPolynomial.dom hk hσ cH hH hU hϕ (F := fun y t z => P.eval (mix t (H y) *ᵥ star z) * (R.eval (star z) * (of fun j => A y (o j) *ᵥ star z).det))
    (.mul (.eval (fun j => ?_) P) (.mul (.eval .bar R) ?_))
  · simp only [mix, sum_mulVec, smul_mulVec, Finset.sum_apply]; exact .sum fun i => (IsContinuousCoeffPolynomial.t i).mul (row (cH i) _)
  · simp only [det_apply', of_apply]; exact .sum fun _ => (IsContinuousCoeffPolynomial.c continuous_const).mul (.prod fun _ => row (cA _) _)

theorem summable_thetaTerm₂ {H} (hH : IsForm σ ⊥ H) (hϕ : IsThetaAdmissible 1 {(⊥ : Submodule k _)} ϕ) (A) : Summable (tm σ ϕ P R o H A) := by
  simpa [mix] using (dominated_thetaTerm o hk hσ (Y := Unit) (D := Unit) (ϕ := ϕ) (P := P) (R := R) (A := fun _ => A) (H := fun _ _ => H) (fun _ => continuous_const) (fun _ => continuous_const)
    (fun _ _ => hH) iInf_const (by rwa [Set.range_const])).sum () 1 fun _ => one_pos

end ArtinAllFields.EF.Op.StraightCycle

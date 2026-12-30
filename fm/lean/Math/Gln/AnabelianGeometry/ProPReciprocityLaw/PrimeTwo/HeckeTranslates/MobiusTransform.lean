import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.TaylorSums
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Homomorphisms
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke.Mobius
open Filter Topology Matrix ProP.Family ProP.Family.Varieties
open ProP.Count (Mat)
open Motives.Subvarieties (periods_eq riemannForm_mul_self)

variable {g : ℕ} {Ω : Mat g ℂ} (ι : ℂ ≃+* ℂ_[2])

variable (g) in
def leftBlock : Matrix (Fin g) (Fin (g + g)) ℂ := of fun i => Fin.append (Pi.single i 1) 0

theorem periods_add (X Y : Mat g ℂ) : periods (X + Y) = periods X + Y * leftBlock g := by
  ext i j
  cases j using Fin.addCases <;> simp [periods, leftBlock, mul_apply, Pi.single_apply, -Fin.natAdd_eq_addNat]

theorem exists_eq_add (Ω : Mat g ℂ) (N : Matrix (Fin g) (Fin (g + g)) ℂ) :
    ∃ X Y : Mat g ℂ, N = X * leftBlock g + Y * periods Ω := by
  refine ⟨N.submatrix id (Fin.castAdd g) - N.submatrix id (Fin.natAdd g) * Ω, N.submatrix id (Fin.natAdd g), ?_⟩
  ext i j
  cases j using Fin.addCases <;> simp [periods, leftBlock, mul_apply, Pi.single_apply, -Fin.natAdd_eq_addNat]

theorem isSymm_iff (X : Mat g ℂ) : X.IsSymm ↔ periods X * riemannForm ℂ g * (periods X)ᵀ = 0 := by
  simp [periods_eq, riemannForm, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows,
    neg_add_eq_zero, Matrix.IsSymm]

theorem isSymm_of_periods_mul {X Y B : Mat g ℂ} {R : Mat (g + g) ℂ}
    (hR : Rᵀ * riemannForm ℂ g * R = riemannForm ℂ g) (h : periods Y = B * periods X * R) (hX : X.IsSymm) :
    Y.IsSymm := by
  have inv : rosati R * R = 1 := by
    simpa [rosati, Matrix.mul_assoc, riemannForm_mul_self] using congr(-(riemannForm ℂ g * $hR))
  have : R * riemannForm ℂ g * Rᵀ = riemannForm ℂ g := by
    simpa [rosati, Matrix.mul_assoc, riemannForm_mul_self] using congr($(mul_eq_one_comm.1 inv) * riemannForm ℂ g)
  rw [isSymm_iff, ← this] at hX
  simpa [isSymm_iff, h, Matrix.mul_assoc] using congr(B * $hX * Bᵀ)

theorem eventually_isPeriodMatrix (h : IsPeriodMatrix Ω) {P : ℂ → Mat g ℂ} (hP : ContinuousAt P 0) (h0 : P 0 = 0)
    (symm : ∀ᶠ z in 𝓝 0, (P z).IsSymm) : ∀ᶠ z in 𝓝 0, IsPeriodMatrix (Ω + P z) := by
  have : Tendsto (fun z => (Ω + P z).map Complex.im) (𝓝 0) (𝓝 (Ω.map Complex.im)) :=
    ((continuous_id.matrix_map Complex.continuous_im).tendsto Ω).comp (by simpa [h0] using hP.tendsto.const_add Ω)
  filter_upwards [symm, this.eventually (Forms.Siegel.Theta.isPositive_of_posDef h.2).eventually] with z s pos
  exact ⟨h.1.add s, .of_dotProduct_mulVec_pos ((h.1.add s).map Complex.im) pos⟩

theorem eventually_isPeriodMatrix_line (h : IsPeriodMatrix Ω) {S : Mat g ℂ} (hS : S.IsSymm) :
    ∀ᶠ z : ℂ in 𝓝 0, IsPeriodMatrix (Ω + z • S) :=
  eventually_isPeriodMatrix h (by fun_prop) (zero_smul ..) (.of_forall hS.smul)

theorem eventually_isBoundedGerm (A B : Mat g ℂ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ε in 𝓝 0, ∀ S : Mat g ℂ,
    (∀ i j, ‖ι (S i j)‖ ≤ ε) → ∀ i j, IsBoundedGerm ι δ fun z => (z • (A * S * B)) i j := by
  have : ∀ᶠ ε in 𝓝 0, ∀ i k l j, 2 * (‖ι (A i k)‖ * ε * ‖ι (B l j)‖) ≤ δ := by
    simp only [eventually_all]
    exact fun _ _ _ _ => (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_le_const hδ
  filter_upwards [this] with ε h S hS i j
  simp only [Matrix.smul_apply, mul_apply, Finset.sum_mul, smul_eq_mul, Finset.mul_sum]
  refine .sum _ hδ.le fun l => .sum _ hδ.le fun k => .linear ?_
  simp only [map_mul, norm_mul]
  grw [hS, h]

theorem eventually_exists_path (hΩ : Ω.IsSymm) {R : Mat (g + g) ℂ} {A : Mat g ℂ}
    (hR : Rᵀ * riemannForm ℂ g * R = riemannForm ℂ g) (hA : periods Ω * R = A * periods Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝 0, ∀ S : Mat g ℂ, S.IsSymm → (∀ i j, ‖ι (S i j)‖ ≤ ε) → ∃ P : ℂ → Mat g ℂ, P 0 = 0 ∧
      (∀ i j, IsBoundedGerm ι δ (P · i j)) ∧ ∀ᶠ z in 𝓝 0, (P z).IsSymm ∧
        ∃ B : Mat g ℂ, periods (Ω + z • S) * R = B * periods (Ω + P z) := by
  obtain ⟨A', hA'⟩ : ∃ A', A * A' = 1 := by
    have inv : R * rosati R = 1 := mul_eq_one_comm.1 <| by
      simpa [rosati, Matrix.mul_assoc, riemannForm_mul_self] using congr(-(riemannForm ℂ g * $hR))
    have : A * (periods Ω * rosati R) = periods Ω := by
      rw [← Matrix.mul_assoc, ← hA, Matrix.mul_assoc, inv, Matrix.mul_one]
    refine ⟨(periods Ω * rosati R).submatrix id (Fin.natAdd g), Matrix.ext fun i j => ?_⟩
    exact (congrFun₂ this i (j.natAdd g)).trans (by simp [periods, one_eq_pi_single, -Fin.natAdd_eq_addNat])
  obtain ⟨X, Y, hXY⟩ := exists_eq_add Ω (leftBlock g * R)
  filter_upwards [eventually_isBoundedGerm ι A' X hδ, eventually_isBoundedGerm ι A' Y one_pos]
    with ε hX hY S symm hS
  let K (z : ℂ) := 1 + z • (A' * S * Y)
  have hK := IsBoundedGerm.matrix_inv (ι := ι) (A := K) (fun i j => .add
    (.const (by by_cases h : i = j <;> simp [one_apply, h])) (hY S hS i j)) (by simp [K])
  refine ⟨fun z => (K z)⁻¹ * (z • (A' * S * X)), by simp, fun i j =>
    .sum Finset.univ hδ.le fun k => ((hK i k).mul (hX S hS k j)).mono (by simp), ?_⟩
  filter_upwards [ContinuousAt.eventually_ne (g := fun z => (K z).det) (x := 0) (y := 0) (by fun_prop)
    (by simp [K])] with z hz
  have e : periods (Ω + z • S) * R = A * (K z * periods (Ω + (K z)⁻¹ * (z • (A' * S * X)))) := by
    rw [periods_add, periods_add, Matrix.mul_add (K z), ← Matrix.mul_assoc (K z),
      mul_nonsing_inv_cancel_left _ _ hz.isUnit, Matrix.add_mul, hA, Matrix.mul_assoc (z • S), hXY]
    simp only [K, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hA',
      Matrix.one_mul]
    module
  refine ⟨?_, _, e.trans (Matrix.mul_assoc ..).symm⟩
  rw [← add_sub_cancel_left Ω ((K z)⁻¹ * _)]
  refine .sub (isSymm_of_periods_mul (B := (K z)⁻¹ * A') hR ?_ (hΩ.add (symm.smul z))) hΩ
  rw [Matrix.mul_assoc _ _ R, e, Matrix.mul_assoc _ A', ← Matrix.mul_assoc A' A, mul_eq_one_comm.1 hA',
    Matrix.one_mul, nonsing_inv_mul_cancel_left _ _ hz.isUnit]

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke.Mobius

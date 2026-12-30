import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.FourierTransform.Modulation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

variable {k : Type} [Field k] [NumberField k]

theorem ft_Ph_eq_ite_Itg [AdeleTopologyProperties k] {n : ℕ} (hb : AdeleComponentProperties k) (hadd : ∀ x y : Ad k, psi (x + y) = psi x * psi y)
    (h0 : psi (0 : Ad k) = 1) (c : ℝ)
    (hc : ∀ (D M : (Ad k)ˣ) (e y : Fin (n * n) → Ad k) (f : (Fin (n * n) → EE k) → ℂ), IsDif D →
      pinf M.val = 1 → (∀ i, pinf (e i) = 0) → Continuous f → HasCompactSupport f →
      ft (fun x => if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) then f (pinf ∘ x) else 0) y =
        if ∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * y i) then
          c * Real.exp (((n * n : ℕ) : ℝ) * ln M) * conj (psi (e ⬝ᵥ y)) * ∫ x, conj (ee (x ⬝ᵥ (pinf ∘ y))) * f x else 0)
    (D N a : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℝ) (y : Fin (n * n) → Ad k) (hD : IsDif D) (hN : IsModulus₂ Set.univ N)
    (bcont : Continuous b) (bCs : HasCompactSupport (fun x => (b x : ℂ))) :
    ft (AdelicMatrixTestFunction N a b) y = if ∀ i, IsIntegralAdele₂ ((N * D⁻¹).val * (y i + a.val * GeneralLinearForms.MatrixZetaIntegrals.vec 1 i)) then
      Real.exp (n * n * ln N) * conj (psi (fn (y ⬝ᵥ GeneralLinearForms.MatrixZetaIntegrals.vec 1))) *
        ((c : ℂ) * ∫ x, conj (ee (x ⬝ᵥ (pinf ∘ y))) • (b x : ℂ)) else 0 := by
  set v1 : Fin (n * n) → Ad k := GeneralLinearForms.MatrixZetaIntegrals.vec 1 with hv1_def
  set e : Fin (n * n) → Ad k := fun i => fn (v1 i) with he_def
  set w : Fin (n * n) → Ad k := fn a.val • v1 with hw_def
  set c0 : ℂ := conj (psi (-(fn a.val * (v1 ⬝ᵥ v1)))) with hc0_def
  set G : (Fin (n * n) → Ad k) → ℂ := fun x => if ∀ i, IsIntegralAdele₂ ((N⁻¹).val * (x i - e i)) then (b (pinf ∘ x) : ℂ) else 0
    with hG_def
  have he : ∀ i, pinf (e i) = 0 := fun i => pinf_fn_eq_zero hb _
  have hPh' : AdelicMatrixTestFunction N a b = fun x => c0 * G x * conj (psi (x ⬝ᵥ w)) := by
    funext x
    have hcond : (∀ i, IsIntegralAdele₂ ((N⁻¹).val * (x i - v1 i))) ↔ (∀ i, IsIntegralAdele₂ ((N⁻¹).val * (x i - e i))) :=
      forall_congr' (fun i => integralAdele_congr (fun v => by simp [he_def, map_mul, map_sub, component_finitePart hb]))
    simp only [AdelicMatrixTestFunction, hG_def]
    by_cases h1 : ∀ i, IsIntegralAdele₂ ((N⁻¹).val * (x i - v1 i))
    · rw [if_pos h1, if_pos (hcond.mp h1)]
      have : psi (fn a.val * ((x - v1) ⬝ᵥ v1)) =
          psi (x ⬝ᵥ w) * psi (-(fn a.val * (v1 ⬝ᵥ v1))) := by
        rw [← hadd]; congr 1; rw [hw_def, dotProduct_smul, sub_dotProduct, smul_eq_mul]; ring
      rw [this, map_mul, hc0_def]; ring
    · rw [if_neg h1, if_neg (fun h2 => h1 (hcond.mpr h2))]; simp
  have hG : ft G (y + w) = if ∀ i, IsIntegralAdele₂ ((N * D⁻¹).val * (y + w) i) then
      c * Real.exp (((n * n : ℕ) : ℝ) * ln N) * conj (psi (e ⬝ᵥ (y + w))) *
        ∫ x, conj (ee (x ⬝ᵥ (pinf ∘ (y + w)))) * (b x : ℂ) else 0 :=
    hc D N e (y + w) (fun u => (b u : ℂ)) hD hN.1 he (Complex.continuous_ofReal.comp bcont) bCs
  rw [hPh', ft_modulation_eq_shift hadd c0 G w y, hG]
  have hpw : pinf ∘ (y + w) = pinf ∘ y := by
    funext i; simp [hw_def, map_add, map_mul, pinf_fn_eq_zero hb]
  have hcond2 : (∀ i, IsIntegralAdele₂ ((N * D⁻¹).val * (y + w) i)) ↔
      ∀ i, IsIntegralAdele₂ ((N * D⁻¹).val * (y i + a.val * v1 i)) :=
    forall_congr' (fun i => integralAdele_congr (fun v => by simp [hw_def, map_mul, map_add, component_finitePart hb]))
  have hph : c0 * conj (psi (e ⬝ᵥ (y + w))) = conj (psi (fn (y ⬝ᵥ v1))) := by
    have h1 : e ⬝ᵥ y = fn (y ⬝ᵥ v1) := by rw [he_def, fn_dot hb, dotProduct_comm]
    have h2 : e ⬝ᵥ w = fn a.val * (v1 ⬝ᵥ v1) := by
      rw [hw_def, dotProduct_smul, smul_eq_mul, he_def, fn_dot hb, fn_mul hb]
    rw [dotProduct_add, hadd, map_mul, h1, h2]
    have h3 : c0 * conj (psi (fn a.val * (v1 ⬝ᵥ v1))) = 1 := by
      rw [hc0_def, ← map_mul, ← hadd, neg_add_cancel, h0, map_one]
    linear_combination conj (psi (fn (y ⬝ᵥ v1))) * h3
  rw [hpw]
  by_cases hy : ∀ i, IsIntegralAdele₂ ((N * D⁻¹).val * (y + w) i)
  · rw [if_pos hy, if_pos (hcond2.mp hy)]
    simp only [smul_eq_mul, Nat.cast_mul]
    linear_combination ((c : ℂ) * (Real.exp (n * n * ln N) : ℂ) *
      ∫ x, conj (ee (x ⬝ᵥ (pinf ∘ y))) * (b x : ℂ)) * hph
  · rw [if_neg hy, if_neg (fun h => hy (hcond2.mpr h)), mul_zero]

end GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform

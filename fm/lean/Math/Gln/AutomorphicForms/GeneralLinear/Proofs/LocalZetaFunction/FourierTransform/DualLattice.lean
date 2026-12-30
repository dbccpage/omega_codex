import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.IdelesAndIndices
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.BallIndicators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def ce (P : Finset (Pl k)) (x₀ : ∀ u : Pl k, Mx n (u.adicCompletion k)) (i : Fin (n * n)) : Ad k :=
  ∑ u ∈ P, ev u (x₀ u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

theorem mv_symm (u : Pl k) (x : Fin (n * n) → Ad k) (i : Fin (n * n)) : mv u x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 = pv u (x i) := by
  show pv u (x (finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2))) = _
  rw [Prod.mk.eta, Equiv.apply_symm_apply]

theorem loc_iff (u : Pl k) (t : u.adicCompletion k) (ht : t ≠ 0) (x₀ : Mx n (u.adicCompletion k)) (x : Fin (n * n) → Ad k) :
    (∀ i, ‖t⁻¹ * (pv u (x i) - x₀ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)‖ ≤ 1) ↔ ‖mv u x - x₀‖ ≤ ‖t‖ := by
  have h1 : ‖mv u x - x₀‖ ≤ ‖t‖ ↔ ∀ a b, ‖mv u x a b - x₀ a b‖ ≤ ‖t‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    refine forall_congr' fun a => ?_
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    rfl
  rw [h1, ← forall_finProdFinEquiv_symm_iff (fun a b => ‖mv u x a b - x₀ a b‖ ≤ ‖t‖)]
  refine forall_congr' fun i => ?_
  rw [mv_symm, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ht), mul_one]

theorem cut_iff (hb : AdeleComponentProperties k) (P : Finset (Pl k)) (t : ∀ u : Pl k, u.adicCompletion k) (x₀ : ∀ u : Pl k, Mx n (u.adicCompletion k)) (ht : ∀ u ∈ P, t u ≠ 0)
    (M : (Ad k)ˣ) (hM1 : ∀ u ∈ P, pv u M.val = t u) (hM2 : ∀ u ∉ P, pv u M.val = 1) (x : Fin (n * n) → Ad k) :
    (∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - ce P x₀ i))) ↔ (∀ u ∉ P, ∀ i, ‖pv u (x i)‖ ≤ 1) ∧ ∀ u ∈ P, ‖mv u x - x₀ u‖ ≤ ‖t u‖ := by
  have key : ∀ u i, pv u ((M⁻¹).val * (x i - ce P x₀ i)) = if u ∈ P then (t u)⁻¹ * (pv u (x i) - x₀ u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) else pv u (x i) := by
    intro u i
    rw [map_mul, map_sub, localComponent_units_inv, ce, pv_sum_ev_eq_ite hb P (fun u => x₀ u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)]
    by_cases h : u ∈ P
    · rw [if_pos h, if_pos h, hM1 u h]
    · rw [if_neg h, if_neg h, hM2 u h]; simp
  simp only [IsIntegralAdele₂, key]
  constructor
  · intro h
    refine ⟨fun u hu i => by simpa [hu] using h i u, fun u hu => (loc_iff u (t u) (ht u hu) (x₀ u) x).1 fun i => by simpa [hu] using h i u⟩
  · rintro ⟨h1, h2⟩ i u
    by_cases hu : u ∈ P
    · rw [if_pos hu]; exact (loc_iff u (t u) (ht u hu) (x₀ u) x).2 (h2 u hu) i
    · rw [if_neg hu]; exact h1 u hu i

theorem SB_Bl_eq_ite (hb : AdeleComponentProperties k) (P : Finset (Pl k)) (t : ∀ u : Pl k, u.adicCompletion k) (x₀ : ∀ u : Pl k, Mx n (u.adicCompletion k)) (ht : ∀ u ∈ P, t u ≠ 0)
    (M : (Ad k)ˣ) (hM1 : ∀ u ∈ P, pv u M.val = t u) (hM2 : ∀ u ∉ P, pv u M.val = 1) (f : (Fin (n * n) → EE k) → ℂ) :
    AdelicProductTestFunction P (fun u => BallIndicator u (t u) (x₀ u)) f = fun x => if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - ce P x₀ i)) then f (pinf ∘ x) else 0 := by
  funext x
  have h := cut_iff hb P t x₀ ht M hM1 hM2 x
  simp only [AdelicProductTestFunction, BallIndicator]
  rw [Finset.prod_ite_zero]
  by_cases h1 : ∀ u ∉ P, ∀ i, ‖pv u (x i)‖ ≤ 1
  · by_cases h2 : ∀ u ∈ P, ‖mv u x - x₀ u‖ ≤ ‖t u‖
    · rw [if_pos h1, if_pos h2, if_pos (h.2 ⟨h1, h2⟩)]; simp
    · rw [if_pos h1, if_neg h2, if_neg (fun h' => h2 (h.1 h').2), mul_zero]
  · rw [if_neg h1, if_neg (fun h' => h1 (h.1 h').1)]

theorem dual_iff (P : Finset (Pl k)) (t : ∀ u : Pl k, u.adicCompletion k)
    (M D d : (Ad k)ˣ) (hM1 : ∀ u ∈ P, pv u M.val = t u) (hM2 : ∀ u ∉ P, pv u M.val = 1) (hd : ∀ u ∉ P, pv u d.val = pv u D.val) (y : Fin (n * n) → Ad k) :
    (∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * y i)) ↔ (∀ u ∉ P, ∀ i, ‖pv u ((d⁻¹).val * y i)‖ ≤ 1) ∧ ∀ u ∈ P, ∀ a b, ‖t u * mv u y a b‖ ≤ ‖pv u D.val‖ := by
  have hP : ∀ u ∈ P, (∀ i, ‖pv u ((M * D⁻¹).val * y i)‖ ≤ 1) ↔ ∀ a b, ‖t u * mv u y a b‖ ≤ ‖pv u D.val‖ := by
    intro u hu
    rw [← forall_finProdFinEquiv_symm_iff (fun a b => ‖t u * mv u y a b‖ ≤ ‖pv u D.val‖)]
    refine forall_congr' fun i => ?_
    rw [mv_symm, Units.val_mul, map_mul, map_mul, localComponent_units_inv, hM1 u hu, mul_right_comm, norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.2 (idele_component_ne_zero_fourier D u)), one_mul]
  have hN : ∀ u ∉ P, ∀ i, pv u ((M * D⁻¹).val * y i) = pv u ((d⁻¹).val * y i) := by
    intro u hu i
    rw [Units.val_mul, map_mul, map_mul, map_mul, localComponent_units_inv, localComponent_units_inv, hM2 u hu, hd u hu, one_mul]
  constructor
  · intro h
    exact ⟨fun u hu i => by rw [← hN u hu i]; exact h i u, fun u hu => (hP u hu).1 fun i => h i u⟩
  · rintro ⟨h1, h2⟩ i u
    by_cases hu : u ∈ P
    · exact (hP u hu).2 (h2 u hu) i
    · rw [hN u hu i]; exact h1 u hu i

end GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff

import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k]

theorem exists_idele_with_components₂ (hb : AdeleComponentProperties k) (D₀ : (Ad k)ˣ) (P : Finset (Pl k)) (f : ∀ u : Pl k, u.adicCompletion k) (hf : ∀ u ∈ P, f u ≠ 0) :
    ∃ d : (Ad k)ˣ, pinf d.val = pinf D₀.val ∧ (∀ u ∈ P, pv u d.val = f u) ∧ ∀ u ∉ P, pv u d.val = pv u D₀.val := by
  have hP : ∀ᶠ u : Pl k in cofinite, u ∉ P := P.finite_toSet.compl_mem_cofinite
  obtain ⟨x, hx1, hx2⟩ := hb.ex (pinf D₀.val) (fun u => if u ∈ P then f u else pv u D₀.val) (by
    filter_upwards [hP, hb.ae D₀.val] with u h1 h2
    rw [if_neg h1]; exact h2)
  obtain ⟨x', hx1', hx2'⟩ := hb.ex (pinf (D₀⁻¹).val) (fun u => if u ∈ P then (f u)⁻¹ else pv u (D₀⁻¹).val) (by
    filter_upwards [hP, hb.ae (D₀⁻¹).val] with u h1 h2
    rw [if_neg h1]; exact h2)
  have e : x * x' = 1 := by
    refine hb.ext _ _ ?_ fun u => ?_
    · rw [map_mul, hx1, hx1', ← map_mul, Units.mul_inv]
    · rw [map_mul, hx2, hx2', map_one]
      by_cases h : u ∈ P
      · rw [if_pos h, if_pos h, mul_inv_cancel₀ (hf u h)]
      · rw [if_neg h, if_neg h, ← map_mul, Units.mul_inv, map_one]
  refine ⟨⟨x, x', e, by rw [mul_comm]; exact e⟩, hx1, fun u h => ?_, fun u h => ?_⟩
  · show pv u x = _
    rw [hx2, if_pos h]
  · show pv u x = _
    rw [hx2, if_neg h]

theorem localComponent_units_inv (d : (Ad k)ˣ) (u : Pl k) : pv u (d⁻¹).val = (pv u d.val)⁻¹ := by
  have h : pv u d.val * pv u (d⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  exact eq_inv_of_mul_eq_one_right h

theorem idele_component_ne_zero_fourier (d : (Ad k)ˣ) (u : Pl k) : pv u d.val ≠ 0 := by
  intro h0
  have h : pv u d.val * pv u (d⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [h0, zero_mul] at h
  exact zero_ne_one h

theorem archimedeanComponent_inv_eq_one (N : (Ad k)ˣ) (h : pinf N.val = 1) : pinf (N⁻¹).val = 1 := by
  have := congrArg pinf N.inv_mul
  rw [map_mul, h, mul_one, map_one] at this
  exact this

theorem pv_sum_ev_eq_ite (hb : AdeleComponentProperties k) (P : Finset (Pl k)) (z : ∀ u : Pl k, u.adicCompletion k) (w : Pl k) :
    pv w (∑ u ∈ P, ev u (z u)) = if w ∈ P then z w else 0 := by
  rw [map_sum]
  by_cases h : w ∈ P
  · rw [if_pos h, Finset.sum_eq_single w (fun u _ hu => (hb.ev u (z u)).2.2 w (Ne.symm hu)) (fun h' => absurd h h'), (hb.ev w (z w)).2.1]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun u hu => (hb.ev u (z u)).2.2 w (fun e => h (e ▸ hu))

theorem pinf_sum_ev_eq_zero (hb : AdeleComponentProperties k) (P : Finset (Pl k)) (z : ∀ u : Pl k, u.adicCompletion k) : pinf (∑ u ∈ P, ev u (z u)) = 0 := by
  rw [map_sum]; exact Finset.sum_eq_zero fun u _ => (hb.ev u (z u)).1

theorem dot_ev (hb : AdeleComponentProperties k) {m : ℕ} (P : Finset (Pl k)) (X : ∀ u : Pl k, Fin m → u.adicCompletion k) (y : Fin m → Ad k) :
    (fun i => ∑ u ∈ P, ev u (X u i)) ⬝ᵥ y = ∑ u ∈ P, ev u (∑ i, X u i * pv u (y i)) := by
  refine hb.ext _ _ ?_ fun w => ?_
  · rw [pinf_sum_ev_eq_zero hb, dotProduct, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul, pinf_sum_ev_eq_zero hb P (fun u => X u i), zero_mul]
  · rw [pv_sum_ev_eq_ite hb, dotProduct, map_sum]
    simp only [map_mul, pv_sum_ev_eq_ite hb P (fun u => X u _)]
    by_cases h : w ∈ P
    · simp [h]
    · simp [h]

theorem psi_sum (hψ : ∀ x y : Ad k, psi (x + y) = psi x * psi y) (h0 : psi (0 : Ad k) = 1) {ι : Type} (P : Finset ι) (a : ι → Ad k) :
    psi (∑ u ∈ P, a u) = ∏ u ∈ P, psi (a u) := by
  induction P using Finset.induction_on with
  | empty => simpa using h0
  | insert u s hu ih => rw [Finset.sum_insert hu, Finset.prod_insert hu, hψ, ih]

theorem sum_finProdFinEquiv_symm {R : Type} [AddCommMonoid R] {n : ℕ} (F : Fin n → Fin n → R) : ∑ i : Fin (n * n), F (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 = ∑ a, ∑ b, F a b := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin n × Fin n => F p.1 p.2)

theorem forall_finProdFinEquiv_symm_iff {n : ℕ} (Q : Fin n → Fin n → Prop) : (∀ i : Fin (n * n), Q (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) ↔ ∀ a b, Q a b := by
  constructor
  · intro h a b
    simpa using h (finProdFinEquiv (a, b))
  · intro h i; exact h _ _

end GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff

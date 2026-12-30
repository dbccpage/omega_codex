import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetEquation
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.CharacterMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.UnipotentInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

open GeneralLinearForms.Proofs₂.SupportCuttingStep
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def mg (u : Pl k) (y : G k n) : Mx n (u.adicCompletion k) := fun a b => (gv u y).val a b

theorem vec_apply_pair {R : Type} (x : Matrix (Fin n) (Fin n) R) (a b : Fin n) : MatrixZetaIntegrals.vec x (finProdFinEquiv (a, b)) = x a b := by
  have h : finProdFinEquiv.symm (finProdFinEquiv (a, b)) = (a, b) := Equiv.symm_apply_apply _ _
  show x (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1 (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2 = _
  rw [h]

theorem mv_vec (u : Pl k) (y : G k n) : mv u (MatrixZetaIntegrals.vec y.val) = mg u y := by
  funext a b
  show pv u (MatrixZetaIntegrals.vec y.val (finProdFinEquiv (a, b))) = _
  rw [vec_apply_pair]; rfl

theorem pinf_comp_vec_eq_vec_ginf (y : G k n) : pinf ∘ MatrixZetaIntegrals.vec y.val = MatrixZetaIntegrals.vec (glInfiniteComponent y).val := rfl

theorem inv_iff (u : Pl k) (y : G k n) : (∀ i, ‖pv u (MatrixZetaIntegrals.vec y.val i)‖ ≤ 1) ↔ MatrixZetaIntegrals.Inv (gv u y) := by
  constructor
  · intro h a b
    have := h (finProdFinEquiv (a, b))
    rw [vec_apply_pair] at this; exact this
  · intro h i; exact h _ _

theorem norm_matrix_le_iff {K : Type} [NormedField K] (x : Mx n K) (r : ℝ) (hr : 0 ≤ r) : ‖x‖ ≤ r ↔ ∀ a b, ‖x a b‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  exact forall_congr' fun a => pi_norm_le_iff_of_nonneg hr

theorem inv_bd {K : Type} [NormedField K] [IsUltrametricDist K] (g : GL (Fin n) K) (r : ℝ) (hr : r < 1) (h : ∀ a b, ‖(g.val - 1) a b‖ ≤ r) (a b) : ‖g⁻¹.val a b‖ ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n)) (fun p => ‖g⁻¹.val p.1 p.2‖) ⟨(a, b), Finset.mem_univ _⟩
  have hm : 1 < ‖g⁻¹.val p.1 p.2‖ := lt_of_lt_of_le hcon (hp (a, b) (Finset.mem_univ _))
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (h a b)
  have e : g⁻¹.val = 1 - (g.val - 1) * g⁻¹.val := by
    rw [sub_mul, one_mul, ← Units.val_mul, mul_inv_cancel]; simp
  have h1 := mul_bd (g.val - 1) g⁻¹.val r ‖g⁻¹.val p.1 p.2‖ hr0 (norm_nonneg _) h (fun a b => hp (a, b) (Finset.mem_univ _)) p.1 p.2
  have h2 : ‖g⁻¹.val p.1 p.2‖ ≤ max 1 (r * ‖g⁻¹.val p.1 p.2‖) := by
    conv_lhs => rw [e]
    rw [Matrix.sub_apply]
    exact sub_bd _ _ _ ((one_bd _ _).trans (le_max_left _ _)) (h1.trans (le_max_right _ _))
  rcases le_max_iff.1 h2 with h3 | h3
  · linarith
  · nlinarith

theorem ball_kl (hb : AdeleComponentProperties k) (u : Pl k) (t : u.adicCompletion k) (ht : ‖t‖ < 1) (g : GL (Fin n) (u.adicCompletion k)) :
    ‖(fun a b => g.val a b : Mx n (u.adicCompletion k)) - of.symm 1‖ ≤ ‖t‖ ↔ g ∈ PrincipalCongruenceSubgroup₉ u n t := by
  rw [norm_matrix_le_iff _ _ (norm_nonneg _)]
  constructor
  · intro h
    have h' : ∀ a b, ‖(g.val - 1) a b‖ ≤ ‖t‖ := h
    refine ⟨(GeneralLinearForms.Proofs₂.AdelicGroupComponents.mem_integralGL_iff_norm_entries_le_one₂ hb u g).2 fun a b => ⟨?_, inv_bd g ‖t‖ ht h' a b⟩, h'⟩
    have e : g.val a b = (g.val - 1) a b + (1 : Matrix (Fin n) (Fin n) (u.adicCompletion k)) a b := by simp
    rw [e]; exact add_bd _ _ _ ((h' a b).trans ht.le) (one_bd a b)
  · intro h; exact h.2

theorem congruenceIndicator_localMatrix_eq_ite (hb : AdeleComponentProperties k) (u : Pl k) (t : u.adicCompletion k) (ht : ‖t‖ < 1) (y : G k n) : IK u t (mg u y) = if gv u y ∈ PrincipalCongruenceSubgroup₉ u n t then 1 else 0 := by
  unfold IK
  exact if_congr (ball_kl hb u t ht (gv u y)) rfl rfl

theorem Tch_mg_eq_ite (χ : (Ad k)ˣ →* ℂ) (l : Pl k) (t : l.adicCompletion k) (y : G k n) :
    DetCharacterTestFunction χ l t (mg l y) = if gv l y ∈ PrincipalCongruenceSubgroup₉ l n t then (cu χ l (GeneralLinearGroup.det (gv l y)))⁻¹ else 0 := by
  have hu : IsUnit (of (mg l y)) := (gv l y).isUnit
  have e : hu.unit = gv l y := Units.ext rfl
  unfold DetCharacterTestFunction
  rw [dif_pos hu, e]

theorem kl_mono (u : Pl k) (t t' : u.adicCompletion k) (h : ‖t‖ ≤ ‖t'‖) (g : GL (Fin n) (u.adicCompletion k)) (hg : g ∈ PrincipalCongruenceSubgroup₉ u n t) : g ∈ PrincipalCongruenceSubgroup₉ u n t' :=
  ⟨hg.1, fun a b => (hg.2 a b).trans h⟩

theorem maximalCompact_le_congruenceSubgroup_of_norm_eq_one (hb : AdeleComponentProperties k) (u : Pl k) (t : u.adicCompletion k) (h : ‖t‖ = 1) (g : GL (Fin n) (u.adicCompletion k)) (hg : g ∈ KO u n) : g ∈ PrincipalCongruenceSubgroup₉ u n t := by
  refine ⟨hg, fun a b => ?_⟩
  rw [h, Matrix.sub_apply]
  exact sub_bd _ _ _ (((GeneralLinearForms.Proofs₂.AdelicGroupComponents.mem_integralGL_iff_norm_entries_le_one₂ hb u g).1 hg a b).1) (one_bd a b)

end GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions

import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffVector
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalStrips.StripFamilyStep
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanKernel.IntegrationFunctional
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicStability
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.LocalRayVector (act_def cont_act)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (sup_one)
open GeneralLinearForms.Proofs₂.HolomorphicFourierStep (hcol)
open GeneralLinearForms.Proofs₂.FourierCoefficientContinuity (step_cont')
open GeneralLinearForms.Proofs₂.FourierCoefficientOneStep (cont_int)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem step_act [AdeleTopologyProperties k] (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) (μ : G k n →₀ ℂ) {φ : G k n → ℂ} (hφ : Continuous φ) :
    step c p (act μ φ) = act μ (step c p φ) := by
  funext g
  rw [act_def]
  unfold step avg
  simp only [act_def, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [← integral_const_mul]
    congr 1; funext x
    rw [mul_assoc, mul_assoc]
  · intro y _
    refine (ha k (Fin p)).int _ ?_
    have := (cont_int hp c p φ hφ).comp (Continuous.prodMk (continuous_const (y := g * y)) continuous_id)
    have h2 := this.const_smul (μ y)
    refine h2.congr fun x => ?_
    rw [mul_assoc, mul_assoc]
    rfl

theorem fourierCoeffChain_act [AdeleTopologyProperties k] (hp : St_psi) (ha : St_avg) (c : k) (μ : G k n →₀ ℂ) {φ : G k n → ℂ} (hφ : Continuous φ) (j : ℕ) :
    coF c (act μ φ) j = act μ (coF c φ j) ∧ Continuous (coF c φ j) := by
  induction j with
  | zero => exact ⟨rfl, hφ⟩
  | succ j ih =>
    refine ⟨?_, step_cont' hp ha c _ ih.2⟩
    show step c _ (coF c (act μ φ) j) = act μ (step c _ (coF c φ j))
    rw [ih.1, step_act hp ha c _ μ ih.2]

theorem co_act [AdeleTopologyProperties k] (hp : St_psi) (ha : St_avg) (c : k) (p : ℕ) (μ : G k n →₀ ℂ) {φ : G k n → ℂ} (hφ : Continuous φ) :
    co c p (act μ φ) = act μ (co c p φ) := (fourierCoeffChain_act hp ha c μ hφ _).1

theorem step_bd [AdeleTopologyProperties k] (hp : St_psi) (hbx : St_box) (ha : St_avg) (ht : St_ht) (c : k) (p r : ℕ) :
    ∃ K : ℝ, ∀ (φ : G k n → ℂ) (C : ℝ), (∀ g, ‖φ g‖ ≤ C * hh g ^ r) → ∀ g, ‖step c p φ g‖ ≤ |C| * K * hh g ^ r := by
  obtain ⟨K, hK⟩ := hcol (k := k) (n := n) hbx ht p
  refine ⟨K ^ r, fun φ C h g => ?_⟩
  have A := ha k (Fin p)
  have := A.prob
  have hmem : ∀ᵐ x ∂((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)), x ∈ (Set.univ.pi fun _ : Fin p => D0 k) :=
    ae_restrict_mem₀ A.dom.nullMeasurableSet
  have pos : ∀ x : G k n, 0 ≤ hh x := fun x => zero_le_one.trans ((ht k n).one x).1
  have := norm_integral_le_of_norm_le_const (C := |C| * K ^ r * hh g ^ r)
    (f := fun x : Fin p → Ad k => φ (RankinSelbergDefinitions.col p x * g) * conj (psi (algebraMap k _ c * lastEntry x))) (hmem.mono fun x hx => ?_)
  · simpa [step, avg] using this
  · rw [norm_mul, RCLike.norm_conj, (hp k).2.1, mul_one]
    refine (h _).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (pos _) r)).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos _) ?_ r) (abs_nonneg C)
    exact (((ht k n).one _).2.2.2 g).trans (mul_le_mul_of_nonneg_right (hK x hx) (pos g))

theorem fourierCoeffChain_growth_bound [AdeleTopologyProperties k] (hp : St_psi) (hbx : St_box) (ha : St_avg) (ht : St_ht) (c : k) (r : ℕ) {φ : G k n → ℂ} {C : ℝ}
    (h : ∀ g, ‖φ g‖ ≤ C * hh g ^ r) (j : ℕ) : ∃ C' : ℝ, ∀ g, ‖coF c φ j g‖ ≤ C' * hh g ^ r := by
  induction j with
  | zero => exact ⟨C, h⟩
  | succ j ih =>
    obtain ⟨C', h'⟩ := ih
    obtain ⟨K, hK⟩ := step_bd (k := k) (n := n) hp hbx ha ht c (n - 1 - j) r
    exact ⟨|C'| * K, hK _ C' h'⟩

theorem unipotent_archEmbed {y : GL (Fin n) (EE k)} (h : Uni y) : Uni (jE y : G k n) := fun a b c => by
  simp only [jE, emb, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, h a b c, Matrix.one_apply,
    sub_self, map_zero, add_zero]

theorem superdiagonal_archEmbed (hb : St_bas) (hc : St_cmp) (hm : St_mat) (u : GL (Fin n) (EE k)) (p : ℕ) :
    SymmetricFunctions.sup p (jE u : G k n) = infiniteInclusion (SymmetricFunctions.sup p u) := by
  refine (hb k).ext _ _ ?_ fun w => ?_
  · have := (((hm (Ad k) n).map _ pinf).2.2.2 (jE u : G k n)).2.1 p
    rw [← this, ((hb k).infiniteEmbeddingComponents _).1]
    show SymmetricFunctions.sup p (glInfiniteComponent (jE u : G k n)) = _
    rw [((hc k n).jE u).1]
  · have := (((hm (Ad k) n).map _ (pv w)).2.2.2 (jE u : G k n)).2.1 p
    rw [← this, ((hb k).infiniteEmbeddingComponents _).2 w]
    show SymmetricFunctions.sup p (gv w (jE u : G k n)) = _
    rw [((hc k n).jE u).2 w, sup_one hm]

end GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient

import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.IntegrandLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergBase.Fubini

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.OpenFinitePart (fin gv_fin_eq ginf_fin_eq_one FinitePartPreimage isOpen_Ct D)
open GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity (unipotent_local_component uni_mul uni_inv log_norm_det_eq_zero_of_near)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def UnipotentCompactSetOff (S : Finset (Pl k)) : Set (G k m) := {h | ∀ u ∉ S, NK u h}

theorem unipotentIntegral_unipotent_mul_iff (hm : St_mat) (u : Pl k) (y g : G k m) (hy : Uni y) : NK u (y * g) ↔ NK u g := by
  unfold NK
  constructor
  · rintro ⟨y', hy', h⟩
    exact ⟨y' * gv u y, uni_mul (hm _ m) _ _ hy' (unipotent_local_component u y hy), by rw [mul_assoc, ← map_mul]; exact h⟩
  · rintro ⟨y', hy', h⟩
    exact ⟨y' * (gv u y)⁻¹, uni_mul (hm _ m) _ _ hy' (uni_inv (hm _ m) _ (unipotent_local_component u y hy)), by
      rw [map_mul, mul_assoc, inv_mul_cancel_left]; exact h⟩

theorem uni_mul_mem_XS_iff (hm : St_mat) (S : Finset (Pl k)) (y g : G k m) (hy : Uni y) : y * g ∈ UnipotentCompactSetOff S ↔ g ∈ UnipotentCompactSetOff S :=
  forall_congr' fun u => forall_congr' fun _ => unipotentIntegral_unipotent_mul_iff hm u y g hy

theorem mul_mem_XS_iff_of_near (S : Finset (Pl k)) (M : (Ad k)ˣ) (g σ : G k m) (hσ : Near Set.univ 0 M σ) : g * σ ∈ UnipotentCompactSetOff S ↔ g ∈ UnipotentCompactSetOff S :=
  forall_congr' fun u => forall_congr' fun _ => unipotentIntegral_mul_right_iff u g σ (hσ.2.2 u).1

theorem mem_XS_iff_of_gv_eq (S : Finset (Pl k)) (g h : G k m) (e : ∀ u, gv u g = gv u h) : g ∈ UnipotentCompactSetOff S ↔ h ∈ UnipotentCompactSetOff S :=
  forall_congr' fun u => forall_congr' fun _ => unipotentIntegral_congr_localComponent u g h (e u)

theorem measurableSet_XS (hc : AdelicGLComponentProperties k m) (S : Finset (Pl k)) : MeasurableSet (UnipotentCompactSetOff S : Set (G k m)) := by
  have e : (UnipotentCompactSetOff S : Set (G k m)) = FinitePartPreimage (UnipotentCompactSetOff S) := Set.ext fun g => (mem_XS_iff_of_gv_eq S _ _ fun u => gv_fin_eq hc u g).symm
  rw [e]
  exact (isOpen_Ct hc 1 _ fun z σ hσ => mul_mem_XS_iff_of_near S 1 z σ hσ).measurableSet

theorem ind_congr {α : Type} (X : Set α) (H : α → ℂ) (a b : α) (h1 : a ∈ X ↔ b ∈ X) (h2 : H a = H b) : X.indicator H a = X.indicator H b := by
  by_cases h : b ∈ X
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h1.2 h), h2]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (h1.1 h')]

theorem measurable_archZetaIntegrand₂ (w : GL (Fin (m + 1)) ℝ → ℂ) (W' : GL (Fin m) ℝ → ℂ) (s : ℂ) (hw : Continuous w) (hW : Continuous W') :
    Measurable (archZetaIntegrand m.le_succ w W' s) := by
  unfold archZetaIntegrand
  exact ((hw.comp (GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.cont_up ℝ m.le_succ)).measurable.mul hW.measurable).mul (GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity.mp_meas _)

theorem dfin_sum_mul_exp {N : ℕ} (b : Fin N → ℂ) (l : Fin N → ℝ) : IsFiniteExponentialSum fun s => ∑ j, b j * exp ((s - 1 / 2) * l j) :=
  ⟨N, fun j => b j * exp (-(1 / 2) * l j), l, fun s => Finset.sum_congr rfl fun j _ => by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring⟩

end GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition

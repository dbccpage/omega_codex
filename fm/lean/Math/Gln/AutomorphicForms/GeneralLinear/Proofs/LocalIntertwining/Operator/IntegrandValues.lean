import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.RootElementMembership

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc (q_gt)
open GeneralLinearForms.Proofs₂.WhittakerFunctionalStabilization (eN_mul_dg_mul_eq_prod_character_mul)
open GeneralLinearForms.Proofs₂.BigCellSupportInduction (eN_mul_right_eq_psN_mul)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem integrand_simpleReflection_eq_mul (mx : ReflectionMatrixIdentities) {c : k} {L : List ℂ} {ν} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Ind (IwahoriForms.chU v L) F) {i : ℕ} (h : i + 1 < n)
    {z : v.adicCompletion k} {l : ℤ} (hz : ‖z‖ = (q v : ℝ) ^ l) :
    eN v c ν F (sI i * uI i z * wl n) = (L.getD i 1 / L.getD (i + 1) 1) ^ l * ((‖z‖⁻¹ : ℝ) : ℂ) * eN v c ν F (wl n * uI (n - 2 - i) z⁻¹) := by
  have hq := q_gt v
  have z0 : z ≠ 0 := by
    intro e; rw [e, norm_zero] at hz
    exact (by positivity : (0 : ℝ) < (q v : ℝ) ^ l).ne hz
  set τ : Fin n → (v.adicCompletion k)ˣ := fun j => if j.val = i then Units.mk0 (-z⁻¹) (neg_ne_zero.2 (inv_ne_zero z0)) else if j.val = i + 1 then Units.mk0 z z0 else 1 with hτd
  have hτ : ∀ j, (τ j).val = if j.val = i then -z⁻¹ else if j.val = i + 1 then z else 1 := by
    intro j
    simp only [hτd]
    split_ifs <;> rfl
  rw [((mx _ n i z 0 h z0).1 τ hτ).2, mul_assoc, eN_mul_dg_mul_eq_prod_character_mul hF _ _ _ (unipotent_simpleRootElement i _), chr_val L h hz τ hτ]

theorem integrand_simpleReflection_value (mx : ReflectionMatrixIdentities) (mat : ReductionTheory.St_mat) (Bs : AdeleComponentProperties k) {c : k} {ρ : ℝ} (hch : Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) ρ)
    {L : List ℂ} {U J : Subgroup (GL (Fin n) (v.adicCompletion k))} {ν} {F : GL (Fin n) (v.adicCompletion k) → ℂ} {r : ℤ}
    (hCT : OpenCellSection v (IwahoriForms.chU v L) U F) (hUJ : U ≤ J) (hJ : IsNr v r J) (hν : IsHaarProbabilityOn J ν) {i : ℕ} (h : i + 1 < n) :
    (∀ (z : v.adicCompletion k) (l : ℤ), ‖z‖ = (q v : ℝ) ^ l → -r ≤ l → eN v c ν F (sI i * uI i z * wl n) =
      (L.getD i 1 / L.getD (i + 1) 1) ^ l * (psi (algebraMap k _ c * ev v z⁻¹) * ((‖z‖⁻¹ : ℝ) : ℂ)) * eN v c ν F (wl n)) ∧
    ∀ z : v.adicCompletion k, z ≠ 0 → ‖z‖ < (q v : ℝ) ^ (-r) → eN v c ν F (sI i * uI i z * wl n) = 0 := by
  have hq := q_gt v
  have hJU : ∀ y ∈ J, Uni y := fun y hy => ((hJ y).1 hy).1
  have h' : n - 2 - i + 1 < n := by omega
  constructor
  · intro z l hz hl
    have hm : (uI (n - 2 - i) z⁻¹ : GL (Fin n) (v.adicCompletion k)) ∈ J := by
      rw [simpleRootElement_mem_iff_norm_le hJ h', norm_inv, hz, ← _root_.zpow_neg]
      exact (zpow_le_zpow_iff_right₀ hq).2 (by omega)
    rw [integrand_simpleReflection_eq_mul mx hCT.ind h hz, eN_mul_right_eq_psN_mul mat hch hν hJU F (wl n) hm]
    unfold psN
    rw [sup_zero_uI h']
    ring
  · intro z z0 hz
    obtain ⟨l, hl⟩ := norm_ex Bs z0
    rw [integrand_simpleReflection_eq_mul mx hCT.ind h hl, eN_wl_mul_eq_zero_of_notMem hCT hUJ hν hJU (unipotent_simpleRootElement _ _), mul_zero]
    rw [simpleRootElement_mem_iff_norm_le hJ h', norm_inv, not_le]
    rw [_root_.zpow_neg] at hz
    exact (lt_inv_comm₀ (norm_pos_iff.2 z0) (by positivity)).1 hz

end GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue

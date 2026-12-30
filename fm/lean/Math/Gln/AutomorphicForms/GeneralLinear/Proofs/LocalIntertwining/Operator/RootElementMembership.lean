import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.BallIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctions.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.StabilizationStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc (q_gt)
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_mul uni_inv)
open GeneralLinearForms.Proofs₂.WhittakerFunctionUniqueness (unipotent_eq_of_longestElement_mul_eq sup_le)
open GeneralLinearForms.Proofs₂.WhittakerFunctionalStabilization (eN_mul_dg_mul_eq_prod_character_mul)
open GeneralLinearForms.Proofs₂.BigCellSupportInduction (eN_mul_right_eq_psN_mul)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem eN_wl_mul_eq_zero_of_notMem {c : k} {χ' : ℕ → (v.adicCompletion k)ˣ → ℂ} {U J : Subgroup (GL (Fin n) (v.adicCompletion k))} {ν} {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hCT : OpenCellSection v χ' U F) (hUJ : U ≤ J) (hν : IsHaarProbabilityOn J ν) (hJU : ∀ y ∈ J, Uni y) {u : GL (Fin n) (v.adicCompletion k)} (hu : Uni u) (hnu : u ∉ J) :
    eN v c ν F (wl n * u) = 0 := by
  unfold eN
  refine integral_eq_zero_of_ae (hν.ae.mono fun y hy => ?_)
  show F (wl n * u * y) * _ = 0
  by_contra h
  obtain ⟨y₁, t, y', hy', hy₁, e⟩ := hCT.sup _ (left_ne_zero_of_mul h)
  rw [mul_assoc] at e
  have := unipotent_eq_of_longestElement_mul_eq (uni_mul hu (hJU y hy)) hy₁ (hCT.uni.1 y' hy') e
  refine hnu ?_
  rw [eq_mul_inv_of_mul_eq this]
  exact J.mul_mem (hUJ hy') (J.inv_mem hy)

theorem rootElement_aux_ne (Bs : AdeleComponentProperties k) {c : k} {χ' : ℕ → (v.adicCompletion k)ˣ → ℂ} {U J : Subgroup (GL (Fin n) (v.adicCompletion k))} {ν} {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    {t₁ : v.adicCompletion k} (hCT : OpenCellSection v χ' U F) (hU : IsUnipotentCongruenceSubgroup v t₁ U) (hF : Continuous F) (hν : IsHaarProbabilityOn J ν) (hJU : ∀ y ∈ J, Uni y)
    (hψ : ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₁‖ → psi (algebraMap k _ c * ev v x) = 1) : eN v c ν F (wl n) ≠ 0 := by
  set S : Set (GL (Fin n) (v.adicCompletion k)) := {y | F (wl n * y) ≠ 0} with hS
  have hSo : IsOpen S := isOpen_compl_singleton.preimage (hF.comp (continuous_const.mul continuous_id))
  have key : ∀ y, Uni y → F (wl n * y) * conj (psN v c y) = S.indicator (fun _ => (1 : ℂ)) y := by
    intro y hy
    by_cases hs : y ∈ S
    · rw [Set.indicator_of_mem hs]
      obtain ⟨y₁, t, y', hy', hy₁, e⟩ := hCT.sup _ hs
      have hyy := unipotent_eq_of_longestElement_mul_eq hy hy₁ ((hU y').1 hy').1 e
      rw [hCT.one y (hyy ▸ hy'), one_mul]
      unfold psN
      rw [hψ _ (sup_le Bs ((hU y).1 (hyy ▸ hy')).2), map_one]
    · rw [Set.indicator_of_notMem hs, not_not.1 hs, zero_mul]
  have := hν.prob
  have hp : 0 < ν.real S := ENNReal.toReal_pos (hν.pos S hSo ⟨1, J.one_mem, by
    show F (wl n * 1) ≠ 0
    rw [hCT.one 1 U.one_mem]; exact one_ne_zero⟩).ne' (measure_ne_top ν S)
  have e1 : eN v c ν F (wl n) = ∫ y, S.indicator (fun _ => (1 : ℂ)) y ∂ν :=
    integral_congr_ae (hν.ae.mono fun y hy => key y (hJU y hy))
  rw [e1, integral_indicator_const _ hSo.measurableSet]
  exact smul_ne_zero hp.ne' one_ne_zero

theorem unramifiedCharacter_eq_getD_zpow (α : List ℂ) (i : ℕ) (t : (v.adicCompletion k)ˣ) (m : ℤ) (h : ‖t.val‖ = (q v : ℝ) ^ m) : IwahoriForms.chU v α i t = α.getD i 1 ^ (-m) := by
  have hq := q_gt v
  have hl : Real.log (q v) ≠ 0 := (Real.log_pos hq).ne'
  unfold IwahoriForms.chU
  rw [h, Real.log_zpow, show -((m : ℝ) * Real.log (q v)) / Real.log (q v) = ((-m : ℤ) : ℝ) by push_cast; field_simp]
  rw [Complex.ofReal_intCast, Complex.cpow_intCast]

theorem chr_val (L : List ℂ) {i : ℕ} (h : i + 1 < n) {z : v.adicCompletion k} {l : ℤ} (hz : ‖z‖ = (q v : ℝ) ^ l)
    (τ : Fin n → (v.adicCompletion k)ˣ) (hτ : ∀ j, (τ j).val = if j.val = i then -z⁻¹ else if j.val = i + 1 then z else 1) :
    ∏ j : Fin n, IwahoriForms.chU v L j (τ j) * ((‖((τ j : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ) = (L.getD i 1 / L.getD (i + 1) 1) ^ l * ((‖z‖⁻¹ : ℝ) : ℂ) := by
  have hq := q_gt v
  have hX : (0 : ℝ) < (q v : ℝ) ^ l := by positivity
  rw [Finset.prod_eq_mul (⟨i, by omega⟩ : Fin n) (⟨i + 1, h⟩ : Fin n) (by simp [Fin.ext_iff]) ?_ (by simp) (by simp)]
  · have n1 : ‖(τ ⟨i, by omega⟩).val‖ = (q v : ℝ) ^ (-l) := by rw [hτ, if_pos rfl, norm_neg, norm_inv, hz, _root_.zpow_neg]
    have n2 : ‖(τ ⟨i + 1, h⟩).val‖ = (q v : ℝ) ^ l := by rw [hτ, if_neg (by simp), if_pos rfl, hz]
    rw [unramifiedCharacter_eq_getD_zpow L _ _ _ n1, unramifiedCharacter_eq_getD_zpow L _ _ _ n2, n1, n2, hz, neg_neg, div_zpow, _root_.zpow_neg, _root_.zpow_neg]
    have : (((q v : ℝ) ^ l)⁻¹ ^ (((n : ℝ) - 1) / 2 - (i : ℝ)) * ((q v : ℝ) ^ l) ^ (((n : ℝ) - 1) / 2 - ((i + 1 : ℕ) : ℝ))) = ((q v : ℝ) ^ l)⁻¹ := by
      rw [show ((n : ℝ) - 1) / 2 - ((i + 1 : ℕ) : ℝ) = ((n : ℝ) - 1) / 2 - (i : ℝ) - 1 by push_cast; ring, Real.rpow_sub_one hX.ne', Real.inv_rpow hX.le]
      have : ((q v : ℝ) ^ l) ^ (((n : ℝ) - 1) / 2 - (i : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hX _).ne'
      field_simp
    calc _ = L.getD i 1 ^ l * (L.getD (i + 1) 1 ^ l)⁻¹ * (((((q v : ℝ) ^ l)⁻¹ ^ (((n : ℝ) - 1) / 2 - (i : ℝ)) * ((q v : ℝ) ^ l) ^ (((n : ℝ) - 1) / 2 - ((i + 1 : ℕ) : ℝ))) : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul]; ring
      _ = _ := by rw [this, div_eq_mul_inv]
  · rintro j - ⟨h1, h2⟩
    have e : (τ j).val = 1 := by
      rw [hτ, if_neg (fun e => h1 (Fin.ext e)), if_neg (fun e => h2 (Fin.ext e))]
    rw [unramifiedCharacter_eq_getD_zpow L _ _ 0 (by rw [e]; simp), e]
    simp

theorem simpleRootElement_mem_iff_norm_le {r : ℤ} {J : Subgroup (GL (Fin n) (v.adicCompletion k))} (hJ : IsNr v r J) {i : ℕ} (h : i + 1 < n) (w : v.adicCompletion k) :
    (uI i w : GL (Fin n) (v.adicCompletion k)) ∈ J ↔ ‖w‖ ≤ (q v : ℝ) ^ r := by
  have hq := q_gt v
  rw [hJ]
  constructor
  · rintro ⟨-, h2⟩
    have := h2 ⟨i, by omega⟩ ⟨i + 1, h⟩ (by simp [Fin.lt_def])
    rw [val_simpleRootElement, of_apply, if_neg (by simp [Fin.ext_iff]), if_pos ⟨rfl, rfl⟩] at this
    simpa using this
  · intro hw
    refine ⟨unipotent_simpleRootElement i w, fun a b hab => ?_⟩
    rw [val_simpleRootElement, of_apply, if_neg hab.ne]
    split_ifs with e
    · rw [e.1, e.2]; simpa using hw
    · rw [norm_zero]; positivity

end GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue

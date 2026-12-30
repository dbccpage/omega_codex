import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BolIdentity.CauchyRiemannOperator

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.BolIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {F : ℂ → ℂ} (z : ℂ)
def cz (w : ℂ) : ℂ := 1 + w * z
def DenominatorNonzeroSet : Set ℂ := {w | cz z w ≠ 0}
def mz (w : ℂ) : ℂ := w * (cz z w)⁻¹
def ez (w : ℂ) : ℂ := conj ((cz z w)⁻¹)

theorem isOpen_denominatorNonzeroSet : IsOpen (DenominatorNonzeroSet z) := isOpen_ne_fun (by unfold cz; fun_prop) continuous_const
theorem zero_mem_denominatorNonzeroSet : (0 : ℂ) ∈ DenominatorNonzeroSet z := by simp [DenominatorNonzeroSet, cz]

theorem hasDerivAt_cz (w : ℂ) : HasDerivAt (cz z) z w := by
  have := ((hasDerivAt_id w).mul_const z).const_add 1
  show HasDerivAt (fun w => 1 + w * z) z w
  simpa using this

theorem inv_der {w : ℂ} (hw : w ∈ DenominatorNonzeroSet z) : HasDerivAt (fun w => (cz z w)⁻¹) (-z * ((cz z w)⁻¹) ^ 2) w := by
  have := (hasDerivAt_cz z w).fun_inv hw
  have e : -z * ((cz z w)⁻¹) ^ 2 = -z / cz z w ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  rw [e]; exact this

theorem hasDerivAt_inv_denominator_pow {w : ℂ} (hw : w ∈ DenominatorNonzeroSet z) (a : ℕ) : HasDerivAt (fun w => ((cz z w)⁻¹) ^ (a + 1)) (-(a + 1) * z * ((cz z w)⁻¹) ^ (a + 2)) w := by
  have := (inv_der z hw).fun_pow (a + 1)
  have e : -((a : ℂ) + 1) * z * ((cz z w)⁻¹) ^ (a + 2) = ((a + 1 : ℕ) : ℂ) * ((cz z w)⁻¹) ^ (a + 1 - 1) * (-z * ((cz z w)⁻¹) ^ 2) := by
    push_cast [Nat.add_sub_cancel]; ring
  rw [e]; exact this

theorem hasDerivAt_mz {w : ℂ} (hw : w ∈ DenominatorNonzeroSet z) : HasDerivAt (mz z) (((cz z w)⁻¹) ^ 2) w := by
  have := (hasDerivAt_id w).fun_mul (inv_der z hw)
  have h : cz z w ≠ 0 := hw
  have h2 : cz z w * (cz z w)⁻¹ = 1 := mul_inv_cancel₀ h
  have h3 : w * z = cz z w - 1 := by simp [cz]
  have e : ((cz z w)⁻¹) ^ 2 = 1 * (cz z w)⁻¹ + id w * (-z * ((cz z w)⁻¹) ^ 2) := by
    simp only [id]
    linear_combination ((cz z w)⁻¹) * h2 + ((cz z w)⁻¹ ^ 2) * h3
  rw [e]; exact this

theorem so_holo {Ω : Set ℂ} (hΩ : IsOpen Ω) {h : ℂ → ℂ} (hh : ∀ w ∈ Ω, ∃ h', HasDerivAt h h' w) : SO Ω h := by
  have h1 : DifferentiableOn ℂ h Ω := fun w hw => (hh w hw).choose_spec.differentiableAt.differentiableWithinAt
  intro w hw
  exact ((h1.contDiffOn (n := ∞) hΩ).contDiffAt (hΩ.mem_nhds hw)).restrict_scalars ℝ

theorem so_anti {Ω : Set ℂ} {h : ℂ → ℂ} (hh : SO Ω h) : SO Ω (fun w => conj (h w)) :=
  fun w hw => (Complex.conjCLE.contDiff.contDiffAt (x := h w)).comp w (hh w hw)

theorem so_comp {Ω : Set ℂ} {m : ℂ → ℂ} (hF : SO Set.univ F) (hm : SO Ω m) : SO Ω (fun w => F (m w)) :=
  fun w hw => (hF (m w) trivial).comp w (hm w hw)

theorem so_pow {Ω : Set ℂ} {h : ℂ → ℂ} (hh : SO Ω h) (a : ℕ) : SO Ω (fun w => h w ^ a) := fun w hw => (hh w hw).pow a

theorem smoothOn_conj_denominator : SO (DenominatorNonzeroSet z) (fun w => conj (cz z w)) := so_anti (so_holo (isOpen_denominatorNonzeroSet z) fun w _ => ⟨_, hasDerivAt_cz z w⟩)
theorem smoothOn_first_scalar_factor : SO (DenominatorNonzeroSet z) (ez z) := so_anti (so_holo (isOpen_denominatorNonzeroSet z) fun _ hw => ⟨_, inv_der z hw⟩)
theorem smoothOn_second_scalar_factor : SO (DenominatorNonzeroSet z) (mz z) := so_holo (isOpen_denominatorNonzeroSet z) fun _ hw => ⟨_, hasDerivAt_mz z hw⟩

theorem bol (hF : SO Set.univ F) (a : ℕ) :
    Set.EqOn (db^[a] (fun w => conj (cz z w) ^ a * (ez z w * F (mz z w)))) (fun w => ez z w ^ (a + 1) * db^[a] F (mz z w)) (DenominatorNonzeroSet z) := by
  induction a with
  | zero => intro w _; simp
  | succ a ih =>
    intro w hw
    have e0 : (fun w => conj (cz z w) ^ (a + 1) * (ez z w * F (mz z w))) = fun w => conj (cz z w) * (conj (cz z w) ^ a * (ez z w * F (mz z w))) := by
      funext w; ring
    have hGa : SO (DenominatorNonzeroSet z) (fun w => conj (cz z w) ^ a * (ez z w * F (mz z w))) :=
      (so_pow (smoothOn_conj_denominator z) a).mul ((smoothOn_first_scalar_factor z).mul (so_comp hF (smoothOn_second_scalar_factor z)))
    rw [e0, iterate_db_succ_mul_eqOn (isOpen_denominatorNonzeroSet z) (smoothOn_conj_denominator z) (fun w _ => db_conj_of_hasDerivAt (hasDerivAt_cz z w)) hGa a hw]
    beta_reduce
    rw [ih hw, Function.iterate_succ_apply', db_eqOn_congr (isOpen_denominatorNonzeroSet z) ih hw]
    beta_reduce
    have e1 : (fun w => ez z w ^ (a + 1)) = fun w => conj (((cz z w)⁻¹) ^ (a + 1)) := by
      funext w; simp [ez]
    rw [db_mul_leibniz ((so_pow (smoothOn_first_scalar_factor z) (a + 1)).diff hw) ((so_comp (hF.it a) (smoothOn_second_scalar_factor z)).diff hw), e1, db_conj_of_hasDerivAt (hasDerivAt_inv_denominator_pow z hw a),
      db_comp_holomorphic (hasDerivAt_mz z hw) ((hF.it a).diff trivial), Function.iterate_succ_apply']
    have hce : conj (cz z w) * ez z w = 1 := by
      rw [ez, ← map_mul, mul_inv_cancel₀ (show cz z w ≠ 0 from hw), map_one]
    have e2 : conj (-((a : ℂ) + 1) * z * ((cz z w)⁻¹) ^ (a + 2)) = -((a : ℂ) + 1) * conj z * ez z w ^ (a + 2) := by
      simp [ez]
    have e3 : conj (((cz z w)⁻¹) ^ 2) = ez z w ^ 2 := by simp [ez]
    rw [e2, e3]
    linear_combination (-((a : ℂ) + 1) * conj z * (db^[a] F (mz z w)) * ez z w ^ (a + 1) + ez z w ^ (a + 2) * db (db^[a] F) (mz z w)) * hce

theorem bol_identity_at_zero (hF : SO Set.univ F) (k : ℕ) (h Gf : ℂ → ℂ) (hh : ∀ w ∈ DenominatorNonzeroSet z, ∃ h', HasDerivAt h h' w) (h1 : h 0 = 1)
    (hG : ∀ w ∈ DenominatorNonzeroSet z, conj (cz z w) * Gf w = h w * conj (cz z w) ^ k * F (mz z w)) : db^[k] Gf 0 = db^[k] F 0 := by
  have e : Set.EqOn Gf (fun w => h w * (conj (cz z w) ^ k * (ez z w * F (mz z w)))) (DenominatorNonzeroSet z) := by
    intro w hw
    have hce : conj (cz z w) * ez z w = 1 := by
      rw [ez, ← map_mul, mul_inv_cancel₀ (show cz z w ≠ 0 from hw), map_one]
    beta_reduce
    linear_combination (-Gf w) * hce + ez z w * hG w hw
  rw [iterate_db_eqOn_congr (isOpen_denominatorNonzeroSet z) e k (zero_mem_denominatorNonzeroSet z), iterate_dbar_holomorphic_mul_eqOn (isOpen_denominatorNonzeroSet z) (so_holo (isOpen_denominatorNonzeroSet z) hh) (fun w hw => db_eq_zero_of_hasDerivAt (hh w hw).choose_spec)
    ((so_pow (smoothOn_conj_denominator z) k).mul ((smoothOn_first_scalar_factor z).mul (so_comp hF (smoothOn_second_scalar_factor z)))) k (zero_mem_denominatorNonzeroSet z)]
  beta_reduce
  rw [bol z hF k (zero_mem_denominatorNonzeroSet z), h1]
  simp [ez, cz, mz]

theorem iterate_db_comp_mul (hF : SO Set.univ F) (lam : ℂ) (k : ℕ) (w : ℂ) : db^[k] (fun w => F (lam * w)) w = conj lam ^ k * db^[k] F (lam * w) := by
  induction k generalizing F w with
  | zero => simp
  | succ k ih =>
    have hm : ∀ w : ℂ, HasDerivAt (fun w => lam * w) lam w := fun w => by simpa using (hasDerivAt_id w).const_mul lam
    have e : db (fun w => F (lam * w)) = fun w => (fun _ => conj lam) w * (fun w => db F (lam * w)) w := by
      funext w; exact db_comp_holomorphic (hm w) (hF.diff trivial)
    rw [Function.iterate_succ_apply, e, iterate_dbar_holomorphic_mul_eqOn isOpen_univ (SO.const _) (fun w _ => dbar_const₂ _ w)
      (so_comp hF.d1 (so_holo isOpen_univ fun w _ => ⟨_, hm w⟩)) k (Set.mem_univ w)]
    beta_reduce
    rw [ih hF.d1, Function.iterate_succ_apply]; ring

end GeneralLinearForms.Proofs₂.BolIdentity

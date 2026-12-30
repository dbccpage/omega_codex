import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliOperator.ComplexExpansion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.InfinitesimalCharacterShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.GodementJacquet.ComplexCapelliOperatorSum (V U vl uv ex ex_zero det_ex lie_has smoothAt_mul₂ smoothAt_of_forall_exists_rep elementaryDeriv_eq_lie_sub_I_mul_lie smoothAt_linearCombination smoothAt_elementaryDeriv contDiff_det_of₂
  fo cap_eq iteratedCapelliFactor_cons smoothAt_iteratedCapelliFactor)

variable {n : ℕ}

def sC (c : ℂ) (z : ℂ) : ℂ := Complex.exp (c * (2 * Real.log ‖z‖ : ℝ))

theorem sC_at_one (c : ℂ) : sC c 1 = 1 := by simp [sC]

theorem sC_one (c : ℂ) (a b : Fin n) (t : ℝ) :
    sC c (ex (single a b 1) t).val.det = if a = b then Complex.exp (c * (2 * (t : ℂ))) else 1 := by
  rw [det_ex]
  split_ifs
  · rw [sC, mul_one, Complex.norm_exp_ofReal, Real.log_exp]
    push_cast; rfl
  · exact sC_at_one c

theorem sC_I (c : ℂ) (a b : Fin n) (t : ℝ) :
    sC c (ex (single a b I) t).val.det = 1 := by
  rw [det_ex]
  split_ifs
  · rw [sC, Complex.norm_exp_ofReal_mul_I]; simp
  · exact sC_at_one c

theorem sC_one_d (c : ℂ) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => sC c (ex (single a b 1) t).val.det) (if a = b then 2 * c else 0) 0 := by
  simp only [sC_one]
  by_cases h : a = b
  · simp only [h, if_true]
    have h1 : HasDerivAt (fun t : ℝ => c * (2 * (t : ℂ))) (c * (2 * 1)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (2 : ℂ)).const_mul c
    have h2 := h1.cexp
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one] at h2
    convert h2 using 1
    ring
  · simp only [h, if_false]
    exact hasDerivAt_const _ _

theorem sC_I_d (c : ℂ) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => sC c (ex (single a b I) t).val.det) 0 0 := by
  simp only [sC_I]
  exact hasDerivAt_const _ _

theorem sC_smooth (c : ℂ) : ContDiffOn ℝ ∞ (fun x : V n => sC c (Matrix.of x).det) (U n) := by
  intro x hx
  have hx0 : (Matrix.of x).det ≠ 0 := hx
  have h1 : ContDiffAt ℝ ∞ (fun x : V n => ‖(Matrix.of x).det‖) x := contDiff_det_of₂.contDiffAt.norm ℝ hx0
  have hl : ContDiffAt ℝ ∞ (fun x : V n => 2 * Real.log ‖(Matrix.of x).det‖) x :=
    contDiffAt_const.mul (h1.log (norm_ne_zero_iff.2 hx0))
  exact (Complex.contDiff_exp.contDiffAt.comp x
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hl))).contDiffWithinAt

variable {H : Type} [Group H] {j : GL (Fin n) ℂ →* H}

theorem lie_tw {f w : H → ℂ} {c : ℂ} (hw : ∀ g h, w (g * j h) = w g * sC c h.val.det) (hf : SmoothAt j f)
    (X : Matrix (Fin n) (Fin n) ℂ) {d : ℂ} (hd : HasDerivAt (fun t : ℝ => sC c (ex X t).val.det) d 0) (g : H) :
    lie j X (fun g => f g * w g) g = (lie j X f g + d * f g) * w g := by
  have key := ((lie_has hf g X).mul (hd.const_mul (w g))).deriv
  have e : (fun t : ℝ => f (g * j (ex X t)) * w (g * j (ex X t))) =
      (fun t : ℝ => f (g * j (ex X t))) * fun t : ℝ => w g * sC c (ex X t).val.det := by
    funext t; rw [hw]; rfl
  have e2 : lie j X (fun g => f g * w g) g = deriv (fun t : ℝ => f (g * j (ex X t)) * w (g * j (ex X t))) 0 := rfl
  rw [e2, e, key, ex_zero, map_one, mul_one]
  simp only [Units.val_one, Matrix.det_one, sC_at_one]
  ring

theorem dE_mul_determinant_twist {f w : H → ℂ} {c : ℂ} (hw : ∀ g h, w (g * j h) = w g * sC c h.val.det) (hf : SmoothAt j f)
    (a b : Fin n) (g : H) :
    elementaryLieDerivative j a b (fun g => f g * w g) g = (elementaryLieDerivative j a b f g + (if a = b then c else 0) * f g) * w g := by
  rw [elementaryDeriv_eq_lie_sub_I_mul_lie, elementaryDeriv_eq_lie_sub_I_mul_lie, lie_tw hw hf _ (sC_one_d c a b), lie_tw hw hf _ (sC_I_d c a b)]
  split_ifs <;> ring

theorem fo_mul_determinant_twist {w : H → ℂ} {c : ℂ} (hw : ∀ g h, w (g * j h) = w g * sC c h.val.det)
    (σ : Equiv.Perm (Fin n)) (u : ℂ) (L : List (Fin n)) {F : H → ℂ} (hF : SmoothAt j F) :
    fo j σ u L (fun g => F g * w g) = fun g => fo j σ (u + c) L F g * w g := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [iteratedCapelliFactor_cons, iteratedCapelliFactor_cons, ih]
    funext x
    rw [dE_mul_determinant_twist hw (smoothAt_iteratedCapelliFactor σ _ L hF)]
    split_ifs <;> ring

theorem infAt_C {φ w : H → ℂ} {c : ℂ} {l : Multiset ℂ} (hw : ∀ g h, w (g * j h) = w g * sC c h.val.det)
    (hφ : InfAt j φ l) : InfAt j (fun g => φ g * w g) (l.map (· + c)) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  refine ⟨by rw [Multiset.card_map, h1], ?_, fun u g => ?_⟩
  · exact smoothAt_mul₂ h2 (smoothAt_of_forall_exists_rep fun g => ⟨fun x => w g * sC c (Matrix.of x).det,
      contDiffOn_const.mul (sC_smooth c), fun h => hw g h⟩)
  · have e : capelli j u (fun g => φ g * w g) g = capelli j (u + c) φ g * w g := by
      rw [cap_eq, cap_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [fo_mul_determinant_twist hw σ u _ h2]
      ring
    rw [e, h3, Multiset.map_map]
    have : (l.map ((fun x => u + x) ∘ fun x => x + c)) = l.map fun x => u + c + x :=
      Multiset.map_congr rfl fun x _ => by simp only [Function.comp]; ring
    rw [this]; ring

end GeneralLinearForms.GodementJacquet.InfinitesimalCharacterShift

import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwiners.UnipotentCommutation

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwinerConvergentEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant GeneralLinearForms.Proofs₂.TateConditionalConvergence GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem dg_val_apply₂ (t : Fin n → 𝕜ˣ) (i j : Fin n) : (dg t).val i j = if i = j then (t i).val else 0 := by
  show (diagonal fun i => ((t i : 𝕜ˣ) : 𝕜)) i j = _
  rw [diagonal_apply]

theorem rootElement_mul_diagonal {p q : Fin n} (h : p ≠ q) (x : 𝕜) (t : Fin n → 𝕜ˣ) :
    up p q h x * dg t = dg t * up p q h ((t q).val / (t p).val * x) := by
  ext i j
  rw [up_l, up_r, dg_val_apply₂, dg_val_apply₂, dg_val_apply₂]
  congr 1
  have hp : (t p).val ≠ 0 := (t p).ne_zero
  by_cases e1 : i = p <;> by_cases e2 : j = q
  · subst e1; subst e2; simp; field_simp
  · simp [e1, e2, Ne.symm e2]
  · simp [e1, e2]
  · simp [e1, e2]

theorem sw_mul_dg_eq_dg_swap_mul_sw (p q : Fin n) (t : Fin n → 𝕜ˣ) : transpositionMatrix₂ p q * dg t = dg (fun i => t (Equiv.swap p q i)) * transpositionMatrix₂ p q := by
  ext i j
  rw [swapMatrix_mul_apply₂, mul_sw_val_apply, dg_val_apply₂, dg_val_apply₂]
  by_cases e : Equiv.swap p q i = j
  · rw [if_pos e, if_pos (by rw [← e, Equiv.swap_apply_self])]
  · rw [if_neg e, if_neg (fun e' => e (by rw [e', Equiv.swap_apply_self]))]

theorem apply_uni_mul_eq_of_mem_II {L : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (y g : GL (Fin n) 𝕜) (hy : Uni y) : f (y * g) = f g := by
  have := hf.2 y (fun _ => 1) g hy
  have e : dg (fun _ : Fin n => (1 : 𝕜ˣ)) = 1 := by
    ext i j; rw [dg_val_apply₂]; simp [one_apply]
  rw [e, mul_one] at this
  rw [this]; simp [archimedeanChar_one, mp_one]

theorem swapList_getD_eq_getD_swap (p q : Fin n) (L : List CharacterEntry) (i : Fin n) : (swL n p q L).getD i 0 = L.getD (Equiv.swap p q i) 0 := by
  unfold swL
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem mp_add (t : 𝕜) (a b : ℂ) : mp t (a + b) = mp t a * mp t b := by
  unfold mp; rw [add_mul, exp_add]

theorem mp_1 (t : 𝕜ˣ) : mp t.val 1 = ((md t.val : ℝ) : ℂ) := by
  unfold mp; rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (modulus_unit_pos t.ne_zero)]

theorem mp_m1 (t : 𝕜ˣ) : mp t.val (-1) = ((md t.val : ℝ) : ℂ)⁻¹ := by
  have h := mp_add t.val (-1) 1
  rw [neg_add_cancel, mp_1] at h
  have h0 : mp t.val 0 = 1 := by simp [mp]
  rw [h0] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem scal {p q : Fin n} (hq : p.val + 1 = q.val) (L : List CharacterEntry) (t : Fin n → 𝕜ˣ) :
    (∏ i : Fin n, ch (L.getD i 0) (t (Equiv.swap p q i)) * mp (t (Equiv.swap p q i)).val (((n : ℂ) - 1) / 2 - i.val)) *
      ((md ((t q).val / (t p).val) : ℝ) : ℂ)⁻¹ =
    ∏ i : Fin n, ch ((swL n p q L).getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val) := by
  have h : p ≠ q := by intro e; rw [e] at hq; omega
  have e1 := Equiv.prod_comp (Equiv.swap p q)
    (fun i => ch (L.getD (Equiv.swap p q i) 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - (Equiv.swap p q i).val))
  simp only [Equiv.swap_apply_self] at e1
  rw [e1]
  have e2 : ∀ i : Fin n, ch (L.getD (Equiv.swap p q i) 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - (Equiv.swap p q i).val) =
      (ch ((swL n p q L).getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) * mp (t i).val ((i.val : ℂ) - (Equiv.swap p q i).val) := by
    intro i
    rw [swapList_getD_eq_getD_swap, mul_assoc, ← mp_add]; congr 2; ring
  simp only [e2]
  rw [Finset.prod_mul_distrib, mul_assoc]
  have e3 : ∏ i : Fin n, mp (t i).val ((i.val : ℂ) - (Equiv.swap p q i).val) = ((md (t p).val : ℝ) : ℂ)⁻¹ * ((md (t q).val : ℝ) : ℂ) := by
    rw [Finset.prod_eq_mul p q h (fun i _ hi => by rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]; simp [mp]) (by simp) (by simp)]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ← hq]
    have a1 : ((p.val : ℂ) - ((p.val + 1 : ℕ) : ℂ)) = -1 := by push_cast; ring
    have a2 : (((p.val + 1 : ℕ) : ℂ) - (p.val : ℂ)) = 1 := by push_cast; ring
    rw [a1, a2, mp_m1, mp_1]
  have hp : ((md (t p).val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (modulus_unit_pos (t p).ne_zero).ne'
  have hq' : ((md (t q).val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (modulus_unit_pos (t q).ne_zero).ne'
  have e4 : md ((t q).val / (t p).val) = md (t q).val / md (t p).val := by simp [md, div_pow]
  rw [e3, e4]
  push_cast
  field_simp

theorem main : InducedSpaceStability → ElementaryMatricesGenerateUnipotent → ExponentListShiftRules → SimpleRootIntertwiningIntegral → ArchimedeanWhittakerIntegrals.St_sc → IntertwiningIntegralBorelLaw := by
  intro _ _ _ _ sc 𝕜 _ _ _ μ n c p q hSD hq L _ f hf y t hy
  have := hSD.1
  have h : p ≠ q := by intro e; rw [e] at hq; omega
  simp only [ex_up h]
  have e1 : ∀ u, f (transpositionMatrix₂ p q * up p q h u * (y * dg t)) = (fun u => f (transpositionMatrix₂ p q * up p q h u * dg t)) (u + y.val p q) := by
    intro u
    obtain ⟨y', hy', e⟩ := move hq h y hy u
    rw [← mul_assoc, e, mul_assoc, apply_uni_mul_eq_of_mem_II hf _ _ hy']
  simp only [e1]
  rw [integral_add_right_eq_self (fun u => f (transpositionMatrix₂ p q * up p q h u * dg t))]
  have e2 : ∀ u, f (transpositionMatrix₂ p q * up p q h u * dg t) =
      (∏ i : Fin n, ch (L.getD i 0) (t (Equiv.swap p q i)) * mp (t (Equiv.swap p q i)).val (((n : ℂ) - 1) / 2 - i.val)) *
        (fun u => f (transpositionMatrix₂ p q * up p q h u)) ((t q).val / (t p).val * u) := by
    intro u
    rw [mul_assoc, rootElement_mul_diagonal, ← mul_assoc, sw_mul_dg_eq_dg_swap_mul_sw, mul_assoc]
    have := hf.2 1 (fun i => t (Equiv.swap p q i)) (transpositionMatrix₂ p q * up p q h ((t q).val / (t p).val * u)) uni_one
    rw [one_mul] at this
    exact this
  simp only [e2]
  rw [integral_const_mul, int_sc μ (sc 𝕜 μ hSD.1) (div_ne_zero (t q).ne_zero (t p).ne_zero) (fun u => f (transpositionMatrix₂ p q * up p q h u)), ← mul_assoc, scal hq]

end GeneralLinearForms.Proofs₂.IntertwinerConvergentEquivariance

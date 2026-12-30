import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.LowerUnipotentConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.Proofs₂.TorusLaurentExpansion

namespace GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def DiagonalPowerEntries {R : Type} [CommRing R] (n i : ℕ) (w : Rˣ) (j : ℕ) : Fin n → Rˣ := fun a => if a.val < i + 1 then w ^ j else 1

theorem Dd_succ_eq_mul {R : Type} [CommRing R] (i : ℕ) (w : Rˣ) (j : ℕ) : DiagonalPowerEntries n i w (j + 1) = DiagonalPowerEntries n i w j * DiagonalPowerEntries n i w 1 := by
  funext a; simp only [DiagonalPowerEntries, Pi.mul_apply]; split_ifs
  · rw [pow_succ, pow_one]
  · simp

theorem diagonalUnit_map_inv {R : Type} [CommRing R] (t : Fin n → Rˣ) : dg t⁻¹ = (dg t)⁻¹ := Units.ext rfl

theorem nrm_lt (hb : St_bas) (v : Pl k) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) : 0 < ‖ϖ.val‖ ∧ ‖ϖ.val‖ < 1 := by
  rw [nrm_unif hb v hϖ]
  have := q_gt v
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ this⟩

theorem shift (hb : St_bas) (hc : St_cmp) (hp : St_psi) (hm : St_mat) (hg : St_g1) (v : Pl k) (i : ℕ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    {t : v.adicCompletion k} (ht : ‖t‖ < 1) {Ψ : GL (Fin n) (v.adicCompletion k) → ℂ} (hty : ∀ y g, Uni y → Ψ (y * g) = psi (ev v (sup i y)) * Ψ g)
    (hlev : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ g, Ψ (g * κ) = Ψ g) (s : Fin n → (v.adicCompletion k)ˣ) (j : ℕ)
    (hj : ∀ a b : Fin n, a.val = i → b.val = i + 1 → ‖(s a).val‖ * ‖((s b)⁻¹ : (v.adicCompletion k)ˣ).val‖ * ‖ϖ.val‖ ^ j ≤ 1)
    {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v n t) :
    Ψ (dg (s * DiagonalPowerEntries n i ϖ j) * κ * dg (DiagonalPowerEntries n i ϖ 1)) = Ψ (dg (s * DiagonalPowerEntries n i ϖ (j + 1))) := by
  obtain ⟨w0, w1⟩ := nrm_lt hb v hϖ
  obtain ⟨y, δ, l, hy, hyU, hδ, hl, hlU, hlt, e⟩ := hg k v n t κ ht hκ.1 (fun a b hab => by
    have := hκ.2 a b
    rwa [Matrix.sub_apply, Matrix.one_apply, if_neg (ne_of_gt hab), sub_zero] at this)
  have hl2 : dg (DiagonalPowerEntries n i ϖ 1)⁻¹ * l * (dg (DiagonalPowerEntries n i ϖ 1)⁻¹)⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t := by
    refine lowerUnipotent_conj_diagonal hb hc hm v hlU hl hlt _ fun a b hab => ?_
    simp only [Pi.inv_apply, inv_inv, DiagonalPowerEntries]
    split_ifs with h1 h2 h2
    · simp [w0.ne']
    · exact absurd (lt_trans (Fin.lt_def.1 hab) h1) h2
    · simp [w1.le]
    · simp
  have hA : dg (s * DiagonalPowerEntries n i ϖ (j + 1)) = dg (s * DiagonalPowerEntries n i ϖ j) * dg (DiagonalPowerEntries n i ϖ 1) := by rw [Dd_succ_eq_mul, ← mul_assoc, (hm _ n).dg.1]
  have E1 : dg (s * DiagonalPowerEntries n i ϖ j) * κ * dg (DiagonalPowerEntries n i ϖ 1) = (dg (s * DiagonalPowerEntries n i ϖ j) * y * (dg (s * DiagonalPowerEntries n i ϖ j))⁻¹) * (dg (s * DiagonalPowerEntries n i ϖ (j + 1)) * dg δ) *
      (dg (DiagonalPowerEntries n i ϖ 1)⁻¹ * l * (dg (DiagonalPowerEntries n i ϖ 1)⁻¹)⁻¹) := by
    rw [hA, e, diagonalUnit_map_inv, mul_assoc (dg (s * DiagonalPowerEntries n i ϖ j)) (dg (DiagonalPowerEntries n i ϖ 1)) (dg δ), diagonal_mul_comm hm (DiagonalPowerEntries n i ϖ 1) δ]; group
  have E2 : dg (s * DiagonalPowerEntries n i ϖ (j + 1)) * κ = (dg (s * DiagonalPowerEntries n i ϖ (j + 1)) * y * (dg (s * DiagonalPowerEntries n i ϖ (j + 1)))⁻¹) * (dg (s * DiagonalPowerEntries n i ϖ (j + 1)) * dg δ) * l := by
    rw [e]; group
  have hy1 := ((hc k n).ko v y).1 hy
  have hs := addChar_eq_of_norm_sub_le_one hb hp v _ _ (sup_diff (hb k) v i (s * DiagonalPowerEntries n i ϖ j) (s * DiagonalPowerEntries n i ϖ (j + 1)) y y zero_le_one fun a b ha hab => ?_)
  · rw [E1, hlev _ hl2, hty _ _ (unipotent_diagonal_conj₂ _ hyU), ← hlev κ hκ (dg (s * DiagonalPowerEntries n i ϖ (j + 1))), E2, hlev _ (low_Kl hm v hlU hl hlt), hty _ _ (unipotent_diagonal_conj₂ _ hyU), hs]
  · simp only [Pi.mul_apply, DiagonalPowerEntries, mul_inv, Units.val_mul]
    have hb' : ¬ b.val < i + 1 := by omega
    rw [if_neg hb', if_neg hb']
    by_cases ha' : a.val < i + 1
    · rw [if_pos ha', if_pos ha']
      have hh := hj a b (by omega) (by omega)
      have e3 : (s a).val * (ϖ ^ j : (v.adicCompletion k)ˣ).val * y.val a b * (((s b)⁻¹ : (v.adicCompletion k)ˣ).val * ((1 : (v.adicCompletion k)ˣ)⁻¹ : (v.adicCompletion k)ˣ).val) -
          (s a).val * (ϖ ^ (j + 1) : (v.adicCompletion k)ˣ).val * y.val a b * (((s b)⁻¹ : (v.adicCompletion k)ˣ).val * ((1 : (v.adicCompletion k)ˣ)⁻¹ : (v.adicCompletion k)ˣ).val) =
          ((s a).val * ((s b)⁻¹ : (v.adicCompletion k)ˣ).val * ϖ.val ^ j) * (y.val a b * (1 + -ϖ.val)) := by
        simp only [Units.val_pow_eq_pow_val, inv_one, Units.val_one]; ring
      rw [e3, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
      have h5 : ‖(1 : v.adicCompletion k) + -ϖ.val‖ ≤ 1 := by
        refine (((hb k).nrm v _).2.2 _).2.trans (max_le (by simp) (by rw [norm_neg]; exact w1.le))
      calc _ ≤ 1 * (1 * 1) := mul_le_mul hh (mul_le_mul (hy1 a b).1 h5 (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
        _ = 1 := by norm_num
    · rw [if_neg ha', if_neg ha', sub_self, norm_zero]; exact zero_le_one

end GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

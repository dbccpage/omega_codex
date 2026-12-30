import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.GlobalRelation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.Proofs₂.TorusLaurentExpansion

namespace GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

theorem Rt_left_equivariant {H : Type} [Group H] (c : H → ℂ) (U : H → Prop) {Ψ : H → ℂ} (h : ∀ y g, U y → Ψ (y * g) = c y * Ψ g) (x : H) :
    ∀ y g, U y → RightTranslationMap₂ x Ψ (y * g) = c y * RightTranslationMap₂ x Ψ g := by
  intro y g hy; simp only [rightTranslationMap_apply₂, mul_assoc]; exact h y _ hy

theorem Tw_left_equivariant {H : Type} [Group H] (c : H → ℂ) (U : H → Prop) {Ψ : H → ℂ} (h : ∀ y g, U y → Ψ (y * g) = c y * Ψ g) (w : H →₀ ℂ) :
    ∀ y g, U y → RightTranslateSum₂ w Ψ (y * g) = c y * RightTranslateSum₂ w Ψ g := by
  intro y g hy
  simp only [Tw_apply, Finsupp.sum, Finset.mul_sum, mul_assoc]
  exact Finset.sum_congr rfl fun x _ => by rw [h y _ hy]; ring

theorem rightTranslateSum_pow_equivariant {H : Type} [Group H] (c : H → ℂ) (U : H → Prop) {Ψ : H → ℂ} (h : ∀ y g, U y → Ψ (y * g) = c y * Ψ g) (w : H →₀ ℂ) (r : ℕ) :
    ∀ y g, U y → (RightTranslateSum₂ w ^ r) Ψ (y * g) = c y * (RightTranslateSum₂ w ^ r) Ψ g := by
  induction r with
  | zero => simpa using h
  | succ r ih => rw [pow_succ']; exact Tw_left_equivariant c U ih w

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem iter (hb : St_bas) (hc : St_cmp) (hp : St_psi) (hm : St_mat) (hg : St_g1) (v : Pl k) (i : ℕ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    {t : v.adicCompletion k} (ht : ‖t‖ < 1) {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hty : ∀ y g, Uni y → F (y * g) = psi (ev v (sup i y)) * F g)
    (w : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (hw : ∀ x ∈ w.support, ∃ κ' ∈ PrincipalCongruenceSubgroup₉ v n t, x = κ' * dg (DiagonalPowerEntries n i ϖ 1)) (hw1 : (w.sum fun _ a => a) = 1)
    (κ : GL (Fin n) (v.adicCompletion k)) (hlev : ∀ r, ∀ κ' ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ g, (RightTranslateSum₂ w ^ r) (RightTranslationMap₂ κ F) (g * κ') = (RightTranslateSum₂ w ^ r) (RightTranslationMap₂ κ F) g)
    (s : Fin n → (v.adicCompletion k)ˣ) (j₀ : ℕ)
    (hj : ∀ a b : Fin n, a.val = i → b.val = i + 1 → ‖(s a).val‖ * ‖((s b)⁻¹ : (v.adicCompletion k)ˣ).val‖ * ‖ϖ.val‖ ^ j₀ ≤ 1) (r : ℕ) :
    ∀ j ≥ j₀, (RightTranslateSum₂ w ^ r) (RightTranslationMap₂ κ F) (dg (s * DiagonalPowerEntries n i ϖ j)) = F (dg (s * DiagonalPowerEntries n i ϖ (j + r)) * κ) := by
  obtain ⟨w0, w1⟩ := nrm_lt hb v hϖ
  induction r with
  | zero => intro j _; simp
  | succ r ih =>
    intro j hjj
    rw [pow_succ', Module.End.mul_apply, Tw_apply]
    have h1 : ∀ x ∈ w.support, w x * (RightTranslateSum₂ w ^ r) (RightTranslationMap₂ κ F) (dg (s * DiagonalPowerEntries n i ϖ j) * x) = w x * F (dg (s * DiagonalPowerEntries n i ϖ (j + (r + 1))) * κ) := by
      intro x hx
      obtain ⟨κ', hκ', rfl⟩ := hw x hx
      rw [← mul_assoc, shift hb hc hp hm hg v i hϖ ht (rightTranslateSum_pow_equivariant _ _ (Rt_left_equivariant _ _ hty κ) w r) (hlev r) s j (fun a b ha hb' => ?_) hκ', ih (j + 1) (by omega)]
      · rw [show j + 1 + r = j + (r + 1) by ring]
      · refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one w0.le w1.le hjj) (by positivity)) (hj a b ha hb')
    rw [Finsupp.sum, Finset.sum_congr rfl h1, ← Finset.sum_mul]
    have : ∑ x ∈ w.support, w x = 1 := hw1
    rw [this, one_mul]

theorem loc (hb : St_bas) (hc : St_cmp) (hp : St_psi) (hm : St_mat) (hg : St_g1) (v : Pl k) (i : ℕ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    {t : v.adicCompletion k} (ht : ‖t‖ < 1) {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hty : ∀ y g, Uni y → F (y * g) = psi (ev v (sup i y)) * F g)
    (w : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (hw : ∀ x ∈ w.support, ∃ κ' ∈ PrincipalCongruenceSubgroup₉ v n t, x = κ' * dg (DiagonalPowerEntries n i ϖ 1)) (hw1 : (w.sum fun _ a => a) = 1)
    (κ : GL (Fin n) (v.adicCompletion k)) (hlev : ∀ r, ∀ κ' ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ g, (RightTranslateSum₂ w ^ r) (RightTranslationMap₂ κ F) (g * κ') = (RightTranslateSum₂ w ^ r) (RightTranslationMap₂ κ F) g)
    (p : ℂ[X]) (hp0 : ∑ r ∈ Finset.range (p.natDegree + 1), p.coeff r • (RightTranslateSum₂ w ^ r) (RightTranslationMap₂ κ F) = 0)
    (s : Fin n → (v.adicCompletion k)ˣ) (j₀ : ℕ)
    (hj : ∀ a b : Fin n, a.val = i → b.val = i + 1 → ‖(s a).val‖ * ‖((s b)⁻¹ : (v.adicCompletion k)ˣ).val‖ * ‖ϖ.val‖ ^ j₀ ≤ 1) :
    ∀ j ≥ j₀, ∑ r ∈ Finset.range (p.natDegree + 1), p.coeff r * F (dg (s * DiagonalPowerEntries n i ϖ (j + r)) * κ) = 0 := by
  intro j hjj
  have := congrFun hp0 (dg (s * DiagonalPowerEntries n i ϖ j))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  rw [← this]
  exact Finset.sum_congr rfl fun r _ => by rw [iter hb hc hp hm hg v i hϖ ht hty w hw hw1 κ hlev s j₀ hj r j hjj]

end GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.Proofs₂.TorusLaurentExpansion

namespace GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem addChar_eq_of_norm_sub_le_one (hb : St_bas) (hp : St_psi) (v : Pl k) (x y : v.adicCompletion k) (h : ‖x - y‖ ≤ 1) : psi (ev v x) = psi (ev v y) := by
  have := psi_close hb hp v 1 x y (by rw [map_one, norm_one, one_mul]; exact h)
  simpa using this

theorem sup_diff (hb : AdeleComponentProperties k) (v : Pl k) (p : ℕ) (τ τ' : Fin n → (v.adicCompletion k)ˣ) (Y Y' : GL (Fin n) (v.adicCompletion k)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a b : Fin n, p ≤ a.val → a.val + 1 = b.val → ‖(τ a).val * Y.val a b * ((τ b)⁻¹ : (v.adicCompletion k)ˣ).val -
      (τ' a).val * Y'.val a b * ((τ' b)⁻¹ : (v.adicCompletion k)ˣ).val‖ ≤ ε) :
    ‖sup p (dg τ * Y * (dg τ)⁻¹) - sup p (dg τ' * Y' * (dg τ')⁻¹)‖ ≤ ε := by
  unfold sup
  rw [← Finset.sum_sub_distrib]
  refine norm_sum_le_adicCompletion₂ hb v _ _ hε fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine norm_sum_le_adicCompletion₂ hb v _ _ hε fun b _ => ?_
  by_cases hab : p ≤ a.val ∧ a.val + 1 = b.val
  · rw [if_pos hab, if_pos hab, diagonal_conj_apply₄, diagonal_conj_apply₄]; exact h a b hab.1 hab.2
  · rw [if_neg hab, if_neg hab, sub_self, norm_zero]; exact hε

theorem low_of (hm : St_mat) {R : Type} [CommRing R] {l : GL (Fin n) R} (h : Uni (transposeInverse₃ l)) (a b : Fin n) (hab : a ≤ b) :
    l.val a b = (if a = b then 1 else 0) ∧ l.inv a b = if a = b then 1 else 0 := by
  have h1 := uni_inv hm h b a hab
  have h2 := h b a hab
  have e1 : ((transposeInverse₃ l)⁻¹).val b a = l.val a b := rfl
  have e2 : (transposeInverse₃ l).val b a = l.inv a b := rfl
  rw [e1] at h1; rw [e2] at h2
  constructor
  · rw [h1]; simp [eq_comm]
  · rw [h2]; simp [eq_comm]

theorem low_Kl (hm : St_mat) (v : Pl k) {t : v.adicCompletion k} {l : GL (Fin n) (v.adicCompletion k)} (h : Uni (transposeInverse₃ l)) (hl : l ∈ KO v n)
    (ht : ∀ a b : Fin n, b < a → ‖l.val a b‖ ≤ ‖t‖) : l ∈ PrincipalCongruenceSubgroup₉ v n t := by
  refine ⟨hl, fun a b => ?_⟩
  rw [Matrix.sub_apply, Matrix.one_apply]
  rcases lt_or_ge b a with hab | hab
  · rw [if_neg (ne_of_gt hab), sub_zero]; exact ht a b hab
  · rw [(low_of hm h a b hab).1, sub_self, norm_zero]; exact norm_nonneg _

theorem le1 (hb : St_bas) (v : Pl k) (z : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (hz : ∀ a b, ‖(z - 1) a b‖ ≤ 1) (a b : Fin n) : ‖z a b‖ ≤ 1 := by
  have e : z a b = (z - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by simp
  rw [e]
  refine (((hb k).nrm v _).2.2 _).2.trans (max_le (hz a b) ?_)
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem lowerUnipotent_conj_diagonal (hb : St_bas) (hc : St_cmp) (hm : St_mat) (v : Pl k) {t : v.adicCompletion k} {l : GL (Fin n) (v.adicCompletion k)} (h : Uni (transposeInverse₃ l)) (hl : l ∈ KO v n)
    (ht : ∀ a b : Fin n, b < a → ‖l.val a b‖ ≤ ‖t‖) (τ : Fin n → (v.adicCompletion k)ˣ)
    (hτ : ∀ a b : Fin n, b < a → ‖(τ a).val‖ * ‖((τ b)⁻¹ : (v.adicCompletion k)ˣ).val‖ ≤ 1) : dg τ * l * (dg τ)⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t := by
  have hk := ((hc k n).ko v l).1 hl
  have key : ∀ (z : GL (Fin n) (v.adicCompletion k)) (B : ℝ), 0 ≤ B → (∀ a b : Fin n, a ≤ b → z.val a b = if a = b then 1 else 0) → (∀ a b : Fin n, b < a → ‖z.val a b‖ ≤ B) →
      ∀ a b, ‖((dg τ * z * (dg τ)⁻¹).val - 1) a b‖ ≤ B := by
    intro z B hB h1 h2 a b
    rw [Matrix.sub_apply, Matrix.one_apply, diagonal_conj_apply₄]
    rcases lt_or_ge b a with hab | hab
    · rw [if_neg (ne_of_gt hab), sub_zero, norm_mul, norm_mul]
      calc _ = (‖(τ a).val‖ * ‖((τ b)⁻¹ : (v.adicCompletion k)ˣ).val‖) * ‖z.val a b‖ := by ring
        _ ≤ 1 * B := mul_le_mul (hτ a b hab) (h2 a b hab) (norm_nonneg _) zero_le_one
        _ = B := one_mul _
    · rw [h1 a b hab]
      split_ifs with e
      · subst e; simp [hB]
      · simp [hB]
  have e : (dg τ * l * (dg τ)⁻¹).inv = (dg τ * l⁻¹ * (dg τ)⁻¹).val := by
    have : (dg τ * l * (dg τ)⁻¹)⁻¹ = dg τ * l⁻¹ * (dg τ)⁻¹ := by group
    rw [← this]; rfl
  refine ⟨((hc k n).ko v _).2 fun a b => ⟨le1 hb v _ (key l 1 zero_le_one (fun a b h' => (low_of hm h a b h').1) fun a b _ => (hk a b).1) a b, ?_⟩,
    key l ‖t‖ (norm_nonneg _) (fun a b h' => (low_of hm h a b h').1) ht⟩
  rw [e]
  exact le1 hb v _ (key l⁻¹ 1 zero_le_one (fun a b h' => (low_of hm h a b h').2) fun a b _ => (hk a b).2) a b

end GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

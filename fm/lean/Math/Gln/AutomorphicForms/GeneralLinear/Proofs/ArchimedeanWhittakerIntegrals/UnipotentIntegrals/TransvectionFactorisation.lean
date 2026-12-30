import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.MatrixNormLowerBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
open GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth

theorem gm_eq (g : GL (Fin n) 𝕜) {M : Mx n 𝕜} (h : g.val = of M) : gm M = g := by
  have hu : IsUnit (of M) := h ▸ g.isUnit
  apply Units.ext; rw [gm_val' _ hu, h]

theorem isUnit_Au (j : ℕ) (hn : j + 2 ≤ n) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) (hp : p.1 ≠ 0) : IsUnit (of (Au j p : Mx n 𝕜)) := by
  have hv := (isUnit_Av_and_prod_diag_eq j hn p hp).1
  have es : (of (RotatedFirstRowMatrix j p) : Matrix (Fin n) (Fin n) 𝕜) = (of (Au j p)).submatrix (finRotate n) (finRotate n) := rfl
  rw [Matrix.isUnit_iff_isUnit_det] at hv ⊢
  rwa [es, Matrix.det_submatrix_equiv_self] at hv

theorem tvM (p q : ℕ) (hp : p < n) (hq : q < n) (hpq : p ≠ q) (r : 𝕜) :
    (of (fun i k : Fin n => if i = k then 1 else if i.val = p ∧ k.val = q then r else 0) : Matrix (Fin n) (Fin n) 𝕜) =
      transvection ⟨p, hp⟩ ⟨q, hq⟩ r := by
  ext a b
  simp only [of_apply, transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    have : ¬((⟨p, hp⟩ : Fin n) = a ∧ (⟨q, hq⟩ : Fin n) = a) := by
      rintro ⟨h1, h2⟩; exact hpq (Fin.ext_iff.1 (h1.trans h2.symm))
    simp [this]
  · simp [hab, Fin.ext_iff, eq_comm]

theorem transvectionUnit_val₂ (p q : ℕ) (hp : p < n) (hq : q < n) (hpq : p ≠ q) (r : 𝕜) :
    (tv p q r : GL (Fin n) 𝕜).val = transvection ⟨p, hp⟩ ⟨q, hq⟩ r := by
  have hu : IsUnit (of (fun i k : Fin n => if i = k then 1 else if i.val = p ∧ k.val = q then r else 0) : Matrix (Fin n) (Fin n) 𝕜) := by
    rw [tvM p q hp hq hpq, Matrix.isUnit_iff_isUnit_det, det_transvection_of_ne _ _ (fun h => hpq (Fin.ext_iff.1 h))]
    exact isUnit_one
  unfold tv; rw [gm_val' _ hu, tvM p q hp hq hpq]

theorem transvectionUnit_zero₂ (p q : ℕ) (hp : p < n) (hq : q < n) (hpq : p ≠ q) : (tv p q 0 : GL (Fin n) 𝕜) = 1 := by
  apply Units.ext; rw [transvectionUnit_val₂ p q hp hq hpq]; simp [transvection]

theorem transvectionUnit_inv (p q : ℕ) (hp : p < n) (hq : q < n) (hpq : p ≠ q) (r : 𝕜) : (tv p q r : GL (Fin n) 𝕜)⁻¹ = tv p q (-r) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  rw [Units.val_mul, transvectionUnit_val₂ p q hp hq hpq, transvectionUnit_val₂ p q hp hq hpq,
    transvection_mul_transvection_same _ _ (fun h => hpq (Fin.ext_iff.1 h))]
  simp [transvection]

theorem continuous_transvectionUnit₂ (p q : ℕ) (hp : p < n) (hq : q < n) (hpq : p ≠ q) : Continuous fun r : 𝕜 => (tv p q r : GL (Fin n) 𝕜) := by
  rw [Units.continuous_iff]
  have h : ∀ c : 𝕜, Continuous fun r : 𝕜 => (transvection ⟨p, hp⟩ ⟨q, hq⟩ (c * r) : Matrix (Fin n) (Fin n) 𝕜) := by
    intro c
    refine continuous_pi fun a => continuous_pi fun b => ?_
    simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> fun_prop
  constructor
  · have := h 1
    simp only [one_mul] at this
    exact this.congr fun r => (transvectionUnit_val₂ p q hp hq hpq r).symm
  · refine (h (-1)).congr fun r => ?_
    show _ = ((tv p q r : GL (Fin n) 𝕜)⁻¹).val
    rw [transvectionUnit_inv p q hp hq hpq, transvectionUnit_val₂ p q hp hq hpq]; simp

theorem transvection_factorisation_aux (p q : ℕ) (hp : p < n) (hq : q < n) (hpq : p ≠ q) (s : 𝕜) (g : GL (Fin n) 𝕜) (R : ℝ) (hR : HasEntriesBoundedBy R g) :
    HasEntriesBoundedBy ((1 + ‖s‖) * R) (tv p q s * g) := by
  have hs := norm_nonneg s
  have key : ∀ x y : 𝕜, ‖x‖ ≤ R → ‖y‖ ≤ R → ∀ c : 𝕜, ‖c‖ = ‖s‖ → ‖x + c * y‖ ≤ (1 + ‖s‖) * R := by
    intro x y hx hy c hc
    calc ‖x + c * y‖ ≤ ‖x‖ + ‖c‖ * ‖y‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ R + ‖s‖ * R := by rw [hc]; gcongr
      _ = _ := by ring
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR ⟨p, hp⟩ ⟨p, hp⟩).1
  have k2 : ∀ x : 𝕜, ‖x‖ ≤ R → ‖x‖ ≤ (1 + ‖s‖) * R := fun x hx => by nlinarith
  intro a b
  constructor
  · rw [Units.val_mul, transvectionUnit_val₂ p q hp hq hpq]
    by_cases ha : a = ⟨p, hp⟩
    · subst ha; rw [transvection_mul_apply_same]; exact key _ _ (hR _ _).1 (hR _ _).1 _ rfl
    · rw [transvection_mul_apply_of_ne _ _ _ _ ha]; exact k2 _ (hR _ _).1
  · show ‖(g.inv * ((tv p q s : GL (Fin n) 𝕜)⁻¹).val) a b‖ ≤ _
    rw [transvectionUnit_inv p q hp hq hpq, transvectionUnit_val₂ p q hp hq hpq]
    by_cases hb : b = ⟨q, hq⟩
    · subst hb; rw [mul_transvection_apply_same]; exact key _ _ (hR _ _).2 (hR _ _).2 _ (norm_neg s)
    · rw [mul_transvection_apply_of_ne _ _ _ _ hb]; exact k2 _ (hR _ _).2

theorem cons_val {q : ℕ} (x : 𝕜) (y : Fin q → 𝕜) (i : Fin (q + 1)) :
    (Fin.cons x y : Fin (q + 1) → 𝕜) i = if h : i.val = 0 then x else y ⟨i.val - 1, by omega⟩ := by
  refine Fin.cases ?_ (fun k => ?_) i <;> simp

theorem uj_cons_eq_uj_succ_mul_tv (j : ℕ) (hn : j + 3 ≤ n) (h : n - 2 - j = (n - 2 - (j + 1)) + 1) (t s : 𝕜) (ht : t ≠ 0) (y : Fin (n - 2 - (j + 1)) → 𝕜) :
    (uj j t (fun i => (Fin.cons (t * s) y : Fin ((n - 2 - (j + 1)) + 1) → 𝕜) (Fin.cast h i)) : GL (Fin n) 𝕜) =
      uj (j + 1) t y * tv 0 (j + 2) s := by
  refine gm_eq _ ?_
  rw [Units.val_mul, transvectionUnit_val₂ 0 (j + 2) (by omega) (by omega) (by omega), uj_eq_gm_firstRowMatrix (j + 1) (t, y),
    gm_val' _ (isUnit_Au (j + 1) (by omega) (t, y) ht)]
  ext a b
  by_cases hb : b = ⟨j + 2, by omega⟩
  · subst hb
    rw [mul_transvection_apply_same]
    simp only [of_apply, Au, cons_val]
    by_cases ha : a.val = 0
    · simp [ha, mul_comm]
    · have : a ≠ ⟨0, by omega⟩ := fun e => ha (by rw [e])
      simp [ha, this]
  · rw [mul_transvection_apply_of_ne _ _ _ _ hb]
    have hb2 : b.val ≠ j + 2 := fun e => hb (Fin.ext e)
    simp only [of_apply, Au, cons_val]
    by_cases ha : a.val = 0
    · simp only [ha, if_true]
      by_cases hb0 : b.val = 0
      · simp [hb0]
      · simp only [hb0, if_false]
        by_cases h3 : j + 1 + 2 ≤ b.val
        · have h4 : j + 2 ≤ b.val := by omega
          have h5 : b.val - (j + 2) ≠ 0 := by omega
          simp only [h3, h4, dif_pos, Fin.val_cast, h5, dif_neg, not_false_eq_true]
          congr 1
        · have h4 : ¬ j + 2 ≤ b.val := by omega
          simp [h3, h4]
    · simp [ha]

end GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep

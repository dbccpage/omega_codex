import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.EntireFunctions.AffineSubstitution
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentCoordinates

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetUnipotentFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

abbrev T (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}
abbrev J (n₁ n₂ : ℕ) : Type := (T n₁ ⊕ T n₂) ⊕ (Fin n₂ × Fin n₁)
abbrev Z (n₁ n₂ : ℕ) : Type := ((T n₁ → ℝ) × (T n₂ → ℝ)) × (Fin n₂ → Fin n₁ → ℝ)

theorem mp_curry (μ : Measure ℝ) [SigmaFinite μ] (a b : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin a) (Fin b) ℝ) (Measure.pi fun _ : Fin a × Fin b => μ) (muM μ a b) := by
  have h : MeasurePreserving (MeasurableEquiv.curry (Fin a) (Fin b) ℝ).symm (muM μ a b) (Measure.pi fun _ : Fin a × Fin b => μ) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).symm.measurable, ?_⟩
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [MeasurableEquiv.map_apply]
    have : (MeasurableEquiv.curry (Fin a) (Fin b) ℝ).symm ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
      ext v; simp [MeasurableEquiv.coe_curry_symm, Prod.forall]
    rw [this, muM, Measure.pi_pi]; simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  exact h.symm _

variable {n₁ n₂ : ℕ}

def Q (n₁ n₂ : ℕ) : (J n₁ n₂ → ℝ) ≃ᵐ Z n₁ n₂ :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : J n₁ n₂ => ℝ)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : T n₁ ⊕ T n₂ => ℝ)).prodCongr (MeasurableEquiv.curry (Fin n₂) (Fin n₁) ℝ))

theorem mp_Q (μ : Measure ℝ) [SigmaFinite μ] : MeasurePreserving (Q n₁ n₂) (Measure.pi fun _ => μ)
    (((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)).prod (muM μ n₂ n₁)) := by
  have h1 := measurePreserving_sumPiEquivProdPi (X := fun _ : J n₁ n₂ => ℝ) (fun _ => μ)
  have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : T n₁ ⊕ T n₂ => ℝ) (fun _ => μ)
  exact (h2.prod (mp_curry μ n₂ n₁)).comp h1

def Y (u : J n₁ n₂ → ℝ) : GL (Fin n₂) ℝ := nN fun p => u (Sum.inl (Sum.inr p))
def U (u : J n₁ n₂ → ℝ) : Matrix (Fin n₂) (Fin n₁) ℝ := of fun c b => u (Sum.inr (c, b))
def ac (g : (J n₁ n₂ → ℝ) → GL (Fin n₂) ℝ) (u : J n₁ n₂ → ℝ) : J n₁ n₂ → ℝ :=
  Sum.elim (fun k => u (Sum.inl k)) (fun q => ((g u).val * U u) q.1 q.2)

theorem Y_cont : Continuous (Y : (J n₁ n₂ → ℝ) → GL (Fin n₂) ℝ) :=
  GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_cont.comp (continuous_pi fun _ => continuous_apply _)
theorem Y_ac (g) (u : J n₁ n₂ → ℝ) : Y (ac g u) = Y u := rfl
theorem U_ac (g) (u : J n₁ n₂ → ℝ) : U (ac g u) = (g u).val * U u := rfl
theorem ext_J {u u' : J n₁ n₂ → ℝ} (h1 : ∀ k, u (Sum.inl k) = u' (Sum.inl k)) (h2 : U u = U u') : u = u' := by
  funext i
  rcases i with k | ⟨c, b⟩
  · exact h1 k
  · exact congrFun (congrFun h2 c) b

theorem ac_cont (g : (J n₁ n₂ → ℝ) → GL (Fin n₂) ℝ) (hg : Continuous g) : Continuous (ac g) := by
  refine continuous_pi fun i => ?_
  rcases i with k | ⟨c, b⟩
  · exact continuous_apply _
  · show Continuous fun u => ((g u).val * U u) c b
    simp only [Matrix.mul_apply]
    refine continuous_finsetSum _ fun d _ => ?_
    exact ((Units.continuous_val.comp hg).matrix_elem c d).mul (continuous_apply _)

def ShE (n₁ n₂ : ℕ) : (J n₁ n₂ → ℝ) ≃ᵐ (J n₁ n₂ → ℝ) where
  toFun := ac Y
  invFun := ac fun u => (Y u)⁻¹
  left_inv u := by
    refine ext_J (fun _ => rfl) ?_
    rw [U_ac, U_ac, Y_ac, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  right_inv u := by
    refine ext_J (fun _ => rfl) ?_
    rw [U_ac, U_ac, Y_ac, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  measurable_toFun := (ac_cont _ Y_cont).measurable
  measurable_invFun := (ac_cont _ Y_cont.inv).measurable

def rk : J n₁ n₂ → ℕ := Sum.elim (fun _ => 0) fun q => n₂ - q.1.val

theorem ac_sub (u : J n₁ n₂ → ℝ) (a : Fin n₂) (b : Fin n₁) :
    ac Y u (Sum.inr (a, b)) - u (Sum.inr (a, b)) = ∑ c, if a < c then (Y u).val a c * u (Sum.inr (c, b)) else 0 := by
  show ((Y u).val * U u) a b - _ = _
  have hs : u (Sum.inr (a, b)) = ∑ c, if c = a then u (Sum.inr (c, b)) else 0 := by simp
  rw [Matrix.mul_apply, sub_eq_iff_eq_add, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : a < c
  · rw [if_pos h, if_neg (ne_of_gt h), add_zero]; rfl
  · have hY : (Y u).val a c = if a = c then 1 else 0 := GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_uni _ a c (not_lt.1 h)
    rw [if_neg h, zero_add, hY]
    by_cases h' : a = c
    · subst h'; simp [U]
    · rw [if_neg h', if_neg (Ne.symm h'), zero_mul]

theorem mp_Sh (μ : Measure ℝ) (hμ : μ.IsAddHaarMeasure) : MeasurePreserving (ShE n₁ n₂) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have h := GeneralLinearForms.Proofs₂.ArchimedeanShearInvariance.main ℝ μ hμ (J n₁ n₂) rk (fun _ => 1) (fun i u => ac Y u i - u i) (fun _ => Or.inl rfl)
    (fun i => ((continuous_apply i).comp (ac_cont _ Y_cont)).measurable.sub (measurable_pi_apply i)) ?_
  · have e : (fun (u : J n₁ n₂ → ℝ) i => (1 : ℝ) * u i + (ac Y u i - u i)) = ShE n₁ n₂ := by
      funext u i; rw [one_mul, add_sub_cancel]; rfl
    rwa [e] at h
  · intro i u u' hu
    rcases i with k | ⟨a, b⟩
    · show u _ - u _ = u' _ - u' _
      rw [sub_self, sub_self]
    · rw [ac_sub, ac_sub]
      have hY : Y u = Y u' := by
        unfold Y; congr 1; funext p
        exact hu _ (by show 0 < n₂ - a.val; omega)
      rw [hY]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : a < c
      · rw [if_pos h, if_pos h, hu (Sum.inr (c, b)) (by show n₂ - c.val < n₂ - a.val; have := c.2; have : a.val < c.val := h; omega)]
      · rw [if_neg h, if_neg h]

end GeneralLinearForms.Proofs₂.JacquetUnipotentFactorization

import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.PartialSeminormBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Uniqueness.TranslatedFamilyContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionInStagesFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.LeviFunctionalBound GeneralLinearForms.Proofs₂.CellWordDerivatives GeneralLinearForms.Proofs₂.JacquetIntegralConvergence

variable {n₁ n₂ : ℕ}

theorem ctk (hl : ArchimedeanWhittaker.St_lam) (lst : JacquetFunctionals.ExponentListShiftRules) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (n : ℕ) (L : List CharacterEntry) :
    ∃ (N : ℕ) (C : ℝ), ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L, ∀ B, PBk N φ B → ‖lam μ 1 L φ‖ ≤ C * B := by
  have H := hl ℝ μ n 1 hμ one_ne_zero
  obtain ⟨N, C, h⟩ := H.cts L 0
  refine ⟨N, C, fun φ hφ B hB => ?_⟩
  have e : NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) (auxiliaryItem₄ L (0 : Fin n → ℂ)) = NormalisedPrincipalSeries L :=
    (lst n L 0 0 0 0).2.2.2.2.2.2 ℝ (auxiliaryItem₄ L (0 : Fin n → ℂ)) (fun i hi => by
      have := (lst n L 0 0 0 0).2.1 ⟨i, hi⟩
      simpa using this)
  rw [H.nrm L]
  exact h 0 (by simp) φ (by rw [e]; exact hφ) B hB

theorem P2_zero (μ : Measure ℝ) (L₂ : List CharacterEntry) (g : GL (Fin (n₁ + n₂)) ℝ) : P2 μ L₂ (0 : GL (Fin (n₁ + n₂)) ℝ → ℂ) g = 0 := by
  unfold ArchimedeanRankinSelberg.P2
  have : (fun m₂ : GL (Fin n₂) ℝ => (0 : GL (Fin (n₁ + n₂)) ℝ → ℂ) (bl (1 : GL (Fin n₁) ℝ) m₂ * g) * mp m₂.val.det ((n₁ : ℂ) / 2)) = 0 := by
    funext m; simp
  rw [this, map_zero]

def PartialFunctionalLinearMap (μ : Measure ℝ) (L₂ : List CharacterEntry) (g : GL (Fin (n₁ + n₂)) ℝ) : (GL (Fin (n₁ + n₂)) ℝ → ℂ) →ₗ[ℂ] ℂ where
  toFun h := P2 μ L₂ h g
  map_add' G G' := by simpa using P2_lin μ L₂ 1 G G' g
  map_smul' c G := by simpa [P2_zero] using P2_lin μ L₂ c G 0 g

theorem PL_apply_eq_P2 (μ : Measure ℝ) (L₂ : List CharacterEntry) (g : GL (Fin (n₁ + n₂)) ℝ) (h) : PartialFunctionalLinearMap μ L₂ g h = P2 μ L₂ h g := rfl

theorem p2b (hl : ArchimedeanWhittaker.St_lam) (lst : JacquetFunctionals.ExponentListShiftRules) (rs : St_rs2) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (L₁ L₂ : List CharacterEntry) (h₁ : L₁.length = n₁) (h₂ : L₂.length = n₂) :
    ∃ (N : ℕ) (K : ℝ) (r : ℕ), ∀ h ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), ∀ B, PBk N h B → ∀ (g : GL (Fin (n₁ + n₂)) ℝ) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g →
      ‖P2 μ L₂ h g‖ ≤ K * C ^ r * B := by
  obtain ⟨N, Cl, hC⟩ := ctk hl lst μ hμ n₂ L₂
  obtain ⟨A, r, hA⟩ := (rs n₁ n₂ L₁ L₂ h₁ h₂).2 N
  refine ⟨N, Cl * A, r, fun h hh B hB g C hC1 hg => ?_⟩
  have := hC _ (((rs n₁ n₂ L₁ L₂ h₁ h₂).1 h hh).2.1 g) _ (hA h hh B hB g C hC1 hg)
  calc ‖P2 μ L₂ h g‖ ≤ Cl * (A * C ^ r * B) := this
    _ = _ := by ring

theorem fld_true {n : ℕ} (a b : Fin n) (h : GL (Fin n) ℝ → ℂ) : fld (a, b, true) h = 0 := by
  funext x
  simp [fld, lie]

theorem sum_q {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (P : Fin n × Fin n × Bool → ℂ) :
    ∑ q : Fin n × Fin n × Bool, (cf q A : ℂ) * P q =
      ∑ a, ∑ b, (((RCLike.re (A a b) : ℝ) : ℂ) * P (a, b, false) + ((RCLike.im (A a b) : ℝ) : ℂ) * P (a, b, true)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  simp [cf]

theorem core (hl : ArchimedeanWhittaker.St_lam) (lst : JacquetFunctionals.ExponentListShiftRules) (k1b : JacquetFunctionals.LieDerivativeRules) (k1d : JacquetFunctionals.InducedSpaceStability) (k3 : JacquetFunctionals.SmoothNormPolynomialGrowth) (k6 : JacquetFunctionals.FirstOrderTaylorSmoothNorm) (smo : JacquetFunctionals.SmoothOfTaylorClosedFamily) (rs : St_rs2)
    (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (L₁ L₂ : List CharacterEntry) (h₁ : L₁.length = n₁) (h₂ : L₂.length = n₂) (h) (hh : h ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂)) :
    Sm (P2 μ L₂ h) ∧ ∀ p, fld p (P2 μ L₂ h) = P2 μ L₂ (fld p h) := by
  refine smo ℝ (n₁ + n₂) {h // h ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂)} (fun i => P2 μ L₂ i.1)
    (fun i p => ⟨fld p i.1, (k1d ℝ _ _ i.1 i.1 i.2 i.2).2.1 _⟩) ?_ ?_ ⟨h, hh⟩
  · intro _ i a b
    funext g
    simp only [fld_true]
    exact P2_zero μ L₂ g
  · rintro ⟨h, hh⟩ g
    obtain ⟨N, K, r, hb⟩ := p2b hl lst rs μ hμ L₁ L₂ h₁ h₂
    obtain ⟨A, δ, hδ, h6⟩ := k6 ℝ (n₁ + n₂) (L₁ ++ L₂) 0 N
    obtain ⟨_, _, h3⟩ := k3 ℝ (n₁ + n₂) (L₁ ++ L₂) 0 (N + 2)
    have nr := GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula.nr_self (n₁ + n₂) (L₁ ++ L₂)
    obtain ⟨B, hB⟩ := (h3 _ nr h hh).1
    obtain ⟨C, hC⟩ := exists_entryBound₃ g
    have hC' : HasEntriesBoundedBy (max C 1) g := fun a b => ⟨(hC a b).1.trans (le_max_left _ _), (hC a b).2.trans (le_max_left _ _)⟩
    set nn : ℝ := ((n₁ + n₂ : ℕ) : ℝ) with hnn
    have hn0 : 0 ≤ nn := Nat.cast_nonneg _
    refine ⟨K * (max C 1) ^ r * A * B, δ / (nn * nn + 1), by positivity, fun y hy => ?_⟩
    set ε : ℝ := ∑ a, ∑ b, ‖(y.val - 1) a b‖ with hε
    have e0 : 0 ≤ ε := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _
    have e1 : ε ≤ δ := by
      have : ε ≤ ∑ _a : Fin (n₁ + n₂), ∑ _b : Fin (n₁ + n₂), δ / (nn * nn + 1) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hy a b
      refine this.trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hnn, ← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hn0 hn0]
    have e2 : ∀ a b, ‖(y.val - 1) a b‖ ≤ ε := fun a b =>
      (Finset.single_le_sum (f := fun b => ‖(y.val - 1) a b‖) (fun b _ => norm_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, ‖(y.val - 1) a b‖) (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _) (Finset.mem_univ a))
    have hk := h6 _ nr h hh B y ε e0 e1 e2 hB
    have hkm : (fun x => h (x * y) - h x - li (y.val - 1) h x) ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂) := by
      have a1 := (k1d ℝ _ _ h h hh hh).2.2.2.2 y
      have a2 := (k1d ℝ _ _ h h hh hh).2.1 (y.val - 1)
      have a3 := (k1d ℝ _ _ h _ hh a1).1 (-1)
      have a4 := (k1d ℝ _ _ _ _ a2 a3).1 (-1)
      convert a4 using 1
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have fin := hb _ hkm _ hk g (max C 1) (le_max_right _ _) hC'
    have id1 : P2 μ L₂ h (g * y) - P2 μ L₂ h g - ∑ a, ∑ b, (((RCLike.re ((y.val - 1) a b) : ℝ) : ℂ) * P2 μ L₂ (fld (a, b, false) h) g +
        ((RCLike.im ((y.val - 1) a b) : ℝ) : ℂ) * P2 μ L₂ (fld (a, b, true) h) g) = P2 μ L₂ (fun x => h (x * y) - h x - li (y.val - 1) h x) g := by
      rw [← sum_q (y.val - 1) (fun q => P2 μ L₂ (fld q h) g)]
      have ek : (fun x => h (x * y) - h x - li (y.val - 1) h x) = (fun x => h (x * y)) - h - ∑ q : Fin (n₁ + n₂) × Fin (n₁ + n₂) × Bool, (cf q (y.val - 1) : ℂ) • fld q h := by
        rw [← li_eq_sum_cf_smul_fld k1b hh.1]; rfl
      rw [ek, ← PL_apply_eq_P2 μ L₂ g (_ - _), map_sub, map_sub, map_sum]
      simp only [map_smul, smul_eq_mul, PL_apply_eq_P2]
      congr 2
      unfold ArchimedeanRankinSelberg.P2
      simp only [mul_assoc]
    rw [id1]
    calc _ ≤ K * (max C 1) ^ r * (A * ε ^ 2 * B) := fin
      _ = _ := by ring

end GeneralLinearForms.Proofs₂.InductionInStagesFunctional

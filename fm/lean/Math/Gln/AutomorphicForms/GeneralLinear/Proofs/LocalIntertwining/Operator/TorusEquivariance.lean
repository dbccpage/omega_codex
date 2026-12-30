import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.InducedCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis

section
variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem nf_eq (μ : Measure (v.adicCompletion k)) (i : ℕ) (χ : ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) (j : ℤ) (ℓ : ℂ)
    (h : IsNormalisedIntertwiningValue v μ i χ F g j ℓ) : NormalisedIntertwiningOperator v μ i χ F g = ℓ := by
  have hs : ∃ j₀, IsNormalisedIntertwiningValue v μ i χ F g j₀ (NormalisedIntertwiningOperator v μ i χ F g) := Classical.epsilon_spec (p := fun ℓ => ∃ j₀, IsNormalisedIntertwiningValue v μ i χ F g j₀ ℓ) ⟨ℓ, j, h⟩
  obtain ⟨j', h'⟩ := hs
  rw [← h' (max j j') (le_max_right _ _)]
  exact h _ (le_max_left _ _)

theorem induced_apply_diagonal_mul {L : List ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Ind (IwahoriForms.chU v L) F) (τ : Fin n → (v.adicCompletion k)ˣ) (g : GL (Fin n) (v.adicCompletion k)) :
    F (dg τ * g) = (∏ l : Fin n, ph v n L l (τ l)) * F g := by
  have := hF 1 τ g (fun a b _ => by rw [Units.val_one, one_apply])
  rw [one_mul] at this
  exact this

theorem ind_uni {L : List ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Ind (IwahoriForms.chU v L) F) (y g : GL (Fin n) (v.adicCompletion k)) (hy : Uni y) : F (y * g) = F g := by
  have hd : dg (1 : Fin n → (v.adicCompletion k)ˣ) = 1 := by
    apply Units.ext
    show (diagonal fun i => (((1 : Fin n → (v.adicCompletion k)ˣ) i : (v.adicCompletion k)ˣ) : v.adicCompletion k)) = 1
    simp
  have := hF y 1 g hy
  rw [hd, mul_one] at this
  rw [this, Finset.prod_eq_one, one_mul]
  intro l _
  simp [IwahoriForms.chU]

theorem exists_intertwining_value_unipotent_mul (Bs : AdeleComponentProperties k) (M : ReductionTheory.MatApi (v.adicCompletion k) n) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {i : ℕ} (hi : i + 1 < n) (χ : ℂ) {L : List ℂ}
    {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Ind (IwahoriForms.chU v L) F) (y g : GL (Fin n) (v.adicCompletion k)) (hy : Uni y) (j₁ : ℤ) (ℓ : ℂ) (h : IsNormalisedIntertwiningValue v μ i χ F g j₁ ℓ) :
    ∃ j, IsNormalisedIntertwiningValue v μ i χ F (y * g) j ℓ := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖y.val ⟨i, by omega⟩ ⟨i + 1, hi⟩‖ (one_lt_q (v := v))
  refine ⟨max j₁ N, fun j hj => ?_⟩
  have hc : ‖y.val ⟨i, by omega⟩ ⟨i + 1, hi⟩‖ ≤ (q v : ℝ) ^ j := by
    refine hN.le.trans ?_
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ one_lt_q.le ((le_max_right _ _).trans hj)
  have e1 : ∫ w in {w : v.adicCompletion k | ‖w‖ ≤ (q v : ℝ) ^ j}, F (sI i * uI i w * (y * g)) ∂μ = ∫ w in {w : v.adicCompletion k | ‖w‖ ≤ (q v : ℝ) ^ j}, F (sI i * uI i w * g) ∂μ := by
    rw [← shift Bs μ (fun w => F (sI i * uI i w * g)) _ _ hc]
    refine setIntegral_congr_fun (ball_meas _) fun w _ => ?_
    obtain ⟨y', hy', e⟩ := m1 M hi y hy w
    show F (sI i * uI i w * (y * g)) = F (sI i * uI i (w + _) * g)
    rw [← mul_assoc, e, mul_assoc, ind_uni hF _ _ hy']
  rw [e1, ind_uni hF _ _ hy]
  exact h j ((le_max_left _ _).trans hj)

theorem intertwining_value_smul_add (μ : Measure (v.adicCompletion k)) (i : ℕ) (χ : ℂ) (F F' : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) (z : ℂ) (j j' : ℤ) (ℓ ℓ' : ℂ)
    (hi : ∀ r : ℝ, IntegrableOn (fun w => F (sI i * uI i w * g)) {w : v.adicCompletion k | ‖w‖ ≤ r} μ) (hi' : ∀ r : ℝ, IntegrableOn (fun w => F' (sI i * uI i w * g)) {w : v.adicCompletion k | ‖w‖ ≤ r} μ)
    (h : IsNormalisedIntertwiningValue v μ i χ F g j ℓ) (h' : IsNormalisedIntertwiningValue v μ i χ F' g j' ℓ') : IsNormalisedIntertwiningValue v μ i χ (z • F + F') g (max j j') (z * ℓ + ℓ') := by
  intro m hm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add ((hi _).const_mul z) (hi' _), integral_const_mul, ← h m ((le_max_left _ _).trans hm), ← h' m ((le_max_right _ _).trans hm)]
  ring

theorem intertwining_value_diagonal_mul (μ : Measure (v.adicCompletion k)) (hsc : ∀ r : v.adicCompletion k, r ≠ 0 → μ.map (r * ·) = ENNReal.ofReal ‖r‖⁻¹ • μ) (A C : List ℂ) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hi : A.length + 1 < n)
    {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Ind (IwahoriForms.chU v (A ++ a :: b :: C)) F) (τ : Fin n → (v.adicCompletion k)ˣ) (g : GL (Fin n) (v.adicCompletion k))
    (e1 e2 : ℤ) (he1 : ‖(τ ⟨A.length, by omega⟩).val‖ = (q v : ℝ) ^ e1) (he2 : ‖(τ ⟨A.length + 1, hi⟩).val‖ = (q v : ℝ) ^ e2) (j₁ : ℤ) (ℓ : ℂ) (h : IsNormalisedIntertwiningValue v μ A.length (a / b) F g j₁ ℓ) :
    IsNormalisedIntertwiningValue v μ A.length (a / b) F (dg τ * g) (j₁ - (e2 - e1)) ((∏ l : Fin n, ph v n (A ++ b :: a :: C) l (τ l)) * ℓ) := by
  intro j hj
  have hq : (q v : ℝ) ≠ 0 := (zero_lt_one.trans one_lt_q).ne'
  set r : v.adicCompletion k := (τ ⟨A.length + 1, hi⟩).val * ((τ ⟨A.length, by omega⟩)⁻¹ : (v.adicCompletion k)ˣ).val with hr
  have hr0 : r ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hrn : ‖r‖ = (q v : ℝ) ^ (e2 - e1) := by
    rw [hr, norm_mul, Units.val_inv_eq_inv_val, norm_inv, he1, he2, zpow_sub₀ hq, div_eq_mul_inv]
  have e3 : ∫ w in {w : v.adicCompletion k | ‖w‖ ≤ (q v : ℝ) ^ j}, F (sI A.length * uI A.length w * (dg τ * g)) ∂μ =
      (∏ l : Fin n, ph v n (A ++ a :: b :: C) l ((τ ∘ Equiv.swap (⟨A.length, by omega⟩ : Fin n) ⟨A.length + 1, hi⟩) l)) *
        (((‖r‖⁻¹ : ℝ) : ℂ) * ∫ w in {w : v.adicCompletion k | ‖w‖ ≤ (q v : ℝ) ^ (j + (e2 - e1))}, F (sI A.length * uI A.length w * g) ∂μ) := by
    rw [zpow_add₀ hq, ← hrn, ← scale μ r hr0 (hsc r hr0) (fun w => F (sI A.length * uI A.length w * g)), ← integral_const_mul]
    refine setIntegral_congr_fun (ball_meas _) fun w _ => ?_
    show F (sI A.length * uI A.length w * (dg τ * g)) = _ * F (sI A.length * uI A.length (w * r) * g)
    rw [← mul_assoc, m2 hi τ w, mul_assoc, induced_apply_diagonal_mul hF, hr, ← mul_assoc w]
  rw [e3, induced_apply_diagonal_mul hF, prod_inducingCharacter_comp_swap A C a b _ _ rfl rfl τ, prod_inducingCharacter_swap_parameters A C a b ha hb _ _ rfl rfl τ e1 e2 he1 he2, ← h (j + (e2 - e1)) (by omega)]
  have hc : (((‖(τ ⟨A.length, by omega⟩).val‖⁻¹ * ‖(τ ⟨A.length + 1, hi⟩).val‖ : ℝ)) : ℂ) * ((‖r‖⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hrn, he1, he2, zpow_sub₀ hq]
    have := zpow_ne_zero e1 hq
    have := zpow_ne_zero e2 hq
    norm_cast
    field_simp
  have hz : (a / b) ^ (j + (e2 - e1) + 1) = (a / b) ^ (j + 1) * (a / b) ^ (e2 - e1) := by
    rw [← zpow_add₀ (div_ne_zero ha hb)]; congr 1; ring
  rw [hz]
  linear_combination ((1 - a / b) * (∏ l : Fin n, ph v n (A ++ b :: a :: C) l (τ l)) * ∫ w in {w : v.adicCompletion k | ‖w‖ ≤ (q v : ℝ) ^ (j + (e2 - e1))}, F (sI A.length * uI A.length w * g) ∂μ) * hc
end

end GeneralLinearForms.Proofs₂.LocalIntertwiningEquivariance

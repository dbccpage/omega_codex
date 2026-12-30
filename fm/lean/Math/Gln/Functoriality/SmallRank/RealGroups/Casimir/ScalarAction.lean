import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.CasimirOperator
open Matrix PowerSeries
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CasimirFiniteness
def Dom (f : PowerSeries ℂ) (g : PowerSeries ℝ) : Prop := ∀ j, ‖coeff j f‖ ≤ coeff j g
theorem dom_mul {f f' : PowerSeries ℂ} {g g' : PowerSeries ℝ} (h : Dom f g) (h' : Dom f' g') : Dom (f * f') (g * g') :=
  fun j => by
    rw [coeff_mul, coeff_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (h p.1) (h' p.2) (norm_nonneg _) ((norm_nonneg _).trans (h p.1))
theorem dom_one : Dom 1 1 := fun j => by
  rcases j with _ | j <;> simp [coeff_one]
theorem dom_prod (F : ℂ → PowerSeries ℂ) (g : PowerSeries ℝ) (U : Multiset ℂ) (h : ∀ μ ∈ U, Dom (F μ) g) :
    Dom (U.map F).prod (g ^ Multiset.card U) := by
  induction U using Multiset.induction_on with
  | empty => simpa using dom_one
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact dom_mul (h a (Multiset.mem_cons_self a s)) (ih fun μ hμ => h μ (Multiset.mem_cons_of_mem hμ))
theorem dom_fac {R : ℝ} (R1 : 1 ≤ R) {μ : ℂ} (hμ : ‖μ‖ ≤ R) :
    Dom (1 - X * PowerSeries.mk (μ ^ ·)) (PowerSeries.mk (R ^ ·)) := fun j => by
  rcases j with _ | k
  · simp
  · rw [map_sub, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_one, if_neg (Nat.succ_ne_zero k), zero_sub, norm_neg,
      norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hμ k).trans (pow_le_pow_right₀ R1 (Nat.le_succ k))
theorem norm_coeff_le_coeff_geometric_pow (U : Multiset ℂ) {R : ℝ} (R1 : 1 ≤ R) (h : ∀ μ ∈ U, ‖μ‖ ≤ R) (k : ℕ) :
    ‖coeff k (AutomorphicRepresentationsGL.ArchimedeanBaseChange.EigenvalueProductSeries U)‖ ≤ coeff k (PowerSeries.mk (R ^ ·) ^ Multiset.card U) :=
  dom_prod _ _ U (fun μ hμ => dom_fac R1 (h μ hμ)) k
theorem coeff_zero_eq_one_and_coeff_one_eq_neg_card (U : Multiset ℂ) : coeff 0 (AutomorphicRepresentationsGL.ArchimedeanBaseChange.EigenvalueProductSeries U) = 1 ∧ coeff 1 (AutomorphicRepresentationsGL.ArchimedeanBaseChange.EigenvalueProductSeries U) = -(Multiset.card U : ℂ) := by
  induction U using Multiset.induction_on with
  | empty => simp [AutomorphicRepresentationsGL.ArchimedeanBaseChange.EigenvalueProductSeries, coeff_one]
  | cons a s ih =>
    rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.EigenvalueProductSeries, Multiset.map_cons, Multiset.prod_cons, ← AutomorphicRepresentationsGL.ArchimedeanBaseChange.EigenvalueProductSeries, Multiset.card_cons]
    have e1 : coeff 1 (1 - X * PowerSeries.mk (a ^ ·)) = -1 := by
      rw [map_sub, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]; simp [coeff_one]
    have e0 : coeff 0 (1 - X * PowerSeries.mk (a ^ ·)) = 1 := by simp
    constructor
    · rw [coeff_mul, Finset.Nat.antidiagonal_zero]; simp [ih.1]
    · rw [coeff_mul, Finset.Nat.antidiagonal_succ]
      simp [ih.1, ih.2]; ring
section gen
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.ArchimedeanBaseChange AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (A : URep (GL (Fin n) 𝕜)) (a0 : A.E)
abbrev cf1 : KFiniteVectorSpace A →ₗ[ℂ] (GL (Fin n) 𝕜 → ℂ) := LocalHarmonicAnalysis.NumberFieldFlath.cf A (fun _ => (1 : ℂ)) a0
theorem ch1 : Ch (fun _ : GL (Fin n) 𝕜 => (1 : ℂ)) := ⟨smoothG_const 1, by simp, by simp⟩
theorem lD_cf1_eq_cf1_DL (X : Mx 𝕜 n) (u : KFiniteVectorSpace A) : lD X (cf1 A a0 u) = cf1 A a0 (DL A X u) := by
  rw [lD_cf_eq_cf_DL_add A ch1 a0 X u, lD_eq_of_hasDerivAt (f := fun _ => (1 : ℂ)) (hasDerivAt_const (0 : ℝ) (1 : ℂ)), zero_smul, add_zero]
def dT (τ : ComplexifiedSimpleFactor 𝕜) (X : Mx 𝕜 n) : KFiniteVectorSpace A →ₗ[ℂ] KFiniteVectorSpace A := τ.α • DL A X + τ.γ • DL A ((RCLike.I : 𝕜) • X)
variable {A a0} (hs : ∀ u, cf1 A a0 u ∈ SmS 𝕜 (Fin n))
def W : KFiniteVectorSpace A →ₗ[ℂ] SmS 𝕜 (Fin n) := LinearMap.codRestrict (SmS 𝕜 (Fin n)) (cf1 A a0) hs
theorem D_W (τ : ComplexifiedSimpleFactor 𝕜) (X : Mx 𝕜 n) (u : KFiniteVectorSpace A) : D τ isLieStable_smooth X (W hs u) = W hs (dT A τ X u) := Subtype.ext (by
  rw [D_ap]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul, op_val]
  simp only [W, LinearMap.codRestrict_apply, lD_cf1_eq_cf1_DL, dT, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    Submodule.coe_add, Submodule.coe_smul])
theorem tr2 (τ : ComplexifiedSimpleFactor 𝕜) (u : KFiniteVectorSpace A) : (ShiftedGeneratorMatrix τ isLieStable_smooth 0 ^ 2).trace (W hs u) =
    W hs (∑ a, ∑ b, dT A τ (single a b 1) (dT A τ (single b a 1) u)) := by
  rw [sq, Matrix.trace, map_sum]
  simp only [Matrix.diag, Matrix.mul_apply, LinearMap.sum_apply, map_sum, Module.End.mul_apply, Em_ap,
    zero_smul, ite_self, add_zero, D_W]
theorem tr0 (τ : ComplexifiedSimpleFactor 𝕜) (v : SmS 𝕜 (Fin n)) : (ShiftedGeneratorMatrix τ isLieStable_smooth 0 ^ 0).trace v = (n : ℂ) • v := by
  rw [pow_zero, Matrix.trace_one, Fintype.card_fin]
  simp only [Module.End.natCast_apply]
  exact (Nat.cast_smul_eq_nsmul ℂ n v).symm
theorem casimir_general (τ : ComplexifiedSimpleFactor 𝕜) (C : ℝ) : ∃ B : ℝ, ∀ (A : URep (GL (Fin n) 𝕜)) (a0 : A.E), a0 ≠ 0 →
    ∀ (hs : ∀ u, cf1 A a0 u ∈ SmS 𝕜 (Fin n)) (U : Multiset ℂ), Inf τ (LinearMap.range (cf1 A a0)) U →
    (∀ x ∈ U, ‖x‖ ≤ C) → ∃ c : ℂ, ‖c‖ ≤ B ∧
      ∀ u : KFiniteVectorSpace A, ∑ a, ∑ b, dT A τ (single a b 1) (dT A τ (single b a 1) u) = c • u := by
  set R : ℝ := max 1 (C + ‖((n : ℂ) - 1) / 2‖)
  refine ⟨max 0 (coeff 3 (PowerSeries.mk (R ^ ·) ^ n)), fun A a0 ha hs U hU hC => ?_⟩
  have inj : Function.Injective (W hs) := fun x y e => matrixCoefficient_injective A ch1 ha (congrArg Subtype.val e)
  have key : ∀ u k, (ShiftedGeneratorMatrix τ isLieStable_smooth 0 ^ k).trace (W hs u) =
      -coeff (k + 1) (EigenvalueProductSeries (U.map (· + (0 + ((n : ℂ) - 1) / 2)))) • W hs u := fun u k => hU (W hs u) ⟨u, rfl⟩ 0 k
  by_cases h0 : ∃ u : KFiniteVectorSpace A, u ≠ 0
  · obtain ⟨u0, hu0⟩ := h0
    have card : Multiset.card (U.map (· + (0 + ((n : ℂ) - 1) / 2))) = n := by
      have e := key u0 0
      rw [tr0, (coeff_zero_eq_one_and_coeff_one_eq_neg_card _).2, neg_neg] at e
      have w0 : W hs u0 ≠ 0 := fun h => hu0 (inj (h.trans (map_zero _).symm))
      exact_mod_cast (smul_left_injective ℂ w0 e).symm
    refine ⟨-coeff 3 (EigenvalueProductSeries (U.map (· + (0 + ((n : ℂ) - 1) / 2)))), ?_, fun u => inj ?_⟩
    · rw [norm_neg]
      refine le_trans ?_ (le_max_right _ _)
      have := norm_coeff_le_coeff_geometric_pow (U.map (· + (0 + ((n : ℂ) - 1) / 2))) (le_max_left 1 (C + ‖((n : ℂ) - 1) / 2‖)) (fun μ (hμ : μ ∈ U.map (· + (0 + ((n : ℂ) - 1) / 2))) => ?_) 3
      · rwa [card] at this
      · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hμ
        refine (norm_add_le _ _).trans ?_
        rw [zero_add]
        exact (add_le_add (hC x hx) le_rfl).trans (le_max_right _ _)
    · rw [← tr2, key u 2, map_smul]
  · push Not at h0
    exact ⟨0, by simp, fun u => by simp [h0 u]⟩
end gen
section loc
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.ArchimedeanBaseChange AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
theorem casimir_real_eq_smul (n : ℕ) (C : ℝ) : ∃ B : ℝ, ∀ (A : URep (GL (Fin n) ℝ)) (a0 : A.E), a0 ≠ 0 →
    IsIrreducibleAdmissibleLieKModule (LinearMap.range (cf A (fun _ => 1) a0)) → ∀ φ, HasRealParameter (MonoidHom.id _) (LinearMap.range (cf A (fun _ => 1) a0)) φ →
    (∀ x ∈ pz (restrictRealParameterToComplex φ), ‖x‖ ≤ C) → ∃ c : ℂ, ‖c‖ ≤ B ∧
      ∀ u : KFiniteVectorSpace A, ∑ a, ∑ b, DL A (single a b 1) (DL A (single b a 1) u) = c • u := by
  obtain ⟨B, hB⟩ := casimir_general (n := n) ArchimedeanBaseChange.tR C
  refine ⟨B, fun A a0 ha hI φ hφ hC => ?_⟩
  obtain ⟨c, hc, e⟩ := hB A a0 ha (fun u => (hI.1 _ (LinearMap.mem_range_self _ u)).1) _ (inf_parR hI hφ) hC
  refine ⟨c, hc, fun u => ?_⟩
  rw [← e u]
  simp [dT, ArchimedeanBaseChange.tR]
theorem derivedAction_sub_I_smul_eq_two_smul {n : ℕ} (A : URep (GL (Fin n) ℂ)) (X Y : Mx ℂ n) (u : KFiniteVectorSpace A) :
    DL A X (DL A Y u) - DL A (Complex.I • X) (DL A (Complex.I • Y) u) =
      (2 : ℂ) • (dT A tP X (dT A tP Y u) + dT A tQ X (dT A tQ Y u)) := by
  simp only [dT, tP, tQ, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, RCLike.I_to_complex]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]
theorem casimir_complex_eq_smul (n : ℕ) (C : ℝ) : ∃ B : ℝ, ∀ (A : URep (GL (Fin n) ℂ)) (a0 : A.E), a0 ≠ 0 →
    IsIrreducibleAdmissibleLieKModule (LinearMap.range (cf A (fun _ => 1) a0)) → ∀ φ, HasComplexParameter (MonoidHom.id _) (LinearMap.range (cf A (fun _ => 1) a0)) φ →
    (∀ x ∈ pz φ, ‖x‖ ≤ C) → (∀ x ∈ antiholomorphicExponents φ, ‖x‖ ≤ C) → ∃ c : ℂ, ‖c‖ ≤ B ∧
      ∀ u : KFiniteVectorSpace A, ∑ a, ∑ b, (DL A (single a b 1) (DL A (single b a 1) u) -
        DL A (single a b Complex.I) (DL A (single b a Complex.I) u)) = c • u := by
  obtain ⟨BP, hP⟩ := casimir_general (n := n) tP C
  obtain ⟨BQ, hQ⟩ := casimir_general (n := n) tQ C
  refine ⟨2 * (BP + BQ), fun A a0 ha hI φ hφ h1 h2 => ?_⟩
  have hs : ∀ u, cf1 A a0 u ∈ SmS ℂ (Fin n) := fun u => (hI.1 _ (LinearMap.mem_range_self _ u)).1
  obtain ⟨i1, i2⟩ := infinitesimalCharacter_of_hasComplexParameter hI hφ
  obtain ⟨cP, bP, eP⟩ := hP A a0 ha hs _ i1 h1
  obtain ⟨cQ, bQ, eQ⟩ := hQ A a0 ha hs _ i2 h2
  refine ⟨2 * (cP + cQ), ?_, fun u => ?_⟩
  · rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add bP bQ)) (by norm_num)
  · rw [mul_smul, add_smul, ← eP, ← eQ, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ∀ a b : Fin n, single a b Complex.I = Complex.I • single a b (1 : ℂ) := fun a b => by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [e, e, derivedAction_sub_I_smul_eq_two_smul]
end loc
end TwistedTraceFormula.S.CasimirFiniteness

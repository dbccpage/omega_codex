import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.SymplecticMonomialOrthogonality
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LocalPolynomialMean
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

def SpecialUnitaryTorusPolynomials (n L : ℕ) : Submodule ℂ ((Fin (2 * n) → ℝ) → ℂ) :=
  Submodule.span ℂ {F | ∃ b : Fin (2 * n + 1) → ℤ, ∑ j, |b j| ≤ (L : ℤ) ∧ F = monoSU b}

def SymplecticTorusPolynomials (n L : ℕ) : Submodule ℂ ((Fin n → ℝ) → ℂ) :=
  Submodule.span ℂ {F | ∃ b : Fin n → ℤ, ∑ j, |b j| ≤ (L : ℤ) ∧ F = symplecticTorusMonomial b}

theorem monoSU_mul {n : ℕ} (b b' : Fin (2 * n + 1) → ℤ) : monoSU b * monoSU b' = monoSU (b + b') := by
  funext θ; simp only [Pi.mul_apply, monoSU, ← Finset.prod_mul_distrib, Pi.add_apply, zpow_add₀ (snocInvProd_torusExp_ne_zero θ _)]

theorem symplecticTorusMonomial_mul {n : ℕ} (b b' : Fin n → ℤ) : symplecticTorusMonomial b * symplecticTorusMonomial b' = symplecticTorusMonomial (b + b') := by
  funext θ; simp only [Pi.mul_apply, symplecticTorusMonomial, ← Finset.prod_mul_distrib, Pi.add_apply, zpow_add₀ (torusExp_ne_zero θ _)]

theorem l1_add {ι : Type} [Fintype ι] (b b' : ι → ℤ) : ∑ j, |(b + b') j| ≤ ∑ j, |b j| + ∑ j, |b' j| := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ => abs_add_le _ _

theorem specialUnitaryTorusPolynomials_mono {n L L' : ℕ} (h : L ≤ L') : SpecialUnitaryTorusPolynomials n L ≤ SpecialUnitaryTorusPolynomials n L' :=
  Submodule.span_mono fun F ⟨b, hb, e⟩ => ⟨b, hb.trans (by exact_mod_cast h), e⟩

theorem symplecticTorusPolynomials_mono {n L L' : ℕ} (h : L ≤ L') : SymplecticTorusPolynomials n L ≤ SymplecticTorusPolynomials n L' :=
  Submodule.span_mono fun F ⟨b, hb, e⟩ => ⟨b, hb.trans (by exact_mod_cast h), e⟩

theorem mul_mem_specialUnitaryTorusPolynomials {n L L' : ℕ} {F G : (Fin (2 * n) → ℝ) → ℂ} (hF : F ∈ SpecialUnitaryTorusPolynomials n L) (hG : G ∈ SpecialUnitaryTorusPolynomials n L') :
    F * G ∈ SpecialUnitaryTorusPolynomials n (L + L') := by
  have h := Submodule.mul_mem_mul hF hG
  rw [SpecialUnitaryTorusPolynomials, SpecialUnitaryTorusPolynomials, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨F', ⟨b, hb, rfl⟩, G', ⟨b', hb', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨b + b', ?_, (monoSU_mul b b')⟩
  have := l1_add b b'; push_cast; linarith

theorem mul_mem_symplecticTorusPolynomials {n L L' : ℕ} {F G : (Fin n → ℝ) → ℂ} (hF : F ∈ SymplecticTorusPolynomials n L) (hG : G ∈ SymplecticTorusPolynomials n L') :
    F * G ∈ SymplecticTorusPolynomials n (L + L') := by
  have h := Submodule.mul_mem_mul hF hG
  rw [SymplecticTorusPolynomials, SymplecticTorusPolynomials, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨F', ⟨b, hb, rfl⟩, G', ⟨b', hb', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨b + b', ?_, (symplecticTorusMonomial_mul b b')⟩
  have := l1_add b b'; push_cast; linarith

theorem one_mem_specialUnitaryTorusPolynomials (n : ℕ) : (1 : (Fin (2 * n) → ℝ) → ℂ) ∈ SpecialUnitaryTorusPolynomials n 0 :=
  Submodule.subset_span ⟨0, by simp, by funext θ; simp [monoSU]⟩

theorem one_mem_symplecticTorusPolynomials (n : ℕ) : (1 : (Fin n → ℝ) → ℂ) ∈ SymplecticTorusPolynomials n 0 :=
  Submodule.subset_span ⟨0, by simp, by funext θ; simp [symplecticTorusMonomial]⟩

theorem pow_mem_specialUnitaryTorusPolynomials {n L : ℕ} {F : (Fin (2 * n) → ℝ) → ℂ} (hF : F ∈ SpecialUnitaryTorusPolynomials n L) (m : ℕ) : F ^ m ∈ SpecialUnitaryTorusPolynomials n (m * L) := by
  induction m with
  | zero => simpa using one_mem_specialUnitaryTorusPolynomials n
  | succ m ih => rw [pow_succ]; have := mul_mem_specialUnitaryTorusPolynomials ih hF; rwa [show m * L + L = (m + 1) * L by ring] at this

theorem pow_mem_symplecticTorusPolynomials {n L : ℕ} {F : (Fin n → ℝ) → ℂ} (hF : F ∈ SymplecticTorusPolynomials n L) (m : ℕ) : F ^ m ∈ SymplecticTorusPolynomials n (m * L) := by
  induction m with
  | zero => simpa using one_mem_symplecticTorusPolynomials n
  | succ m ih => rw [pow_succ]; have := mul_mem_symplecticTorusPolynomials ih hF; rwa [show m * L + L = (m + 1) * L by ring] at this

theorem span_van {X : Type} [MeasurableSpace X] (ν : Measure X) (S : Set (X → ℂ)) (K : X → ℂ)
    (hS : ∀ F ∈ S, Integrable (fun x => F x * K x) ν ∧ ∫ x, F x * K x ∂ν = 0) :
    ∀ F ∈ Submodule.span ℂ S, Integrable (fun x => F x * K x) ν ∧ ∫ x, F x * K x ∂ν = 0 := by
  intro F hF
  induction hF using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨(hx.1.add hy.1).congr (ae_of_all _ fun z => by simp [add_mul]), ?_⟩
    simp only [Pi.add_apply, add_mul]
    rw [integral_add hx.1 hy.1, hx.2, hy.2, add_zero]
  | smul a x _ hx =>
    refine ⟨(hx.1.const_mul a).congr (ae_of_all _ fun z => by simp [mul_assoc]), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, hx.2, mul_zero]

theorem cont_schurSU {n : ℕ} (p : UnitaryLift.Dom n × UnitaryLift.Dom n) :
    Continuous fun θ : Fin (2 * n) → ℝ => SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) :=
  continuous_iff_continuousAt.2 fun θ => (WhittakerFunctionals.schur_cont _ (snocInvProd_torusExp_ne_zero θ)).comp
    (f := fun θ : Fin (2 * n) → ℝ => ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) (continuous_snocInvProd_torusExp n).continuousAt

theorem cont_monoSU {n : ℕ} (b : Fin (2 * n + 1) → ℤ) : Continuous (monoSU b) := by
  unfold monoSU
  refine continuous_finsetProd _ fun j _ => ?_
  exact Continuous.zpow₀ ((continuous_apply j).comp (continuous_snocInvProd_torusExp n)) _ fun θ => Or.inl (snocInvProd_torusExp_ne_zero θ j)

theorem norm_monoSU {n : ℕ} (b : Fin (2 * n + 1) → ℤ) (θ : Fin (2 * n) → ℝ) : ‖monoSU b θ‖ = 1 := by
  unfold monoSU; rw [norm_prod]; simp [norm_zpow, norm_snocInvProd_torusExp]

theorem continuous_symplecticTorusMonomial {n : ℕ} (b : Fin n → ℤ) : Continuous (symplecticTorusMonomial b) := by
  unfold symplecticTorusMonomial
  refine continuous_finsetProd _ fun j _ => ?_
  exact Continuous.zpow₀ ((continuous_apply j).comp continuous_torusExp) _ fun θ => Or.inl (torusExp_ne_zero θ j)

theorem norm_symplecticTorusMonomial {n : ℕ} (b : Fin n → ℤ) (θ : Fin n → ℝ) : ‖symplecticTorusMonomial b θ‖ = 1 := by
  unfold symplecticTorusMonomial; rw [norm_prod]; simp [norm_zpow, norm_torusExp]

theorem integrable_mul_schur_mul_weightSU {n : ℕ} (p : UnitaryLift.Dom n × UnitaryLift.Dom n) (G : (Fin (2 * n) → ℝ) → ℂ) (hG : Continuous G)
    (M : ℝ) (hM : ∀ θ, ‖G θ‖ ≤ M) :
    Integrable (fun θ => G θ * (SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * wSU n θ)) (nu (2 * n)) := by
  obtain ⟨C₂, C₂0, hC₂⟩ := schur_mix_bd n (by norm_num : (1 : ℝ) < 2)
  refine integrable_nu _ (hG.mul ((cont_schurSU p).mul (continuous_normSq_alternant_snocInvProd n))) (M * ((C₂ * ((∏ i, (2 : ℝ) ^ p.1.1 i) *
    (∏ i, (2 : ℝ) ^ p.2.1 i) ^ (2 * n + 1))) * ((2 * n + 1).factorial : ℝ) ^ 2)) fun θ => ?_
  rw [norm_mul, norm_mul]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM θ)
  exact mul_le_mul (hM θ) (mul_le_mul (hC₂ p.1 p.2 _ (norm_snocInvProd_torusExp θ)) (norm_normSq_alternant_snocInvProd_le θ) (norm_nonneg _)
    (by positivity)) (by positivity) hM0

theorem integral_mul_schur_eq_zero_of_degree_lt {n L : ℕ} {F : (Fin (2 * n) → ℝ) → ℂ} (hF : F ∈ SpecialUnitaryTorusPolynomials n L) (p : UnitaryLift.Dom n × UnitaryLift.Dom n)
    (hp : (L : ℤ) < ∑ i, p.1.1 i + ∑ i, p.2.1 i) :
    ∫ θ, F θ * (SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * wSU n θ) ∂nu (2 * n) = 0 := by
  refine (span_van (nu (2 * n)) _ _ ?_ F hF).2
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨integrable_mul_schur_mul_weightSU p _ (cont_monoSU b) 1 fun θ => (norm_monoSU b θ).le, integral_monoSU_mul_schur_eq_zero b p.1 p.2 (by linarith)⟩

theorem cont_symplecticCharacter_t {n : ℕ} (μ : UnitaryLift.Dom n) : Continuous fun θ : Fin n → ℝ => UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) :=
  (cont_symplecticCharacter μ.1).comp (cont_symplecticEigenvalues n)

theorem cont_wSp' (n : ℕ) : Continuous (wSp n) := by
  unfold wSp
  exact continuous_ofReal.comp ((continuous_norm.comp (continuous_alternantC_zero n)).pow 2)

theorem bd_wSp' {n : ℕ} (θ : Fin n → ℝ) : ‖wSp n θ‖ ≤ ((n.factorial : ℝ) * 2 ^ n) ^ 2 := by
  unfold wSp
  simp only [norm_real, Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_alternantC_zero_le θ) 2

theorem integ_kSp {n : ℕ} (μ : UnitaryLift.Dom n) (G : (Fin n → ℝ) → ℂ) (hG : Continuous G)
    (M : ℝ) (hM : ∀ θ, ‖G θ‖ ≤ M) :
    Integrable (fun θ => G θ * (UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp n θ)) (nu n) := by
  obtain ⟨C₁, C₁0, hC₁⟩ := symplecticCharacter_bd n (by norm_num : (1 : ℝ) < 2)
  refine integrable_nu _ (hG.mul ((cont_symplecticCharacter_t μ).mul (cont_wSp' n)))
    (M * ((C₁ * ∏ i, (2 : ℝ) ^ μ.1 i) * ((n.factorial : ℝ) * 2 ^ n) ^ 2)) fun θ => ?_
  rw [norm_mul, norm_mul]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM θ)
  exact mul_le_mul (hM θ) (mul_le_mul (hC₁ μ _ fun a => (norm_symplecticEigenvalues θ a).le) (bd_wSp' θ) (norm_nonneg _)
    (by positivity)) (by positivity) hM0

theorem integral_mul_symplecticCharacter_eq_zero_of_degree_lt {n L : ℕ} {F : (Fin n → ℝ) → ℂ} (hF : F ∈ SymplecticTorusPolynomials n L) (μ : UnitaryLift.Dom n) (hp : (L : ℤ) < ∑ i, μ.1 i) :
    ∫ θ, F θ * (UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp n θ) ∂nu n = 0 := by
  refine (span_van (nu n) _ _ ?_ F hF).2
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨integ_kSp μ _ (continuous_symplecticTorusMonomial b) 1 fun θ => (norm_symplecticTorusMonomial b θ).le, integral_monomial_mul_symplecticCharacter_eq_zero b μ (by linarith)⟩

end ArtinGaloisProofs.a12_l7n_triv7

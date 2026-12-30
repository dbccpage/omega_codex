import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.SymplecticOrthogonality
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.KoikeCauchyDeterminant
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.SymplecticCauchyIdentity
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.DualityAndBounds
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.AutomorphicAnalyticInputs

theorem alt_contAt {N : ℕ} (e : Fin N → ℤ) {y : Fin N → ℂ} (h0 : ∀ i, y i ≠ 0) : ContinuousAt (WhittakerFunctionals.alt e) y := by
  have : WhittakerFunctionals.alt e = fun y : Fin N → ℂ => ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ i, y i ^ e (σ i) := by
    funext y; unfold WhittakerFunctionals.alt; rw [det_apply]; rfl
  rw [this]
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun σ _ => ?_
  refine Filter.Tendsto.const_smul ?_ _
  refine tendsto_finsetProd _ fun i _ => ?_
  exact ((continuousAt_apply i y).zpow₀ _ (Or.inl (h0 i)))

theorem alternantA_eq_alt_add_rho {N : ℕ} (l : Fin N → ℤ) (t : Fin N → ℂ) :
    weylNumeratorGL l t = WhittakerFunctionals.alt (fun i => l i + ((N : ℤ) - 1 - i.val)) t := by
  unfold weylNumeratorGL WhittakerFunctionals.alt
  congr 1; ext i j; simp only [of_apply]; congr 1; ring

theorem schur_mul_alternantA_zero {N : ℕ} (l : Fin N → ℤ) (hl : Antitone l) (t : Fin N → ℂ) (ht : ∀ i, t i ≠ 0) :
    SymplecticTransfer.schur l t * weylNumeratorGL 0 t = weylNumeratorGL l t := by
  rw [alternantA_eq_alt_add_rho, alternantA_eq_alt_add_rho]
  simp only [Pi.zero_apply, zero_add]
  refine WhittakerFunctionals.by_generic ht (f := fun y => SymplecticTransfer.schur l y * WhittakerFunctionals.alt (fun i => (N : ℤ) - 1 - i.val) y)
    (g := fun y => WhittakerFunctionals.alt (fun i => l i + ((N : ℤ) - 1 - i.val)) y)
    ((WhittakerFunctionals.schur_cont l ht).mul (alt_contAt _ ht)) (alt_contAt _ ht) fun y hy hy0 => ?_
  exact (WhittakerFunctionals.schur_alt hy hy0).2 l hl

theorem ofReal_norm_sq_eq_mul_conj (z : ℂ) : (((‖z‖ ^ 2 : ℝ)) : ℂ) = z * conj z := by
  rw [mul_conj, normSq_eq_norm_sq]

theorem mix_const {n : ℕ} (μ ν : UnitaryLift.Dom n) : (∃ c, ∀ i, UnitaryLift.mix μ.1 ν.1 i = c) ↔ (μ.1 = 0 ∧ ν.1 = 0) := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := hc (UnitaryLift.KoikeCauchyDeterminant.eI n (.inr (.inl ())))
    rw [UnitaryLift.KoikeCauchyDeterminant.mix_apply_middle] at h0
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · have := hc (UnitaryLift.KoikeCauchyDeterminant.eI n (.inl i)); rw [UnitaryLift.KoikeCauchyDeterminant.mix1] at this; simp [this, ← h0]
    · have := hc (UnitaryLift.KoikeCauchyDeterminant.eI n (.inr (.inr i))); rw [UnitaryLift.KoikeCauchyDeterminant.mix_apply_last] at this
      simp only [Pi.zero_apply]; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨0, fun a => ?_⟩
    unfold UnitaryLift.mix
    rw [h1, h2]
    split_ifs <;> simp

theorem orthSU_char {n : ℕ} (μ ν : UnitaryLift.Dom n) :
    ∫ θ, SymplecticTransfer.schur (UnitaryLift.mix μ.1 ν.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) *
      (((‖weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ^ 2 : ℝ)) : ℂ) ∂nu (2 * n) =
      if μ.1 = 0 ∧ ν.1 = 0 then (((2 * n + 1).factorial : ℕ) : ℂ) else 0 := by
  have e : ∀ θ : Fin (2 * n) → ℝ, SymplecticTransfer.schur (UnitaryLift.mix μ.1 ν.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) *
      (((‖weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ^ 2 : ℝ)) : ℂ) =
      weylNumeratorGL (UnitaryLift.mix μ.1 ν.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * conj (weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))) := by
    intro θ
    rw [ofReal_norm_sq_eq_mul_conj, ← mul_assoc, schur_mul_alternantA_zero _ (UnitaryLift.KoikeCauchyDeterminant.mix_anti μ ν) _ (snocInvProd_torusExp_ne_zero θ)]
  simp only [e]
  have hs : StrictAnti fun i : Fin (2 * n + 1) => UnitaryLift.mix μ.1 ν.1 i + ((2 * n + 1 : ℕ) : ℤ) - 1 - i.val := by
    intro a b hab
    have h1 := UnitaryLift.KoikeCauchyDeterminant.mix_anti μ ν hab.le
    have : (a.val : ℤ) < b.val := by exact_mod_cast hab
    simp only at h1 ⊢
    linarith
  rw [orthSU _ hs]
  simp only [mix_const]

theorem symplecticAlternant_eq {n : ℕ} (l : Fin n → ℤ) (θ : Fin n → ℝ) :
    UnitaryLift.symplecticAlternant l (fun i => Units.mk0 (ep θ i) (torusExp_ne_zero θ i)) = weylNumeratorSp l (ep θ) := by
  unfold UnitaryLift.symplecticAlternant weylNumeratorSp
  rfl

theorem integral_symplecticCharacter_mul_weight {n : ℕ} (μ : UnitaryLift.Dom n) :
    ∫ θ, UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues fun i => Units.mk0 (ep θ i) (torusExp_ne_zero θ i)) *
      (((‖weylNumeratorSp (0 : Fin n → ℤ) (ep θ)‖ ^ 2 : ℝ)) : ℂ) ∂nu n =
      if μ.1 = 0 then (((2 ^ n * n.factorial : ℕ)) : ℂ) else 0 := by
  have e : ∀ θ : Fin n → ℝ, UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues fun i => Units.mk0 (ep θ i) (torusExp_ne_zero θ i)) *
      (((‖weylNumeratorSp (0 : Fin n → ℤ) (ep θ)‖ ^ 2 : ℝ)) : ℂ) = weylNumeratorSp μ.1 (ep θ) * conj (weylNumeratorSp (0 : Fin n → ℤ) (ep θ)) := by
    intro θ
    rw [ofReal_norm_sq_eq_mul_conj, ← mul_assoc, ← symplecticAlternant_eq, ← symplecticAlternant_eq,
      UnitaryLift.symplecticWeylCharacterFormula_holds₂ n μ.1 _ μ.2.1 μ.2.2]
  simp only [e]
  have hs : StrictAnti fun i : Fin n => μ.1 i + n - i.val := by
    intro a b hab
    have h1 := μ.2.1 hab.le
    have : (a.val : ℤ) < b.val := by exact_mod_cast hab
    linarith
  have h1 : ∀ i : Fin n, 1 ≤ μ.1 i + n - i.val := by
    intro i; have := WhittakerFunctionals.Dom.nonneg μ i; have := i.isLt; omega
  rw [integral_altC_orthogonal _ hs h1]
  simp only [funext_iff, Pi.zero_apply]

end ArtinGaloisProofs.MatchedMeanOne

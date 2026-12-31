import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Examples.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KoszulPair.Basic

open Pointwise RingTheory.Sequence

namespace AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses

theorem isWeaklyRegular_pair_of_subsingleton {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Subsingleton M] (r s : R) : IsWeaklyRegular M [r, s] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  have hq : Subsingleton (QuotSMulTop r M) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Subsingleton.elim x y]
  exact ⟨fun a b _ => Subsingleton.elim a b, fun a b _ => Subsingleton.elim a b⟩

theorem isWeaklyRegular_rat_one_one : IsWeaklyRegular ℚ [(1 : ℚ), 1] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  exact ⟨IsSMulRegular.one _, IsSMulRegular.one _⟩

theorem magnusDataWithoutRegularity_thm :
    ∃ (R T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : AddCommGroup T) (_ : Module R T)
      (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
      f₁ ≠ 0 ∧ I ≠ ⊤ ∧ (∀ t, d t ∈ I) ∧ d m₁ = f₁ ∧ d m₂ = f₂ ∧ f₁ • m₂ = f₂ • m₁ := by
  refine ⟨Polynomial ℚ, Polynomial ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    Polynomial.X, Polynomial.X, Ideal.span {Polynomial.X},
    LinearMap.mulLeft (Polynomial ℚ) Polynomial.X, 1, 1,
    Polynomial.X_ne_zero, ?_, ?_, by simp, by simp, rfl⟩
  · rw [Ne, Ideal.span_singleton_eq_top]
    exact Polynomial.not_isUnit_X
  · intro t
    rw [LinearMap.mulLeft_apply]
    exact Ideal.mul_mem_right t _ (Ideal.mem_span_singleton_self _)

theorem magnusDataWithoutNeZero_thm :
    ∃ (R T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : AddCommGroup T) (_ : Module R T)
      (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
      RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] ∧ I ≠ ⊤ ∧ (∀ t, d t ∈ I) ∧
      d m₁ = f₁ ∧ d m₂ = f₂ ∧ f₁ • m₂ = f₂ • m₁ :=
  ⟨ℚ, PUnit, inferInstance, inferInstance, inferInstance, inferInstance, 0, 0, ⊥, 0,
    PUnit.unit, PUnit.unit, isWeaklyRegular_pair_of_subsingleton 0 0, bot_ne_top, fun t => by simp, by simp, by simp,
    rfl⟩

theorem magnusDataWithoutNeTop_thm :
    ∃ (R T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : AddCommGroup T) (_ : Module R T)
      (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
      RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] ∧ f₁ ≠ 0 ∧ (∀ t, d t ∈ I) ∧
      d m₁ = f₁ ∧ d m₂ = f₂ ∧ f₁ • m₂ = f₂ • m₁ :=
  ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, ⊤, LinearMap.id, 1, 1,
    isWeaklyRegular_rat_one_one, one_ne_zero, fun _ => Submodule.mem_top, rfl, rfl, rfl⟩

theorem magnusDataWithoutIdealValues_thm :
    ∃ (R T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : AddCommGroup T) (_ : Module R T)
      (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
      RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] ∧ f₁ ≠ 0 ∧ I ≠ ⊤ ∧
      d m₁ = f₁ ∧ d m₂ = f₂ ∧ f₁ • m₂ = f₂ • m₁ :=
  ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, ⊥, LinearMap.id, 1, 1,
    isWeaklyRegular_rat_one_one, one_ne_zero, bot_ne_top, rfl, rfl, rfl⟩

theorem magnusDataWithoutFirstLift_thm :
    ∃ (R T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : AddCommGroup T) (_ : Module R T)
      (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
      RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] ∧ f₁ ≠ 0 ∧ I ≠ ⊤ ∧ (∀ t, d t ∈ I) ∧
      d m₂ = f₂ ∧ f₁ • m₂ = f₂ • m₁ :=
  ⟨ℚ, PUnit, inferInstance, inferInstance, inferInstance, inferInstance, 1, 0, ⊥, 0,
    PUnit.unit, PUnit.unit, isWeaklyRegular_pair_of_subsingleton 1 0, one_ne_zero, bot_ne_top, fun t => by simp,
    by simp, rfl⟩

theorem magnusStepWithoutSecondLift_thm (R T : Type) [CommRing R] [IsDomain R] [AddCommGroup T] [Module R T]
    (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T) :
    RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] → f₁ ≠ 0 → I ≠ ⊤ → (∀ t, d t ∈ I) →
      d m₁ = f₁ → f₁ • m₂ = f₂ • m₁ → False := by
  intro hreg hf₁ hI hd hm₁ hcomm
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at hreg
  obtain ⟨-, h2⟩ := hreg
  have hmem : f₂ • m₁ ∈ f₁ • (⊤ : Submodule R T) := by
    rw [← hcomm]; exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  have hm : m₁ ∈ f₁ • (⊤ : Submodule R T) := AbsoluteGrothendieck.mem_of_reg f₁ f₂ h2 m₁ hmem
  obtain ⟨u, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
  have h1 : f₁ * d u = f₁ * 1 := by rw [mul_one, ← smul_eq_mul, ← map_smul, hm₁]
  have hu : d u = 1 := mul_left_cancel₀ hf₁ h1
  exact hI ((Ideal.eq_top_iff_one I).mpr (hu ▸ hd u))

noncomputable def koszulMapTwoVars :
    (Fin 2 → MvPolynomial (Fin 2) ℚ) →ₗ[MvPolynomial (Fin 2) ℚ] MvPolynomial (Fin 2) ℚ where
  toFun v := v 0 * MvPolynomial.X 0 + v 1 * MvPolynomial.X 1
  map_add' v w := by simp only [Pi.add_apply]; ring
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem magnusDataWithoutCommutation_thm :
    ∃ (R T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : AddCommGroup T) (_ : Module R T)
      (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
      RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] ∧ f₁ ≠ 0 ∧ I ≠ ⊤ ∧ (∀ t, d t ∈ I) ∧
      d m₁ = f₁ ∧ d m₂ = f₂ := by
  have hX0 : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) := MvPolynomial.X_prime
  have hndvd : ¬ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∣ MvPolynomial.X 1 := by
    rintro ⟨c, hc⟩
    have := congrArg (MvPolynomial.eval ![(0 : ℚ), 1]) hc
    simp at this
  have hR : IsWeaklyRegular (MvPolynomial (Fin 2) ℚ)
      [(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1] :=
    AbsoluteGrothendieck.ring_reg _ _ hX0.ne_zero (fun a ha => (hX0.dvd_or_dvd ha).resolve_left hndvd)
  have hT : IsWeaklyRegular (Fin 2 → MvPolynomial (Fin 2) ℚ)
      [(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1] :=
    (LinearEquiv.isWeaklyRegular_congr (TensorProduct.lid (MvPolynomial (Fin 2) ℚ)
      (Fin 2 → MvPolynomial (Fin 2) ℚ)) _).mp
      (hR.isWeaklyRegular_rTensor (M₂ := Fin 2 → MvPolynomial (Fin 2) ℚ))
  refine ⟨MvPolynomial (Fin 2) ℚ, Fin 2 → MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance,
    inferInstance, inferInstance, MvPolynomial.X 0, MvPolynomial.X 1,
    RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)), koszulMapTwoVars, Pi.single 0 1, Pi.single 1 1,
    hT, hX0.ne_zero, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) :=
      h ▸ Submodule.mem_top
    simp at h1
  · intro t
    simp [koszulMapTwoVars, RingHom.mem_ker]
  · simp [koszulMapTwoVars]
  · simp [koszulMapTwoVars]

example : magnusDataWithoutRegularity := @magnusDataWithoutRegularity_thm
example : magnusDataWithoutNeZero := @magnusDataWithoutNeZero_thm
example : magnusDataWithoutNeTop := @magnusDataWithoutNeTop_thm
example : magnusDataWithoutIdealValues := @magnusDataWithoutIdealValues_thm
example : magnusDataWithoutFirstLift := @magnusDataWithoutFirstLift_thm
example : magnusStepWithoutSecondLift := @magnusStepWithoutSecondLift_thm
example : magnusDataWithoutCommutation := @magnusDataWithoutCommutation_thm

end AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses

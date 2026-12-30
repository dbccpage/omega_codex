import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.MovingPoints.DerivationsVanish

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open PowerSeries IntermediateField

theorem formallyUnramified_of_derivation_eq_zero {F T' : Type} [Field F] [Field T'] [Algebra F T'] (h : ∀ δ : Derivation F T' T', δ = 0) :
    Algebra.FormallyUnramified F T' := by
  refine ⟨⟨fun a b => ?_⟩⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff T']
  intro f
  have h1 := h ((KaehlerDifferential.linearMapEquivDerivation F T') f)
  have hf : f = 0 := (LinearEquiv.map_eq_zero_iff _).1 h1
  rw [hf]
  rfl

theorem exists_finite_galois_hull (F T' : Type) [Field F] [Field T'] [Algebra F T'] [FiniteDimensional F T'] [Algebra.IsSeparable F T'] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : T' →ₐ[F] E), FiniteDimensional F E ∧ IsGalois F E := by
  let j0 : T' →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let e := AlgEquiv.ofInjectiveField j0
  have : FiniteDimensional F j0.fieldRange := Module.Finite.equiv e.toLinearEquiv
  exact ⟨normalClosure F j0.fieldRange (SeparableClosure F), inferInstance, inferInstance,
    (IntermediateField.inclusion (IntermediateField.le_normalClosure _)).comp e.toAlgHom, inferInstance, inferInstance⟩

theorem exists_function_field_fa_of_hull (pb : CurvePullbackStatement) {k : Type} [Field k] [IsAlgClosed k] (Y : Fn k) (E : Type) [Field E] [Algebra Y.F E]
    [FiniteDimensional Y.F E] [IsGalois Y.F E] [Algebra k E] [IsScalarTower k Y.F E] {g n : ℕ} (t : Y.F →ₐ[k] Y.F⟦X⟧)
    (K : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k Y.F) (θ : Option (Fin g) → Y.F →ₐ[k] E) (h0 : ∀ a, θ none a = algebraMap Y.F E a)
    (so : HasFunctionWithZeros False g n t K θ) : ∃ (T : Fn k) (m : Option (Fin g) → CurveMapWithPlaces k Y.F T.F), IsGaloisFamily g n t K m := by
  letI : Algebra (RatFunc k) E := ((algebraMap Y.F E).comp (algebraMap (RatFunc k) Y.F)).toAlgebra
  haveI : IsScalarTower (RatFunc k) Y.F E := .of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional (RatFunc k) E := Module.Finite.trans Y.F E
  haveI : IsScalarTower k (RatFunc k) E := .of_algebraMap_eq fun c => by
    show algebraMap k E c = algebraMap Y.F E (algebraMap (RatFunc k) Y.F (algebraMap k (RatFunc k) c))
    rw [← IsScalarTower.algebraMap_apply k (RatFunc k) Y.F, ← IsScalarTower.algebraMap_apply k Y.F E]
  let T : Fn k := { F := E }
  choose m hm using fun i => (pb k Y T).1 (θ i)
  refine ⟨T, m, ?_, ?_⟩
  · have e : (fun i => (m i).ψ) = θ := funext hm
    rw [e]
    exact so
  · let e1 : {γ : E ≃ₐ[k] E // ∀ a, γ (θ none a) = θ none a} ≃ (E ≃ₐ[Y.F] E) :=
      { toFun := fun γ => AlgEquiv.ofRingEquiv (f := γ.1.toRingEquiv) fun a => by
          have := γ.2 a
          rwa [h0] at this
        invFun := fun σ => ⟨σ.restrictScalars k, fun a => by rw [h0]; exact σ.commutes a⟩
        left_inv := fun γ => by ext; rfl
        right_inv := fun σ => by ext; rfl }
    show Nat.card {γ : E ≃ₐ[k] E // ∀ a, γ ((m none).ψ a) = (m none).ψ a} = Module.finrank (m none).ψ.fieldRange E
    rw [hm none, Nat.card_congr e1, IsGalois.card_aut_eq_finrank]
    exact Algebra.finrank_eq_of_equiv_equiv (AlgEquiv.ofInjectiveField (θ none)).toRingEquiv (RingEquiv.refl E) (by
      ext a
      exact h0 a)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar

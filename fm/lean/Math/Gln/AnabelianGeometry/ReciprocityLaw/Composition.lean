import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingDefs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Filter Polynomial

structure GaloisSteps : Prop where
  density : Step.Density
  abelianOfWeil : Step.AbelianOfWeil
  abelianOfBasis : Step.AbelianOfBasis
  abelianIffWeil : Galois.AbelianIffWeil
  formsOfAbelian : Galois.FormsOfAbelian
  abelianOfForms : Galois.AbelianOfForms
  complex : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ)
  everyPrime : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.Compatible →
    ∀ (p : ℕ) [Fact p.Prime], X.FinitelyRamified p ∧
      ∀ (Y : X.Level) (V : Y.Layer p), ¬ HasFiniteConstituent V.ρ

structure CurveSteps : Prop where
  layers : Step.LayersExist
  curveOverIffModel : Step.CurveOverIffModel
  curveIffCurveOver : Step.CurveIffCurveOver
  localToGlobal : LocalToGlobal
  curveOfWeights : Step.CurveOfWeights
  curveOfAbelianPrimes : Weights.CurveOfAbelianPrimes
  abelianOfWeights : Step.AbelianOfWeights
  baseChange : Step.BaseChange
  compatibleOfCurve : Step.CompatibleOfCurve
  weightsOfCurve : Step.WeightsOfCurve

variable {K : Type} [Field K] [NumberField K] {X : Extension K}

private theorem map_intCast_polynomial {R S : Type} [Ring R] [Ring S] (f : R →+* S) (P : ℤ[X]) :
    (P.map (Int.castRingHom R)).map f = P.map (Int.castRingHom S) := by
  rw [Polynomial.map_map, RingHom.ext_int (f.comp _) (Int.castRingHom S)]

namespace GaloisSteps
variable (G : GaloisSteps)
include G

theorem dirichlet_of_forall {P : Place K → Prop} (h : ∀ v, P v) :
    {v | P v}.HasDirichletDensity 1 := by
  simpa only [h, Set.ofPred_true] using G.density.dirichlet_of_natural K _ (G.density.univ K)

theorem isAbelian {ℓ N : ℕ} [Fact ℓ.Prime] {ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]} :
    HasWeilNumbers ρ ∨ IsAutomorphic ρ → IsAbelian ρ := by
  rintro (h | ⟨ι, r, π, h⟩)
  · exact (G.abelianIffWeil K ℓ N (Galois.extend ρ)).1.2 h
  · exact G.abelianOfForms K ℓ N r ρ ι π _ (G.dirichlet_of_forall fun _ => trivial)
      (h.mono fun _ hv _ => hv)

theorem abelian (h : X.Compatible) (ℓ : ℕ) [Fact ℓ.Prime] : X.Abelian ℓ := by
  intro Y V
  refine G.abelianOfWeil _ _ _ _ _ ((G.everyPrime K X h ℓ).1 Y V) (G.density.univ _) ?_
  filter_upwards [h Y, eventually_natCast_notMem Y.L ℓ] with w ⟨P, hW, hP⟩ hℓ _
    using ⟨P, hW, (hP ℓ V hℓ).2⟩

theorem forms (h : X.Compatible) (Y : X.Level) (V₂ : Y.Layer 2) :
    ∃ (r : ℕ) (π : Fin r → AbelianCuspForms.WeightForm Y.L),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (V : Y.Layer ℓ) ι, MatchesForms V.ρ ι π := by
  obtain ⟨ι₂⟩ := G.complex 2
  obtain ⟨r, π, hπ⟩ := G.formsOfAbelian _ _ _ V₂.ρ ι₂ (G.abelian h 2 Y V₂)
  refine ⟨r, π, fun ℓ _ V ι => ?_⟩
  filter_upwards [hπ, h Y, eventually_natCast_notMem Y.L 2, eventually_natCast_notMem Y.L ℓ]
    with w hw ⟨P, _, hP⟩ h₂ hℓ σ hσ
  rw [← hw σ hσ]
  simp only [matrixOver, Matrix.charpoly_map, (hP 2 V₂ h₂).2 σ hσ, (hP ℓ V hℓ).2 σ hσ,
    map_intCast_polynomial]

end GaloisSteps

theorem CurveSteps.model_of_abelian (C : CurveSteps) (density : Step.Density) (hX : X.IsHyperbolic)
    {S : Set (Place ℚ)} (hS : S.HasDirichletDensity 1)
    (h : ∀ v ∈ S, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 ℚ) ∈ v.asIdeal → X.Abelian ℓ) :
    Nonempty (X.Model K) := by
  refine C.curveOfAbelianPrimes K X hX (density.dirichlet ℚ K S _ hS (.of_forall ?_))
  rintro w ⟨u, hu, hwu⟩ ℓ _ hℓ
  exact h u hu ℓ (by simpa [hwu.over] using hℓ)

theorem reciprocityLaw_of (G : GaloisSteps) (C : CurveSteps) : ReciprocityLaw := by
  intro K _ _ X hX
  have curve : X.IsCurve ↔ Nonempty (X.Model K) :=
    (C.curveIffCurveOver K X).trans (C.curveOverIffModel K K X)
  obtain ⟨level, layer⟩ := C.layers K X hX
  have compatible (h : X.IsCurve) := C.compatibleOfCurve K X hX (curve.1 h).some
  have everyPrime (h : X.IsCurve) := G.everyPrime K X (compatible h)
  have forms (h : X.IsCurve) Y := G.forms (compatible h) Y (layer Y 2).some
  have everyPlace (h : X.IsCurve) (v : Place K) :
      X.IsCurveOver (v.adicCompletion K) ∧ X.WeightsAt v :=
    ⟨(C.curveOverIffModel K _ X).2 (C.baseChange K X hX (curve.1 h).some v),
      C.weightsOfCurve K X hX (curve.1 h).some v⟩
  have ofAbelian (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], X.Abelian ℓ) : X.IsCurve :=
    curve.2 (C.model_of_abelian G.density hX (G.dirichlet_of_forall fun _ => trivial)
      fun _ _ ℓ _ _ => h ℓ)
  refine
    { compatible, everyPrime, forms, everyPlace
      layers := fun R => (level R).imp fun Y hY => ⟨hY, layer Y⟩
      enough := fun h => curve.2 (C.model_of_abelian G.density hX h fun v hv ℓ _ hℓ => ?basis)
      equivalent := ?_ }
  case basis =>
    refine G.abelianOfBasis K X ℓ hX fun R => ?_
    obtain ⟨Y, V, hR, hV⟩ := hv ℓ hℓ R
    exact ⟨Y, V, hR, G.isAbelian hV⟩
  tfae_have 1 → 2 := fun h =>
    ⟨by simpa only [(everyPlace h _).1, Set.ofPred_true] using G.density.univ K,
      2, inferInstance, (everyPrime h 2).1⟩
  tfae_have 2 → 1 := fun ⟨hD, p, _, hp⟩ => curve.2 (C.localToGlobal K X p hX
    (by simpa only [Extension.curvePlaces, C.curveOverIffModel K] using hD) hp)
  tfae_have 1 → 3 := fun h => ⟨G.dirichlet_of_forall fun v => (everyPlace h v).2,
    3, inferInstance, by decide, fun v _ => (everyPlace h v).2, everyPrime h 3⟩
  tfae_have 3 → 1 := fun ⟨hD, p, _, hp, hW, hR, hF⟩ =>
    curve.2 (C.curveOfWeights K X p hX (C.abelianOfWeights K X p hX hp hW hR hF) hD)
  tfae_have 1 → 4 := fun h ℓ _ Y V =>
    (G.abelianIffWeil _ _ _ (Galois.extend V.ρ)).1.1 (G.abelian (compatible h) ℓ Y V)
  tfae_have 4 → 1 := fun h => ofAbelian fun ℓ _ Y V => G.isAbelian (.inl (h ℓ Y V))
  tfae_have 1 → 5 := fun h ℓ _ Y V =>
    have ⟨r, π, hπ⟩ := forms h Y
    ⟨(G.complex ℓ).some, r, π, hπ ℓ V _⟩
  tfae_have 5 → 1 := fun h => ofAbelian fun ℓ _ Y V => G.isAbelian (.inr (h ℓ Y V))
  tfae_finish

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

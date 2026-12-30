import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Cocycles.Nodes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem step2 (s : Seeds D) (l : D.IsLevel A.set s.S) {a n : ℕ} (f : Fin (n + 1) → R0 O n)
    (hf : ∀ x, MvPowerSeries.constantCoeff (f x) = 0 ∧ f x ≠ 0) (finj : Function.Injective f)
    (T : Finset D.K.Prime) (hT : ∀ w ∈ T, ¬ Wild w ∧ w.place.prime s.F' ⊆ s.S.set ∪ A.set ∧ w.place.prime s.F' ⊆ D.all.set)
    (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v))
    {R : Type} [CommRing R] [IsDomain R] [Algebra (FirstStepSeriesRing O n T) R] (cnl : IsCNL R) (𝔮 : Ideal R) [𝔮.IsPrime]
    (dvr : IsDiscreteValuationRing (Localization.AtPrime 𝔮))
    (inj : Function.Injective ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C))
    (hq : 𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) = ⊥) (hX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (sep : ∀ c : Fin (n + 1) → ℤ_[p], (∀ i, c i ≠ 0) → Function.Injective fun i => chr O (c i) (f i))
    (σ : R →+* PowerSeries (ResidueField O))
    (σC : ∀ z : R0 O n, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C z)) = PowerSeries.C (MvPowerSeries.constantCoeff z)) :
    ∃ (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (z zc : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R), ∀ x y, x ≠ y →
      E x y 1 = 0 ∧
      (∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, E x y (g * h) = algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x g) * E x y h +
        E x y g * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ y h)) ∧
      IsCont R (fun g : D.F.toSubgroup => E x y g.1) ∧
      (∀ g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F'), E x y g = 0) ∧
      (∀ g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F'), E x y (complexConjugation p * g * (complexConjugation p)⁻¹) = 0) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), E x y g.1.1 = z v x y * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ y g.1.1) -
        algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x g.1.1))) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), E x y (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x g.1.1) *
        algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ y g.1.1) = zc v x y * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x g.1.1) -
          algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ y g.1.1))) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ c : R, ∀ g : Dec w',
        E x y g.1.1 = c * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ y g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x g.1.1))) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ c : R, ∀ g : Dec w',
        E x y (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x g.1.1) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ y g.1.1) = c * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ y g.1.1))) ∧
      ∀ c : FractionRing (R ⧸ 𝔮), ∃ g ∈ D.Γ, algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (E x y g)) ≠
        c * algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x g) -
          algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ y g))) :=
  PrimitiveCocycles.step2 s h (fun x : Fin (n + 1) => kindOf s (a + x.1)) (fun _ => ite_eq_or_eq ..) (fun x => (p : ℤ_[p]) ^ x.1) f (fun x => (hf x).1) sep T hT γ hγ
    (deformedCharacter s a n f T γ) (fun _ _ => rfl) (algebraMap (FirstStepSeriesRing O n T) R) cnl 𝔮 dvr hq hX fun x u => by simpa [σC, (hf x).1] using u.map σ

end ArtinAllFieldsProofs.GrowthAtP

import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationLemmaStatements
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter NumberField CategoryTheory
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def P2LinkH2 : Prop := BorelWeil →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ), 0 < N →
  ∀ (p : ℕ) [Fact p.Prime] (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))), ArithmeticGroupCohomology.IsLev Kt →
  ∀ (O : Type) [CommRing O] [IsDomain O] [Algebra ℤ_[p] O] (ι : O →+* ℂ), Function.Injective ι →
  ∀ (k : (E →+* ℂ) → Fin N → ℤ), (∀ τ, StrictAnti (k τ)) →
  ∀ (ext : (E →+* ℂ) → Σ w : AdelicSymplecticBasics.Pl E, (AdelicSymplecticBasics.Fv E w →+* ℂ)),
    (∀ τ, (p : 𝓞 E) ∈ (ext τ).1.asIdeal) → (∀ τ x, (ext τ).2 (algebraMap E (AdelicSymplecticBasics.Fv E (ext τ).1) x) = τ x) →
    (∀ τ, ∀ y ∈ (ext τ).1.adicCompletionIntegers E, ∃ o : O, ι o = (ext τ).2 y) →
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (ArithmeticGroupCohomology.GLq E N) W), ArtinGalois.RCt.IsWt (IntegralWeightHeckeData.wtW k) ρ →
  ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (Np T₁ J Jm : Subgroup (ArithmeticGroupCohomology.GLa E N)) (hT : T₁ ≤ J) (hJm : Jm ≤ J),
    (∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) → (∀ g, g ∈ T₁ ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p b Kt g) → (∀ g, g ∈ J ↔ GLIwahoriLevelData.IsInCongruenceLevel p b Kt g) →
    (∀ g, g ∈ Jm ↔ GLIwahoriLevelData.IsLowerUnipotentCongruence p b g) →
    ∀ lam : T₁ →* Oˣ, IntegralWeightHeckeData.BorelWeilMatchWeights ι lam k ext →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module O V) (σ : Representation O J V) (v : V) (ell : V →ₗ[O] O)
      (σℂ : Representation ℂ (ArithmeticGroupCohomology.GLa E N) W) (B : V →+ Module.Dual ℂ W),
      Module.Free O V ∧ Module.Finite O V ∧ SchwartzLifting.IwahoriModuleHypotheses p Np J Jm T₁ σ hJm hT lam v ell ∧ IntegralWeightHeckeData.IsContragredientLattice p ι σ ρ σℂ B

def Prop2bH2 : Prop := BorelWeil → FiniteDoubleCosetOrbits → ArithmeticGroupHomologyFG →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ), 0 < N →
  ∀ (p : ℕ) [Fact p.Prime] (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))), ArithmeticGroupCohomology.IsLev Kt →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O],
    ¬ IsUnit (p : O) → Finite (O ⧸ Ideal.span {(p : O)}) →
  ∀ (ι : O →+* ℂ), Function.Injective ι →
  ∀ (k : (E →+* ℂ) → Fin N → ℤ), (∀ τ, StrictAnti (k τ)) →
  ∀ (ext : (E →+* ℂ) → Σ w : AdelicSymplecticBasics.Pl E, (AdelicSymplecticBasics.Fv E w →+* ℂ)),
    (∀ τ, (p : 𝓞 E) ∈ (ext τ).1.asIdeal) → (∀ τ x, (ext τ).2 (algebraMap E (AdelicSymplecticBasics.Fv E (ext τ).1) x) = τ x) →
    (∀ τ, ∀ y ∈ (ext τ).1.adicCompletionIntegers E, ∃ o : O, ι o = (ext τ).2 y) →
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (ArithmeticGroupCohomology.GLq E N) W), ArtinGalois.RCt.IsWt (IntegralWeightHeckeData.wtW k) ρ →
  ∀ (Jt : Subgroup (ArithmeticGroupCohomology.GLa E N)), (∀ g, g ∈ Jt ↔ IntegralWeightHeckeData.IsInTameLevel p Kt g) →
  ∀ (T : Type) [CommRing T] [Algebra O T] (opO : T →ₗ[O] MonoidAlgebra O (ArithmeticGroupCohomology.GLa E N)),
    (∀ t, ∀ h ∈ (opO t).coeff.support, ∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w h = 1) →
    (∀ t, opO t ∈ (ArithmeticGroupCohomology.Level.triv O Jt).hecke) →
  ∀ (Tc : Type) [CommRing Tc] [Algebra ℂ Tc] (β : T →+* Tc),
    (∀ (o : O) (t : T), β (algebraMap O T o * t) = algebraMap ℂ Tc (ι o) * β t) →
    Submodule.span ℂ (Set.range β) = ⊤ →
  ∀ θ : Tc →ₐ[ℂ] ℂ,
  ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (Np T₁ J : Subgroup (ArithmeticGroupCohomology.GLa E N)),
    (∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) → (∀ g, g ∈ T₁ ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p b Kt g) → (∀ g, g ∈ J ↔ GLIwahoriLevelData.IsInCongruenceLevel p b Kt g) →
    ∀ lam : T₁ →* Oˣ, IntegralWeightHeckeData.BorelWeilMatchWeights ι lam k ext →
    ∀ (L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N)), L.K = J → L.χ = 1 → ∀ (a : L.Act Tc),
    (∀ t, a.op (β t) - MonoidAlgebra.mapRingHom (ArithmeticGroupCohomology.GLa E N) ι (IntegralWeightHeckeData.tr (opO t)) ∈ L.ideal) →
    ∀ n : ℕ, ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (AutomorphicCohomology.coefficientCohomology a ρ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) n) →
    ∃ t : T, θ (β t) ≠ 0 ∧ ∀ (M : Type) [AddCommGroup M] [Module O M] [Finite M]
      (f : Rep.of (SchwartzModule.rho M Np T₁ lam (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N)) ⟶ Rep.of (SchwartzModule.rho M Np T₁ lam (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N))),
      (∀ φ x, (f.hom φ).1 x = ArithmeticGroupCohomology.transl M (opO t) φ.1 x) → (groupHomology.functor O (ArithmeticGroupCohomology.GLq E N) n).map f = 0

def Prop2bJoin2 : Prop :=
  P2DataH → P2LinkH2 → L1Lift → HeckePreservesSchwartz → HeckePreservesInducedModule → ShapiroHomologyFinitelyGenerated → SchwartzHomologyDuality → UniversalCoefficientsInduced → Prop2bH2

end ArtinAllFieldsProofs.P3_11

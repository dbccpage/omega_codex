import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationStatement
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter NumberField CategoryTheory
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def HeckePreservesSchwartz : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ), 0 < N →
  ∀ (p b : ℕ) [Fact p.Prime], 0 < b → ∀ (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))), ArithmeticGroupCohomology.IsLev Kt →
  ∀ (Np T₁ J Jt : Subgroup (ArithmeticGroupCohomology.GLa E N)) (t : ArithmeticGroupCohomology.GLa E N),
    (∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) → (∀ g, g ∈ T₁ ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p b Kt g) → (∀ g, g ∈ J ↔ GLIwahoriLevelData.IsInCongruenceLevel p b Kt g) →
    (∀ g, g ∈ Jt ↔ IntegralWeightHeckeData.IsInTameLevel p Kt g) → GLIwahoriLevelData.IsDiagPowersAtP p t →
  ∀ (O : Type) [CommRing O] (lam : T₁ →* Oˣ), (∀ τ : T₁, (τ : ArithmeticGroupCohomology.GLa E N) ∈ Jt → lam τ = 1) →
  ∀ x : MonoidAlgebra O (ArithmeticGroupCohomology.GLa E N), (∀ h ∈ x.coeff.support, ∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w h = 1) →
    x ∈ (ArithmeticGroupCohomology.Level.triv O Jt).hecke →
  ∀ (M : Type) [AddCommGroup M] [Module O M], ∀ φ ∈ SchwartzModule.sub M Np T₁ lam, ArithmeticGroupCohomology.transl M x φ ∈ SchwartzModule.sub M Np T₁ lam

def HeckePreservesInducedModule : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ), 0 < N →
  ∀ (p b : ℕ) [Fact p.Prime], 0 < b → ∀ (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))), ArithmeticGroupCohomology.IsLev Kt →
  ∀ (Np T₁ J Jt : Subgroup (ArithmeticGroupCohomology.GLa E N)) (t : ArithmeticGroupCohomology.GLa E N),
    (∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) → (∀ g, g ∈ T₁ ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p b Kt g) → (∀ g, g ∈ J ↔ GLIwahoriLevelData.IsInCongruenceLevel p b Kt g) →
    (∀ g, g ∈ Jt ↔ IntegralWeightHeckeData.IsInTameLevel p Kt g) → GLIwahoriLevelData.IsDiagPowersAtP p t →
  ∀ (O : Type) [CommRing O] {V : Type} [AddCommGroup V] [Module O V] (σ : Representation O J V),
    (∀ j : J, (j : ArithmeticGroupCohomology.GLa E N) ∈ Jt → σ j = 1) →
  ∀ x : MonoidAlgebra O (ArithmeticGroupCohomology.GLa E N), (∀ h ∈ x.coeff.support, ∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w h = 1) →
    x ∈ (ArithmeticGroupCohomology.Level.triv O Jt).hecke →
  ∀ (M : Type) [AddCommGroup M] [Module O M], ∀ F ∈ SchwartzLifting.A M J σ,
    ArithmeticGroupCohomology.transl (V ⊗[O] M) x F ∈ SchwartzLifting.A M J σ ∧
    ∀ (ell : V →ₗ[O] O) (l : ℕ), SchwartzLifting.e Np J t l ell (ArithmeticGroupCohomology.transl (V ⊗[O] M) x F) = ArithmeticGroupCohomology.transl M x (SchwartzLifting.e Np J t l ell F)

structure IntegralWeightHeckeData.IsContragredientLattice {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (p : ℕ) {O : Type} [CommRing O] (ι : O →+* ℂ)
    {J : Subgroup (ArithmeticGroupCohomology.GLa E N)} {V : Type} [AddCommGroup V] [Module O V] (σ : Representation O J V)
    {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (ArithmeticGroupCohomology.GLq E N) W) (σℂ : Representation ℂ (ArithmeticGroupCohomology.GLa E N) W)
    (B : V →+ Module.Dual ℂ W) : Prop where
  semilin : ∀ (o : O) (v : V), B (o • v) = ι o • B v
  basis : ∃ (κ : Type) (e : Module.Basis κ O V), LinearIndependent ℂ (fun i => B (e i)) ∧
    Submodule.span ℂ (Set.range fun i => B (e i)) = ⊤
  rat : ∀ γ, ρ γ = σℂ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N γ)
  atP : ∀ g g' : ArithmeticGroupCohomology.GLa E N, (∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w g') → σℂ g = σℂ g'
  contra : ∀ (j : J) (v : V), B (σ j v) = (B v).comp (σℂ (j : ArithmeticGroupCohomology.GLa E N)⁻¹)

def P2LinkH : Prop := BorelWeil →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ), 0 < N →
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

def SchwartzHomologyDuality : Prop := FiniteDoubleCosetOrbits → ArithmeticGroupHomologyFG →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ), 0 < N →
  ∀ (p b : ℕ) [Fact p.Prime], 0 < b → ∀ (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))), ArithmeticGroupCohomology.IsLev Kt →
  ∀ (Np T₁ J Jt : Subgroup (ArithmeticGroupCohomology.GLa E N)) (t : ArithmeticGroupCohomology.GLa E N),
    (∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) → (∀ g, g ∈ T₁ ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p b Kt g) → (∀ g, g ∈ J ↔ GLIwahoriLevelData.IsInCongruenceLevel p b Kt g) →
    (∀ g, g ∈ Jt ↔ IntegralWeightHeckeData.IsInTameLevel p Kt g) → GLIwahoriLevelData.IsDiagPowersAtP p t →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O],
    ¬ IsUnit (p : O) → Finite (O ⧸ Ideal.span {(p : O)}) →
  ∀ (ι : O →+* ℂ), Function.Injective ι →
  ∀ (V : Type) [AddCommGroup V] [Module O V] [Module.Free O V] [Module.Finite O V] (σ : Representation O J V)
    (W : Type) [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (ArithmeticGroupCohomology.GLq E N) W)
    (σℂ : Representation ℂ (ArithmeticGroupCohomology.GLa E N) W) (B : V →+ Module.Dual ℂ W), IntegralWeightHeckeData.IsContragredientLattice p ι σ ρ σℂ B →
  ∀ (T : Type) [CommRing T] [Algebra O T] (opO : T →ₗ[O] MonoidAlgebra O (ArithmeticGroupCohomology.GLa E N)),
    (∀ t, ∀ h ∈ (opO t).coeff.support, ∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w h = 1) →
    (∀ t, opO t ∈ (ArithmeticGroupCohomology.Level.triv O Jt).hecke) →
  ∀ (Tc : Type) [CommRing Tc] [Algebra ℂ Tc] (β : T →+* Tc),
    (∀ (o : O) (t : T), β (algebraMap O T o * t) = algebraMap ℂ Tc (ι o) * β t) →
    Submodule.span ℂ (Set.range β) = ⊤ →
  ∀ (θ : Tc →ₐ[ℂ] ℂ) (L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N)), L.K = J → L.χ = 1 → ∀ (a : L.Act Tc),
    (∀ t, a.op (β t) - MonoidAlgebra.mapRingHom (ArithmeticGroupCohomology.GLa E N) ι (IntegralWeightHeckeData.tr (opO t)) ∈ L.ideal) →
    ∀ n : ℕ, ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (AutomorphicCohomology.coefficientCohomology a ρ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) n) →
    ∃ t : T, θ (β t) ≠ 0 ∧ ∃ c : ℕ, ∀ (f : Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N)) ⟶ Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N))),
      (∀ F x, (f.hom F).1 x = ArithmeticGroupCohomology.transl (V ⊗[O] O) (opO t) F.1 x) →
      ∀ y, (p : O) ^ c • ((groupHomology.functor O (ArithmeticGroupCohomology.GLq E N) n).map f).hom y = 0

def UniversalCoefficientsInduced : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (p : ℕ) {O V : Type} [CommRing O]
    [IsDomain O] [IsPrincipalIdealRing O] [AddCommGroup V] [Module O V] [Module.Free O V] [Module.Finite O V]
    (J : Subgroup G) (σ : Representation O J V), IsCompact (J : Set G) → IsOpen (J : Set G) →
  ∀ (x : MonoidAlgebra O G),
    (∀ (M : Type) [AddCommGroup M] [Module O M], ∀ F ∈ SchwartzLifting.A M J σ, ArithmeticGroupCohomology.transl (V ⊗[O] M) x F ∈ SchwartzLifting.A M J σ) →
  ∀ {Γ : Type} [Group Γ] (ι : Γ →* G) (n c : ℕ),
    (∀ (f : Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι) ⟶ Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι)), (∀ F g, (f.hom F).1 g = ArithmeticGroupCohomology.transl (V ⊗[O] O) x F.1 g) →
      ∀ y, (p : O) ^ c • ((groupHomology.functor O Γ n).map f).hom y = 0) →
    (∀ y : groupHomology (Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι)) (n - 1), (∃ r : O, r ≠ 0 ∧ r • y = 0) → (p : O) ^ c • y = 0) →
  ∀ (M : Type) [AddCommGroup M] [Module O M]
    (f : Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) ⟶ Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι)), (∀ F g, (f.hom F).1 g = ArithmeticGroupCohomology.transl (V ⊗[O] M) x F.1 g) →
    ∀ y, (p : O) ^ (2 * c) • ((groupHomology.functor O Γ n).map f).hom y = 0

def Prop2bJoin : Prop :=
  P2DataH → P2LinkH → L1Lift → HeckePreservesSchwartz → HeckePreservesInducedModule → ShapiroHomologyFinitelyGenerated → SchwartzHomologyDuality → UniversalCoefficientsInduced → Prop2bH

end ArtinAllFieldsProofs.P3_11

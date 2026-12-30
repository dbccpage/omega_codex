import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.Statement
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.Statement
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter NumberField CategoryTheory
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def IntegralWeightHeckeData.Gam {G Γ : Type} [Group G] [Group Γ] (ι : Γ →* G) (J : Subgroup G) (g : G) : Subgroup Γ :=
  (J.map (MulAut.conj g).toMonoidHom).comap ι

def FiniteDoubleCosetOrbits : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ) (J : Subgroup (ArithmeticGroupCohomology.GLa E N)), IsCompact (J : Set (ArithmeticGroupCohomology.GLa E N)) →
    IsOpen (J : Set (ArithmeticGroupCohomology.GLa E N)) →
    ∃ F : Finset (ArithmeticGroupCohomology.GLa E N), ∀ g, ∃ γ : ArithmeticGroupCohomology.GLq E N, ∃ f ∈ F, ∃ j ∈ J, g = ArithmeticGroupCohomology.rationalToAdelicGL₅ E N γ * f * j

def ArithmeticGroupHomologyFG : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ) (J : Subgroup (ArithmeticGroupCohomology.GLa E N)), IsCompact (J : Set (ArithmeticGroupCohomology.GLa E N)) →
    IsOpen (J : Set (ArithmeticGroupCohomology.GLa E N)) → ∀ (g : ArithmeticGroupCohomology.GLa E N) (O : Type) [CommRing O] [IsNoetherianRing O]
    (W : Rep O (IntegralWeightHeckeData.Gam (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) J g)), Module.Finite O W → ∀ i : ℕ, Module.Finite O (groupHomology W i)

def ShapiroHomologyFinitelyGenerated : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (p : ℕ) [Fact p.Prime] {O V M : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [Algebra ℤ_[p] O]
    [AddCommGroup V] [Module O V] [Module.Finite O V] [AddCommGroup M] [Module O M] (N J Jm J0 : Subgroup G) (t : G)
    (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J) (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O),
    SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell →
    [Module.Finite O M] → ∀ {Γ : Type} [Group Γ] (ι : Γ →* G),
    (∃ F : Finset G, ∀ g, ∃ γ : Γ, ∃ f ∈ F, ∃ j ∈ J, g = ι γ * f * j) →
    (∀ (g : G) (W : Rep O (IntegralWeightHeckeData.Gam ι J g)), Module.Finite O W → ∀ i : ℕ, Module.Finite O (groupHomology W i)) →
    ∀ k : ℕ, Module.Finite O (groupHomology (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι)) k)

def Prop2aAbsH : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (p : ℕ) [Fact p.Prime] {O V M : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [Algebra ℤ_[p] O]
    [AddCommGroup V] [Module O V] [Module.Finite O V] [AddCommGroup M] [Module O M] (N J Jm J0 : Subgroup G) (t : G)
    (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J) (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O),
    SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell →
    Finite (O ⧸ Ideal.span {(p : O)}) → [Finite M] → ∀ {Γ : Type} [Group Γ] (ι : Γ →* G),
    (∃ F : Finset G, ∀ g, ∃ γ : Γ, ∃ f ∈ F, ∃ j ∈ J, g = ι γ * f * j) →
    (∀ (g : G) (W : Rep O (IntegralWeightHeckeData.Gam ι J g)), Module.Finite O W → ∀ i : ℕ, Module.Finite O (groupHomology W i)) →
    ∀ k : ℕ, Finite (groupHomology (Rep.of (SchwartzModule.rho M N J0 lam ι)) k)

def Prop2aAbsJoin : Prop := L1Lift → ShapiroHomologyFinitelyGenerated → Prop2aAbsH

def Prop2aH : Prop := BorelWeil → FiniteDoubleCosetOrbits → ArithmeticGroupHomologyFG →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ), 0 < N →
  ∀ (p : ℕ) [Fact p.Prime] (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))), ArithmeticGroupCohomology.IsLev Kt →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O] [Algebra ℤ_[p] O], Finite (O ⧸ Ideal.span {(p : O)}) →
  ∀ (ι : O →+* ℂ), Function.Injective ι →
  ∀ (k : (E →+* ℂ) → Fin N → ℤ), (∀ τ, StrictAnti (k τ)) →
  ∀ (ext : (E →+* ℂ) → Σ w : AdelicSymplecticBasics.Pl E, (AdelicSymplecticBasics.Fv E w →+* ℂ)),
    (∀ τ, (p : 𝓞 E) ∈ (ext τ).1.asIdeal) → (∀ τ x, (ext τ).2 (algebraMap E (AdelicSymplecticBasics.Fv E (ext τ).1) x) = τ x) →
    (∀ τ, ∀ y ∈ (ext τ).1.adicCompletionIntegers E, ∃ o : O, ι o = (ext τ).2 y) →
  ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (Np T₁ : Subgroup (ArithmeticGroupCohomology.GLa E N)),
    (∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) → (∀ g, g ∈ T₁ ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p b Kt g) →
    ∀ lam : T₁ →* Oˣ, IntegralWeightHeckeData.BorelWeilMatchWeights ι lam k ext →
    ∀ (M : Type) [AddCommGroup M] [Module O M] [Finite M] (n : ℕ),
      Finite (groupHomology (Rep.of (SchwartzModule.rho M Np T₁ lam (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N))) n)

def Prop2aJoin : Prop := P2DataH → ExistsHighestWeightLatticeDatum → Prop2aAbsH → Prop2aH

end ArtinAllFieldsProofs.P3_11

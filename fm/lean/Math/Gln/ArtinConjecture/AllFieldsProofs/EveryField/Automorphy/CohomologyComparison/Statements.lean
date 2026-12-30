import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
import Gln.ArtinConjecture.AllFields.Chains.BarComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison
open ArtinAllFields.Ch ArtinAllFields.Cx CategoryTheory

def KillsInhomogeneousHomology {k G V : Type} [CommRing k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (φ : V →ₗ[k] V) (n : ℕ) : Prop :=
  ∀ x : (Fin n → G) →₀ V, ArtinAllFields.Top.HomotopyCayleyHamilton.dd ρ n (n - 1) x = 0 →
    ∃ y : (Fin (n + 1) → G) →₀ V, Finsupp.mapRange.linearMap φ x = ArtinAllFields.Top.HomotopyCayleyHamilton.dd ρ (n + 1) n y

def CoK {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (φ : V →ₗ[k] V) (n : ℕ) : Prop :=
  ∀ c : (Fin n → G) → Module.Dual k V,
    ((groupCohomology.inhomogeneousCochains (Rep.of ρ.dual)).d n (n + 1)).hom c = 0 →
    ∃ b : (Fin (n - 1) → G) → Module.Dual k V,
      (fun g => (c g).comp φ) = ((groupCohomology.inhomogeneousCochains (Rep.of ρ.dual)).d (n - 1) n).hom b

abbrev hk {N : ℕ} {K W : Type} [Field K] [NumberField K] [AddCommGroup W] {ι : Type} (v : ι → Pl K) (k : ι → ℕ) :
    ι → (GA K N → W) → (GA K N → W) := fun j => ArtinAllFields.Cx.heckeP (v j) (k j)

def psi {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (Sj : Finset (AdelicSymplecticBasics.Pl E)) {ι : Type} (v : ι → AdelicSymplecticBasics.Pl E) (k : ι → ℕ) :
    FreeAlgebra ℂ ι →ₐ[ℂ] AutomorphicCohomology.TS Sj N :=
  FreeAlgebra.lift ℂ fun j =>
    if h : v j ∉ Sj ∧ 1 ≤ k j ∧ k j ≤ N then
      ((-1 : ℂ) ^ k j * (Ideal.absNorm (v j).asIdeal : ℂ) ^ (k j).choose 2) • MvPolynomial.X (⟨v j, h.1⟩, ⟨k j - 1, by omega⟩)
    else if k j = 0 then 1 else 0

def AlgAtF {p : ℕ} [Fact p.Prime] (E : CharactersWithLocalConditions.Fld) [NumberField E] (ι : PadicAlgCl p ≃+* ℂ) {N : ℕ} (J : Subgroup (GA E N))
    (W : Rep.{0} ℂ J) : Prop :=
  Module.Finite ℂ W ∧ ∃ (m d k : ℕ) (σ : Fin m → (ArtinSoluble.Z.K.Af E →+* PadicAlgCl p)) (b : Module.Basis (Fin d) ℂ W)
    (P : Fin d → Fin d → MvPolynomial (Fin m × Fin N × Fin N) ℂ), (∀ i, Continuous (σ i)) ∧
    ∀ (j : J) (a c : Fin d), b.repr (W.ρ j (b c)) a * (∏ i, ι (σ i (j : GA E N).val.det)) ^ k =
      MvPolynomial.eval (fun z => ι (σ z.1 ((j : GA E N).val z.2.1 z.2.2))) (P a c)

def CoefFacts : Prop := ∀ (p N : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Side p K) (T : Set (Pl K))
  (J : Subgroup (GA K N)) (W : Rep.{0} ℂ J) (ι : Type) (v : ι → Pl K) (k : ι → ℕ),
  (∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers K) ∈ w.asIdeal)) → ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J → (∀ j, v j ∉ T) →
  (X.sys (compactIndMaximalTame p K N T J W) ∅).Valid ∧
  (∀ (γ : GeneralLinearOver K N), ∀ f ∈ compactIndMaximalTame p K N T J W, (X.sys (compactIndMaximalTame p K N T J W) ∅).ρ γ f ∈ compactIndMaximalTame p K N T J W) ∧
  (∀ j, ∃ g : compactIndMaximalTame p K N T J W →ₗ[ℂ] compactIndMaximalTame p K N T J W, ∀ f : compactIndMaximalTame p K N T J W,
    (g f : GA K N → W) = hk (N := N) v k j f) ∧
  HStable (X.sys (compactIndMaximalTame p K N T J W) ∅) (hk (N := N) (W := W) v k)

def YZeroRes : Prop := ∀ (p N : ℕ) (K R W : Type) [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  (X : Side p K) (𝒮 : Submodule R (GA K N → W)) (ι : Type) (h : ι → (GA K N → W) → (GA K N → W)),
  (X.sys 𝒮 ∅).Valid → HStable (X.sys 𝒮 ∅) h → ∀ σ ⊆ Finset.Ioo 0 N, ∀ (n : ℤ) (T : FreeAlgebra R ι),
  KillsChainHomology (Φstd X 𝒮 σ) (act (Φstd X 𝒮 σ) h T) n → KillsChainHomology (Y X 𝒮 σ 0) (act (Y X 𝒮 σ 0) h T) n

def BarKills : Prop := ∀ (p N : ℕ) (K R W : Type) [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  (X : Side p K) (𝒮 : Submodule R (GA K N → W)) (ι : Type) (h : ι → (GA K N → W) → (GA K N → W))
  (hs : ∀ (γ : GeneralLinearOver K N), ∀ f ∈ 𝒮, (X.sys 𝒮 ∅).ρ γ f ∈ 𝒮)
  (hl : ∀ j, ∃ g : 𝒮 →ₗ[R] 𝒮, ∀ f : 𝒮, (g f : GA K N → W) = h j f),
  (X.sys 𝒮 ∅).Valid → HStable (X.sys 𝒮 ∅) h → ∀ σ ⊆ Finset.Ioo 0 N, ∀ (n : ℕ) (T : FreeAlgebra R ι),
  KillsInhomogeneousHomology (parabolicSubmoduleRep X 𝒮 σ hs) (hEnd 𝒮 h hl T) n → KillsChainHomology (Φstd X 𝒮 σ) (act (Φstd X 𝒮 σ) h T) n

def DualKills : Prop := ∀ (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
  (φ : V →ₗ[k] V), (∀ g, φ ∘ₗ ρ g = ρ g ∘ₗ φ) → ∀ n : ℕ, CoK ρ φ n → KillsInhomogeneousHomology ρ φ n

def CohBridge : Prop := ∀ (p N : ℕ) [Fact p.Prime] (E : CharactersWithLocalConditions.Fld) [NumberField E] (X : Side p E) (T : Set (Pl E))
  (J : Subgroup (GA E N)) (W : Rep.{0} ℂ J) (ιc : PadicAlgCl p ≃+* ℂ),
  (∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal)) → ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J → AlgAtF E ιc J W →
  ∀ σ ⊆ Finset.Ioo 0 N, ∃ (m : AdelicSymplecticBasics.Pl E → ℕ) (d : ℕ) (W' : ArithmeticGroupCohomology.GLq E N →* Matrix (Fin d) (Fin d) ℂ),
  ArtinGalois.RCt.IsAlgebraicRepresentationGL W' ∧ (∀ w : AdelicSymplecticBasics.Pl E, (p : NumberField.RingOfIntegers E) ∉ w.asIdeal → m w = 0) ∧
  ∀ (Sj : Finset (AdelicSymplecticBasics.Pl E)) (ι : Type) (v : ι → AdelicSymplecticBasics.Pl E) (k : ι → ℕ), (∀ j, v j ∉ Sj) → (∀ j, v j ∉ T) →
  (∀ w ∈ T, w ∈ Sj) →
  ∀ (hs : ∀ (γ : GeneralLinearOver E N), ∀ f ∈ compactIndMaximalTame p E N T J W, (X.sys (compactIndMaximalTame p E N T J W) ∅).ρ γ f ∈ compactIndMaximalTame p E N T J W)
    (hl : ∀ j, ∃ g : compactIndMaximalTame p E N T J W →ₗ[ℂ] compactIndMaximalTame p E N T J W, ∀ f : compactIndMaximalTame p E N T J W,
      (g f : GA E N → W) = hk (N := N) v k j f)
    (a : (AutomorphicCohomology.principalLevel₂ N m).Act (AutomorphicCohomology.TS Sj N)), AutomorphicCohomology.IsSph a → ∀ (n : ℕ) (t : FreeAlgebra ℂ ι),
  (∀ x : AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep (W'.comp (AutomorphicCohomology.standardParabolic E N σ).subtype)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E N).comp (AutomorphicCohomology.standardParabolic E N σ).subtype) n,
      psi (N := N) Sj v k t • x = 0) →
  CoK (parabolicSubmoduleRep X (compactIndMaximalTame p E N T J W) σ hs) (hEnd (compactIndMaximalTame p E N T J W) (hk v k) hl t) n

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison

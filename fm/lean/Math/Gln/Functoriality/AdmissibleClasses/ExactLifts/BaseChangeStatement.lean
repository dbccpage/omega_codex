import Gln.Functoriality.AdmissibleClasses.ExactLifts.Statement
open NumberField Filter Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleClasses.E
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le IsSplitOrSphericalAt DwI)
open TotallyRealFunctoriality (WhittakerFamily ForAllExtensions)
open CyclicBaseChange.C (ArchEntireContinuation IAb OrderLeInCriticalStrip invArchRankinSelbergL)
open SolubleTowers.N (wS IndS CharacterSystemRestriction IsExactInduction IsExactBaseChange₂ AIx BCx)
open AdmissibleField.In (isobaricFamily ResInf)
section
variable {F K : Fld} [NumberField F] [NumberField K]
def GIw (h : F ≤ K) (τ : CF K) (A : Isob F) (c : AutomorphicTensorProduct.Pl F → ℂ) : Prop := τ.f.Unitary ∧ AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h {τ} A ∧ True ∧
  (∀ v, c v ≠ 0) ∧ (∀ᶠ v in cofinite, c v = 1) ∧ True ∧
  (∀ v (χ : Chr (ptV F v)), Continuous χ → MeromorphicEq (fun s => ∏ w ∈ ov h v, gam (localComponentClass τ.f w) (ch (cN h w χ)) (ψv w) s)
     fun s => c v * (A.map fun π => gam (localComponentClass π.f v) (ch χ) (ψv v) s).prod) ∧
  ∀ (χ : Hecke F) (x y : ℂ → ℂ) (x' y' : CF F → ℂ → ℂ), UH χ →
    RankinSelbergTheory.Gam τ.f ((Hecke.one K).cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ)) x y →
    (∀ π ∈ A, RankinSelbergTheory.Gam π.f ((Hecke.one F).cusp.tw χ) (x' π) (y' π)) →
    ∀ s, (∏ᶠ v, c v) * x s * (A.map fun π => y' π s).prod = (A.map fun π => x' π s).prod * y s
def MonAt (X A : Isob F) (v : AutomorphicTensorProduct.Pl F) (c C₀ : ℂ) (N : ℕ) (Y : ℂ → ℂ) : Prop :=
  ∀ (Q Qd : CF F → CF F → Polynomial ℂ) (ε : CF F → CF F → ℂ → ℂ),
    (∀ σ ∈ X, ∀ a ∈ A, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (σ.f.loc v) (a.f.loc v) (ψv v) (Q σ a) (Qd σ a) (ε σ a)) →
    (∀ σ ∈ X, ∀ a ∈ A, Q σ a = 1 ∧ Qd σ a = 1) ∧ ∀ s, c ^ N * (X.map fun σ => (A.map fun a => ε σ a s).prod).prod = C₀ * Y s
end
def G1w : Prop := ForAllExtensions fun _ _ _ _ h => ∀ τ A, τ.f.Unitary → AutomorphicTensorProduct.Unit A → IsWeakAutomorphicInduction h {τ} A → ∃ c, GIw h τ A c
def ArchimedeanIwahoriBaseChange : Prop := ForAllExtensions fun k k' _ _ h => IsTotallyComplex k' → ∀ (A : Isob k) (n : ℕ) (hn : 0 < n), AutomorphicTensorProduct.Unit A → rank A = n + 1 →
  ∃ (ω : Hecke k') (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k' (n + 1) → ℂ)) (C₀ : ℂ), UH ω ∧ WhittakerFamily ω 𝒲 ∧ C₀ ≠ 0 ∧
    (∀ w, IsSplitOrSphericalAt h A (und h w) → ccM ((DwI h A w).bind supp) = lch ω w) ∧
    ∀ (τ : Cusp k' (Fin n)) (X : Isob k) c G, GIw h (cf τ hn) X c → IsIsobaricArchimedeanGamma X A G → ∃ a a', ArchEntireContinuation 𝒲 τ a a' ∧ IAb a a' ∧
      OrderLeInCriticalStrip a (fun s => (X.map fun σ => (A.map fun π => invArchRankinSelbergL σ.f π.f s).prod).prod) ∧
      MeromorphicEq G fun s => (∏ᶠ v, c v) ^ (n + 1) * C₀ * (a s / a' s)
def MonomialSimpleTypes : Prop := ForAllExtensions fun k K _ _ h => ∀ (A : Isob k) (n : ℕ) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl k) (t : ∀ w : AutomorphicTensorProduct.Pl K, SimpleTraceFormula.SimpleSupercuspidalType w n),
  AutomorphicTensorProduct.Unit A → 2 ≤ n → rank A = n + 1 → (∀ a ∈ isobaricSupport A v, ∃ χ : Chr (ptV k v), Continuous χ ∧ a = ch χ) →
  ∃ (C₀ : ℂ) (f : AutomorphicTensorProduct.Pl K → ℤ), C₀ ≠ 0 ∧ ∀ (τ : Cusp K (Fin n)) (X : Isob k) c (l : AutomorphicTensorProduct.Pl K → ℂ), GIw h (cf τ hn) X c →
    (∀ w ∈ ov h v, (t w).In (τ.loc w) (l w)) → MonAt X A v (c v) C₀ (n + 1) fun s => ∏ w ∈ ov h v, (l w * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ f w
def MonomialPrincipalSeriesTypes : Prop := ForAllExtensions fun k K _ _ h => ∀ (A : Isob k) (n : ℕ) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl k) (lam : ∀ w : AutomorphicTensorProduct.Pl K, Fin n → Chr (ptV K w)),
  AutomorphicTensorProduct.Unit A → rank A = n + 1 → SphI A v → (∀ w ∈ ov h v, ∀ j, Tame (lam w j) ∧ ¬ EqU (lam w j) 1) →
  ∃ (C₀ : ℂ) (f : AutomorphicTensorProduct.Pl K → ℤ), C₀ ≠ 0 ∧ ∀ (τ : Cusp K (Fin n)) (X : Isob k) c (l : AutomorphicTensorProduct.Pl K → ℂ), GIw h (cf τ hn) X c →
    (∀ w ∈ ov h v, PrincipalSeriesInertialSupport τ w (lam w) (l w)) →
    MonAt X A v (c v) C₀ (n + 1) fun s => ∏ w ∈ ov h v, (l w * (SymplecticTransfer.qv w : ℂ) ^ (-(n * s))) ^ f w
def Sol : Prop := ForAllExtensions fun k K _ _ h => IsTotallyComplex K → ∀ (A : Isob k) (n : ℕ) (hn : 0 < n) (R V : Finset (AutomorphicTensorProduct.Pl k))
  (t : ∀ w : AutomorphicTensorProduct.Pl K, SimpleTraceFormula.SimpleSupercuspidalType w n) (lam : ∀ w : AutomorphicTensorProduct.Pl K, Fin n → Chr (ptV K w)), AutomorphicTensorProduct.Unit A → 2 ≤ n → rank A = n + 1 → HasCharacterSupports A →
  R.Nonempty → Disjoint R V → (∀ v ∉ R, SphI A v) → (∀ w, und h w ∈ V → AreRegularTameCharacters (lam w) ∧ ∀ j, ¬ EqU (lam w j) 1) →
  (∀ (τ : Cusp K (Fin n)) (l : AutomorphicTensorProduct.Pl K → ℂ), τ.Unitary → (∀ w, und h w ∈ R → (t w).In (τ.loc w) (l w)) →
    (∀ w, und h w ∈ V → PrincipalSeriesInertialSupport τ w (lam w) (l w)) → ∃ X : Isob k, AutomorphicTensorProduct.Unit X ∧ IsWeakAutomorphicInduction h {cf τ hn} X ∧ ∀ σ ∈ X, n + 1 < σ.rk) →
  ∃ A' : Isob K, rank A' = n + 1 ∧ ∀ w, und h w ∉ R → und h w ∉ V →
    SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)
def TSol : Prop := G1w → ArchimedeanIwahoriBaseChange → MonomialSimpleTypes → MonomialPrincipalSeriesTypes → CuspFormPrescribedLocalTypes → Sol
def WeakBaseChangeUnitary : Prop := ForAllExtensions fun k K _ _ h => SolubleTowers.N.TPx k → (∃ R : Isob k, AutomorphicTensorProduct.Unit R ∧ IsWeakAutomorphicInduction h (CMBaseChange.heckeCharIsobaric (Hecke.one K)) R) →
  ∀ (A : Isob k) (A' : Isob K), AutomorphicTensorProduct.Unit A → WBC h A A' → AutomorphicTensorProduct.Unit A'
def BaseChangeZeroReductionOfSoluble : Prop := Sol → WeakBaseChangeUnitary → BaseChangeZeroReduction
def LocTw : Prop := ForAllExtensions fun k E _ _ h => ∀ P : Ideal Zb, P.IsMaximal →
  (∀ g ∈ Dec P ⊓ Gal k, ∀ a ∈ Dec P ⊓ Gal E, g * a * g⁻¹ ∈ Gal E) →
  ∃ (k₁ : Fld) (_ : NumberField k₁) (n : ℕ), SolubleTowers.PrimeCyclicTowerLe n k k₁ ∧ Dec P ⊓ Gal k₁ = Dec P ⊓ Gal E
def TwEx : Prop := ∀ (E E₁ : Fld) [NumberField E] [NumberField E₁] (h : E ≤ E₁) (n : ℕ), SolubleTowers.PrimeCyclicTowerLe n E E₁ →
  ∀ A : Isob E, AutomorphicTensorProduct.Unit A → ∃ A₁ : Isob E₁, AutomorphicTensorProduct.Unit A₁ ∧ WBC h A A₁ ∧
    ∀ P : Ideal Zb, P.IsMaximal → Dec P ⊓ Gal E ≤ Gal E₁ → wS A₁ P = wS A P
def LocSol : Prop := ∀ (k N : Fld) [NumberField k] [NumberField N] (Γ : Type) [Group Γ] (φ : Gal k →* Γ) (P : Ideal Zb), P.IsMaximal →
  (∀ g : Gal k, (g : G) ∈ Gal N → φ g = 1) → Group.IsSolvable (((Dec P).subgroupOf (Gal k)).map φ)
def LemX : Prop := ForAllExtensions fun k E _ _ h => SolubleTowers.N.TPx k → (∀ P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam k P hP)) → BCw h →
  (∃ R : Isob k, AutomorphicTensorProduct.Unit R ∧ IsWeakAutomorphicInduction h (CMBaseChange.heckeCharIsobaric (Hecke.one E)) R) → ∀ P : Ideal Zb, P.IsMaximal → Dec P ⊓ Gal k ≤ Gal E →
  (∀ t ∈ Gal k, (∀ a, a ∈ Gal E ↔ t * a * t⁻¹ ∈ Gal E) ∨
    ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → wS A' (t⁻¹ • P) = CharacterSystemRestriction E (wS A) (t⁻¹ • P)) →
  ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → wS A' P = CharacterSystemRestriction E (wS A) P
def GaloisBaseChangeAtInfinity : Prop := ForAllExtensions fun k E _ _ h => IsTotallyComplex k → GalOver k E → SolubleTowers.N.TPx k →
  (∃ R : Isob k, AutomorphicTensorProduct.Unit R ∧ IsWeakAutomorphicInduction h (CMBaseChange.heckeCharIsobaric (Hecke.one E)) R) →
  ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ResInf h (isobaricFamily A) (isobaricFamily A')
def ExactBaseChangeReductionOfTwists : Prop := LocTw → TwEx → LocSol → LemX → GaloisBaseChangeAtInfinity → ExactBaseChangeReduction
end AdmissibleClasses.E

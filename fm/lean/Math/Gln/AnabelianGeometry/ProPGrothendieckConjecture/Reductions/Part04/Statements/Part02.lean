import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part04.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part04.Statements.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.ProPStabiliserStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.Part04

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.R
open Module IntermediateField Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.FourPuncturedLine ProPGrothendieck.FourPuncturedLine.K Filter Matrix TensorProduct
open ProPGrothendieck.AbsoluteGenusZero.N (Cy ConstantPreservingAutomorphisms CarriesFunctionTo)
open scoped PadicComplex
section
variable {p : ℕ} [Fact p.Prime] (K : Subfield (PadicAlgCl p))
def Tm : Prop := ∃ φ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, ∀ y, ‖y‖ ≤ 1 → ‖φ y - y ^ p‖ < 1
variable {K} in
def HasPeriodMatrixInertiaTraceZero [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))] (r : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* S.M2 (PadicAlgCl p)) : Prop := ∃ a g, (∀ y, ‖y‖ ≤ 1 → ‖g y - y‖ < 1) ∧ (a g).trace = 0 ∧ N.Pq r a
end
def LocalGlobalComparisonFive : Prop := ∀ (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))] (K : Subfield (PadicAlgCl p)) [NumberField K] [NumberField.IsTotallyReal K] r r', p ≠ 2 → Odd (Module.finrank ℚ K) → 1 < Module.finrank ℚ K →
  (∀ g : PadicAlgCl p ≃+* PadicAlgCl p, ∀ y ∈ K, ‖g y‖ = ‖y‖) → Rq (K := K) r → Rq (K := K) r' → (∀ σ, (∀ y, ‖σ y‖ = ‖y‖) → r' σ = r σ) → p = 3 → Tm K → HasPeriodMatrixInertiaTraceZero r → Ht r →
  ∃ c : Finset (PadicAlgCl p), ∀ σ, (∀ y ∈ c, σ y = y) → r' σ = r σ
def LimitOfPowers : Prop := A3 fun _ _ _ _ _ _ X => ∀ g, (∃ᶠ m in atTop, ∃ θ ω r, ∃ k : ℕ, IsRigidPlaneOfLevel X m θ ω r ∧ r (X.M.j g) = r (X.M.j (X.Φ.x (ofAdd 1))) ^ k) → X.Φ.ey g = 1
def SwappedCharacterPeriods : Prop := ∀ (l : ℕ) [Fact l.Prime] (G Z : Type) [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] (C : Cy l G Z) (L : IntermediateField ℚ_[l] (PadicAlgCl l)) (μ : G → Fin 2 → L) (ρ : G → Matrix (Fin 2) (Fin 2) (PadicAlgCl l)) g (j : L →ₗ[ℚ_[l]] Z),
  InertiaNormalisesDeepGroup C → FiniteDimensional ℚ_[l] L → ρ 1 = 1 → (∀ σ ∈ C.H ⊔ C.I, ∀ σ' ∈ C.H ⊔ C.I, ρ (σ * σ') = ρ σ * ρ σ') → (∀ σ ∈ C.H, ρ σ = (diagonal (μ σ)).map (↑) ∧ ∀ v, j (μ σ 0 * v) = C.t σ (j v)) → j ≠ 0 → g ∈ C.I → (∀ i, ρ g i i = 0) →
  ∀ (R : Type) [CommRing R] [Algebra ℚ_[l] R] ac φ χ lg ε s (u : ℚ_[l]), IsBoundedLogarithmOnCover C ac φ χ lg ε s u → Function.Injective lg → ¬ IsSquare (algebraMap _ L u) → (∀ σ ∈ C.H, μ σ 0 * μ σ 1 = algebraMap _ _ (χ σ)) →
  (∃ W : Matrix (Fin 2) (Fin 2) (L ⊗[ℚ_[l]] R), (∀ σ ∈ C.H, MatrixIntertwiningCondition W (ac σ) (diagonal (μ σ)) 1) ∧ ∃ t ∈ CharacterPeriods C ac φ χ, t ≠ 0 ∧ ∃ c : (L ⊗[ℚ_[l]] R)ˣ, W.det = c.1 * 1 ⊗ₜ t) ∧
  ∃ (W : Matrix (Fin 2) (Fin 2) (PadicAlgCl l ⊗[ℚ_[l]] R)) (b : G → _), (∀ t ∈ CharacterPeriods C ac φ χ, t ≠ 0 → W.det ∣ 1 ⊗ₜ t) ∧ (∀ σ ∈ C.H, MatrixIntertwiningCondition W (ac σ) (ρ σ) 1) ∧ (∀ σ ∈ C.I, MatrixIntertwiningCondition W (ac σ) (ρ σ) (b σ)) ∧ (b g).trace = 0
variable (p : ℕ) [Fact p.Prime]
def OneTailNearMinusThree : Prop := p = 3 → ∀ᶠ m in atTop, ∀ (β : ℕ) (F : Type) [Field F] [Algebra (PadicAlgCl p) F] ζ (u y : F) d (P : F → ValuationSubring F → Prop), p ^ m ∣ β + 3 → C.SatisfiesComponentEquations (p ^ (m + 1)) β (1 : PadicAlgCl p) ζ u y d →
  (∀ r U, P r U ↔ ∀ c : PadicAlgCl p, (algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ F c) = 1)) → ∃ r s : F, Transcendental (PadicAlgCl p) r ∧ d r = r ∧
    (∃ c : PadicAlgCl p, ‖c‖ < 1 ∧ (d ^ p ^ m) s = 1 + s + c • s) ∧ (∃ U, P r U ∧ s ∈ U) ∧ ∀ U, P r U → s ∈ U → U.valuation (s ^ p - s - r ^ 2) < 1
def DegenerationAtCusp : Prop := ForAllFunctionFieldGaloisMaps p fun Ω _ _ t X j => ∀ (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (W : ValuationSubring Ω) (e : W →+* PadicAlgCl p) (u : F) m θ ω ψ, (∀ y, e y = 0 ↔ W.valuation y < 1) → W.valuation t < 1 →
  Cv (PadicAlgCl p)⟮u⟯ ∅ → m ≠ 0 → IsPrimitiveRoot θ (p ^ (m + 1)) → ω ^ 3 = 1 → IsMemberCharacter X θ ω ψ → ∃ (ζ : PadicAlgCl p) (y : F) (β : ℕ) (d : Ge (PadicAlgCl p)⟮u⟯) (δ : End ℚ_[p] (CuspKillingMapsOnCovering X ψ)) (o : CuspKillingMapsOnCovering X ψ →ₗ[ℚ_[p]] AbsoluteGenusZero.N.PadicH1OfSubfield p (PadicAlgCl p)⟮u, y⟯),
    IsPrimitiveRoot ζ (p ^ (m + 1)) ∧ Cv (PadicAlgCl p)⟮u, y⟯ ∅ ∧ d.1 y = ζ • y ∧ p ^ m ∣ β + 3 ∧ y ^ p ^ (m + 1) * (u - 1) = u ^ (β + 1) ∧ (∃ l ∈ C.CyclotomicNewPart p m δ, o l ≠ 0) ∧
    (∀ l, CarriesClassTo (fun y z => z = X.A.N.S.c 3 (ofAdd 1) * y * (X.A.N.S.c 3 (ofAdd 1))⁻¹) l (δ l) ∧ CarriesFunctionTo d.1 (o l).1 (o (δ l)).1) ∧ ∀ (γ : Ω ≃ₐ[ℚ⟮t⟯] Ω) (a : ConstantPreservingAutomorphisms (PadicAlgCl p) F), SmC W e γ a.1.2 → a.1.1 u = u → a.1.1 y = y →
      ∃ (b : _) (T : End ℚ_[p] _), X.A.N.π b = j γ ∧ ∀ l, CarriesClassTo (fun y z => X.A.N.j z = b * X.A.N.j y * b⁻¹) l (T l) ∧ CarriesFunctionTo a.1.1 (o l).1 (o (T l)).1
def A5 (T : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω), Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω) → ∀ W : ValuationSubring Ω, (W →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω) [IsAlgClosed Ω] S (W : ValuationSubring Ω) (e : W →+* PadicAlgCl p), Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → IsSectionPreimage p t S → (∀ y, e y = 0 ↔ W.valuation y < 1) →
    (∀ γ ∈ S, ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ c c' : W, IsAlgebraic ℚ c.1 → c'.1 = γ c → e c' = σ (e c)) → C.Kw p t W γ) → T Ω t S W e
def U5 : Prop := A5 p fun _ _ _ t S W _ => W.valuation (t * (1 - t)) ≠ 1 → ∀ γ ∈ S, C.Kw p t W γ
def SectionKeepsCuspTorus : Prop := A5 p fun Ω _ _ t S W _ => p = 3 → W.valuation t < 1 → ∀ [CharZero Ω] [IsAlgClosed Ω] X j, ArisesFromFunctionField (p := p) (t := t) X j → G.ArisesFromTower X j → ∀ᶠ m in atTop, ∀ θ ω r, IsRigidPlaneOfLevel X m θ ω r → ∀ γ ∈ S, ∀ δ : Ω ≃ₐ[ℚ⟮t⟯] Ω,
  (p : ℤ_[p]) ^ m ∣ cy p ℚ _ (X.M.π (j γ)) - 1 → (∀ z ∈ W, W.valuation (δ z - z) < 1) → Commute (r (j γ)) (r (j δ))
variable [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))]
def LocalClausesAtCusp : Prop := A5 p fun Ω _ _ t S W e => p = 3 → W.valuation t < 1 → ∀ [CharZero Ω] [IsAlgClosed Ω] X j, ArisesFromFunctionField (p := p) (t := t) X j → G.ArisesFromTower X j → ∀ᶠ m in atTop, ∀ θ ω r (ρ : (PadicAlgCl p ≃ₐ[Subfield.closure {θ + θ⁻¹}] PadicAlgCl p) →* _),
  IsRigidPlaneOfLevel X m θ ω r → (∀ γ ∈ S, ∀ σ : PadicAlgCl p ≃ₐ[Subfield.closure {θ + θ⁻¹}] PadicAlgCl p, SmC W e γ σ → ρ σ = r (j γ)) → HasPeriodMatrixInertiaTraceZero ρ ∧ Ht ρ
def OfC : Prop := (N.SY4 → HilbertEigenformVarieties.ParallelWeightTwoVarietyOddDegree → HilbertEigenformVarieties.PlaneDeterminedByOnePlaceThree → LocalGlobalComparisonFive) ∧ (IrreducibleOnFiniteIndex → LimitOfPowers) ∧ (C.TowerOverComponent → DegenerationAtCusp p) ∧ (LocalGlobalComparisonFive → IrreducibleOnFiniteIndex → FinitelyRamified₃ p → LocalClausesAtCusp p → SectionKeepsCuspTorus p) ∧ (p = 3 → FourthReductionStatement → IrreducibleOnFiniteIndex → LimitOfPowers → E3 p → SectionKeepsCuspTorus p → U5 p)
end ProPGrothendieck.GrothendieckReductions.R

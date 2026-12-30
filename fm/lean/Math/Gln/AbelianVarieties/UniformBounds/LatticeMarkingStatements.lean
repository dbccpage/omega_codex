import Gln.AbelianVarieties.UniformBounds.GaloisLattices

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds
open Matrix Module
open SiegelZilberPink (Pt Mat SymplecticIndex siegel cx Mark ComparableToWeights)
open SiegelZilberPink.MumfordTateComplexityBound (Fld)
open SiegelEffective (Big)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def CoherentResidueProperties : Prop := (∀ x, x ∈ ProfiniteIntegerRing ↔ ∀ (N N' : ℕ+) (m : ℤ), (N : ℕ) ∣ N' → x N' = m → x N = m) ∧
  (∀ (m : ℤ) (x : ProfiniteIntegerRing), m ≠ 0 → m • x = 0 → x = 0) ∧ (∀ (n : ℕ+) (x : ProfiniteIntegerRing), x.1 n = 0 ↔ ∃ y, x = (n : ℕ) • y) ∧
  (∀ (a b : ℤ) (x : ProfiniteIntegerRing), a • x = b → a ∣ b) ∧ ∀ x : ProfiniteIntegerRing, (∀ n, IsUnit (x.1 n)) → IsUnit x
def IS1 : Prop := Two fun {Γ ι κ} _ _ _ _ _ L L' => (∀ Δ, Sat (Hom L L' Δ)) ∧ Isog L L ∧
  (Isog L L' → Isog L' L ∧ (∀ L₁ : Sys Γ ι, Isog L₁ L → Isog L₁ L') ∧ ∀ χ, Pol χ L' → Pol χ L) ∧
  (∀ (L₁ : Sys Γ ι) (L₁' : Sys Γ κ), Isog L₁ L → Isog L₁' L' → Isog (L₁.sum L₁') (L.sum L')) ∧
  ∀ χ E E', Inv χ L E → Inv χ L' E' → Inv χ (L.sum L') (fromBlocks E 0 0 E')
def ConjugationAlongIsogenies : Prop := Two fun L L' => (Isog L L' → Nor L' L' → Nor L L) ∧
  (Nor L L → Nor L L' → Nor L' L → Nor L' L' → Nor (L.sum L') (L.sum L')) ∧
  ∀ (μ : Type) [Fintype μ] [DecidableEq μ], (Nor L L → Nor (L.pow μ) (L.pow μ)) ∧ ∀ χ, Pol χ L → Pol χ (L.pow μ)
def AdjointClosureOfEndomorphisms : Prop := One fun L => ∀ χ E Δ, Inv χ L E → Adj (L.jᵀ * zc ℝ E) (Hom L L Δ) ∧
  ∀ y ∈ Hom L L Δ, (∀ z ∈ Hom L L Δ, (y * z).trace = 0) → y = 0
def AVG : Prop := One fun {_ ι} _ _ _ L => ∀ χ N Δ, Pol χ L → Nor L L → Proj (Hom L L ⊥) N →
  ∃ m ≤ 4 ^ (card ι * card ι), Proj (Hom L L Δ) (m * N)
def SublatticeBasis : Prop := One fun {Γ ι} _ _ _ L => ∀ n H, Stab L n H → ∃ L₁ : Sys Γ ι, ∃ T ∈ Hom L₁ L ⊤, ∃ T' ∈ Hom L L₁ ⊤,
  T' * T = (n : ℕ) • 1 ∧ T * T' = (n : ℕ) • 1 ∧ ∀ m : ι → ℤ, (fun i => (m i : ZMod n)) ∈ H ↔ ∃ q, m = T *ᵥ q
def KeyAveragingOfFull : Prop := One fun L => ∀ Δ X, Full L Δ X → Avg L Δ X
def LatticeTate : Prop := Two fun L L' => ∀ χ X, Pol χ L → Pol χ L' → Avg (L.sum L') ⊤ X → HasTatePropertyBound L L' X
def PrimeProjectorOfAveraging : Prop := One fun L => ∀ χ X, Pol χ L → Avg (L.sum L) ⊤ X → HasPrimeProjectors L X
def LatticeTorsionBound : Prop := One fun L => ∀ c X, L.j * L.j = -1 → Avg (L.sum (L.bar c)) ⊥ X → Tor L c X
def StableSubgroupOfIsogenyBound : Prop := One fun {Γ ι} _ _ _ L => ∀ X, (∀ L₁ : Sys Γ ι, Isog L₁ L → Iso L L₁ ⊤ X) → Sub L X
def GaloisImageOfStableSubgroups : Prop := One fun {_ ι} _ _ _ L => ∀ X, Sub (L.pow ι) X → Img L X

def HermiteReduction : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ), Q.PosDef → ∃ (γ : GL ι ℤ) (w : ι → ℝ),
  ComparableToWeights (1 / (card ι + 1).factorial) ((zc ℝ γ.1)ᵀ * Q * zc ℝ γ.1) w
def SmallIntegralGenerators : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R N : ℕ) (c : ℝ) (Q : Matrix ι ι ℝ) (w : ι → ℝ)
  (U : AddSubgroup (Matrix ι ι ℤ)), Big R → card ι ≤ R → 0 < c → c⁻¹ ≤ R → ComparableToWeights c Q w → Adj Q U → Proj U N →
    Small (pw 12 R N) (U : Set (Matrix ι ι ℤ))
def PolarizedLatticeReduction : Prop := One fun {Γ ι} _ _ _ L => ∀ χ, Pol χ L → ∃ (γ : GL ι ℤ) (L₁ : Sys Γ ι) (E : _) (w : _),
  γ.1 ∈ Hom L₁ L ⊤ ∧ γ⁻¹.1 ∈ Hom L L₁ ⊤ ∧ Inv χ L₁ E ∧ ComparableToWeights (1 / (card ι + 1).factorial) (L₁.jᵀ * zc ℝ E) w
def SmallHomomorphismSpan : Prop := Two fun {_ ι κ} _ _ _ _ _ L L' => ∀ (R N : ℕ) (c : ℝ) χ E E' w w' Δ, Big R → card ι + card κ ≤ R →
  0 < c → c⁻¹ ≤ R → Inv χ L E → Inv χ L' E' → ComparableToWeights c (L.jᵀ * zc ℝ E) w → ComparableToWeights c (L'.jᵀ * zc ℝ E') w' →
    Proj (Hom (L.sum L') (L.sum L') Δ) N → Small (pw 12 R N) (Hom L L' Δ : Set (Matrix κ ι ℤ))
def InjectiveElementOfSpan : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (R X : ℕ)
  (U : AddSubgroup (Matrix κ ι ℤ)), Big R → card ι + card κ ≤ R → Small X (U : Set (Matrix κ ι ℤ)) →
    (∃ a ∈ U, ∃ δ, Inj a δ) → ∃ a ∈ U, ∃ δ ≤ pw 1 R X, ∃ a' : Matrix ι κ ℤ, 0 < δ ∧ a' * a = δ • 1 ∧
      ∀ i j, |a i j| ≤ pw 1 R X ∧ |a' j i| ≤ pw 1 R X
def LatticeIsogenyBound : Prop := Two fun {_ ι κ} _ _ _ _ _ L L' => ∀ R X χ Δ, Big R → card ι + card κ ≤ R → Pol χ L → Pol χ L' →
  Full (L.sum L') Δ X → Iso L L' Δ (pw 16 R X)
def DiscriminantBound₃ : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (Q : Matrix ι ι ℝ) (O : Subring (Matrix ι ι ℤ)),
  Big R → card ι ≤ R → Q.PosDef → Adj Q O.toAddSubgroup → Small X (O : Set (Matrix ι ι ℤ)) → Order (pw 2 R X) O
def EndomorphismOrderBound : Prop := One fun {_ ι} _ _ _ L => ∀ R X χ Δ, Big R → card ι ≤ R → Pol χ L → Full L Δ X → Ord L Δ (pw 16 R X)
def SmallSubspaceCount : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ), Big R → card ι ≤ R →
  {O : Subring (Matrix ι ι ℤ) | Small X (O : Set (Matrix ι ι ℤ)) ∧ Sat O.toAddSubgroup}.encard ≤ pw 1 R X ∧
    {x : LieSubalgebra ℚ (Matrix ι ι ℚ) × Matrix ι ι ℤ | Datum X x}.encard ≤ pw 1 R X
def PeriodBasisChange₂ : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P : Matrix (Fin g) ι ℂ) j j₁ (γ : GL ι ℤ), IsBasis Λ P j →
  zc ℝ γ.1 * j₁ = j * zc ℝ γ.1 → IsBasis Λ (P * zc ℂ γ.1) j₁
def NumericalBounds₂ : Prop := (∀ a b c R X Y, Big R → a < c → b < c → X ≤ pw b R Y → pw a R X ≤ pw c R Y) ∧
  (∀ a R X, Big R → X ≤ pw a R X ∧ pw a (SiegelEffective.E 1 R) X = pw (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ pw 1 R X ∧ X ^ n ≤ pw 1 R X ∧ (SiegelEffective.E 1 R * X * (SiegelEffective.E 1 R * X)) ^ 2 ≤ pw 2 R X) ∧
  ∀ g, ∃ R, IsScaleUpToGenus (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → pw 99 R d ≤ bound g d

def ComplexityDegreeBound₂ : Prop := ∀ h R (k : Fld) (τ : Pt h), IsScaleUpToGenus h R → FiniteDimensional ℚ k → Over k τ →
  ∃ (γ : SiegelZilberPink.Sp h) (𝔥 : SiegelZilberPink.Lie h), SiegelZilberPink.Reduced (1 / SiegelZilberPink.N.red h) (SiegelZilberPink.act γ.1 τ) ∧ SiegelZilberPink.MumfordTateComplexityBound.IsDerivedAdmissible 𝔥 (SiegelZilberPink.act γ.1 τ) ∧
    MumfordTateComplexity.Small (SiegelZilberPink.MumfordTateComplexityBound.st 𝔥) (pw 16 R (finrank ℚ k))
def RationalTraceRelations : Prop := ∀ h R X (τ : Pt h) (U : Submodule ℚ (Mat h ℚ)), Big R → 4 * h ≤ R → τ ∈ siegel h →
  (∀ z ∈ U, SiegelZilberPink.IsSymplecticLie z ∧ cx τ * SiegelZilberPink.toR z = SiegelZilberPink.toR z * cx τ) → MumfordTateComplexity.Small (U : Set (Mat h ℚ)) (X : ℕ) →
    MumfordTateComplexity.Small {z | z ∈ U ∧ (cx τ * SiegelZilberPink.toR z).trace = 0} (pw 5 R X)
def MumfordTateSmallSpan : Prop := ∀ h R X (τ : Pt h) 𝔥, Big R → 4 * h ≤ R → SiegelZilberPink.MumfordTateComplexityBound.IsDerivedAdmissible 𝔥 τ → MumfordTateComplexity.Small (SiegelZilberPink.MumfordTateComplexityBound.st 𝔥) (X : ℕ) →
  MumfordTateComplexity.Small (SiegelZilberPink.MumfordTateComplexityBound.st (SiegelZilberPink.mt τ)) (pw 9 R X)
def HomProjectionBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : Pt h) (j : Matrix ι ι ℝ), Big R → 4 * h ≤ R →
  Fac j τ → τ ∈ siegel h → (∀ γ : SiegelZilberPink.Sp h, Fac j (SiegelZilberPink.act γ.1 τ)) ∧ (Core τ X → ∃ N ≤ pw 4 R X,
    Proj (Hom (.bare j) (.bare j) ⊥) N ∧
      Proj (Hom ((Sys.bare j).sum (.bare (-cx τ))) ((Sys.bare j).sum (.bare (-cx τ))) ⊥) N)
def HodgeIsogenyTransport : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (j : Matrix ι ι ℝ)
  (j' : Matrix κ κ ℝ) (a : Matrix κ ι ℤ) (a' : Matrix ι κ ℤ) (δ : ℕ), 0 < δ → a' * a = δ • 1 →
    zc ℝ a * j = j' * zc ℝ a → ∀ y, y ∈ hodge j ↔ ∃ x ∈ hodge j', y = zc ℚ a' * x * zc ℚ a
def SmallHodgeAlgebra : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : Pt h) (j : Matrix ι ι ℝ), IsScaleUpToGenus h R →
  Fac j τ → Core τ X → Hdg j (pw 24 R X)

def MarkingSum : Prop := ∀ (k : Fld) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : Sys (FixingAutomorphisms k) ι)
  (L' : Sys (FixingAutomorphisms k) κ), IsMarkedOver k L → IsMarkedOver k L' → IsMarkedOver k (L.sum L')
def MarkingConjugate : Prop := ∀ (k : Fld) (ι : Type) [Fintype ι] [DecidableEq ι] (L : Sys (FixingAutomorphisms k) ι) c, IsBar c → IsMarkedOver k L →
  IsMarkedOver k (L.bar c)
def MarkingIsogeny : Prop := ∀ (k : Fld) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : Sys (FixingAutomorphisms k) ι),
  (∀ L' : Sys (FixingAutomorphisms k) κ, Isog L' L → IsMarkedOver k L → IsMarkedOver k L') ∧ (IsMarkedOver k L → IsMarkedOver k (L.pow κ))
def ZarhinTrick : Prop := ∀ (k : Fld) (ι : Type) [Fintype ι] [DecidableEq ι] (L : Sys (FixingAutomorphisms k) ι), IsMarkedOver k L →
  ∃ τ : Pt (4 * card ι), Over k τ ∧ Fac L.j τ
def CompositumDegreeBound : Prop := ∀ k₁ k₂ : Fld, FiniteDimensional ℚ k₁ → FiniteDimensional ℚ k₂ → ∃ k : Fld, k₁ ≤ k ∧ k₂ ≤ k ∧
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ (finrank ℚ k₁ * finrank ℚ k₂) ^ 2 ∧ ∃ c : FixingAutomorphisms k →* FixingAutomorphisms k, IsBar c

def LatticeUniformBounds : Prop := Two fun {Γ ι κ} _ _ _ _ _ L L' => ∀ (g R : ℕ) (k : Fld) (r : FixingAutomorphisms k →* Γ) c χ, card ι ≤ 2 * g →
  card κ ≤ 2 * g → IsScaleUpToGenus (32 * (g + 1) ^ 2) R → FiniteDimensional ℚ k → IsBar c → Good k r χ L → Good k r χ L' →
    Nor L L' → Nor L' L → Pack L L' r c (pw 60 R (finrank ℚ k))

end AbelianUniformBounds

import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilyAxioms
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.Statement
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
set_option genInjectivity false
set_option genSizeOf false
variable {p : ℕ} [Fact p.Prime] {D₀ D D' : Setting p} {k : PadicCoefficientRing₂ p} {m m' : ℕ}

section
variable {X : Fam D k m} {ρ : Det D.GK (ZMod p) X.T} (a : AxOn D₀ X ρ)
def IsResidualReduction (D₀ : Setting p) {R : Type} [CommRing R] (hK : D.K.toSubgroup ≤ D₀.K) (r : MatRep D.GK (ZMod p) R) : Prop :=
  ∀ g : D.GK, D₀.V₀ ⟨g, hK g.2⟩ = 1 → ∀ x y, (r g - 1) x y ∈ nonunits R
structure HatRep (r : MatRep D.GK (ZMod p) (Hat a.P)) : Prop where
  rep : r.IsRep X.T D.pR
  triv : ∀ g : D.GK, (g : 𝔾 p) ∈ D.levelKer D.pR → r g = 1
  det : Det.of r = ρ.map (toHat a.P)
  spans : Spans r
  red : IsResidualReduction D₀ a.hK r
def AxOn.Red (x : Hat a.P) (w : D₀.W) : Prop := ∃ t, ∃ s ∉ a.P, ¬ IsUnit (x * toHat a.P s - toHat a.P t) ∧
  a.red t = a.red s * MvPowerSeries.map (residue k.O) (a.θ w : WeightAlgebra k D₀.d)
structure Roots (w : Place p) (g : D.GK) (α β : ZMod p → Hat a.P) : Prop where
  H : (X.H w).map (toHat a.P) = ∏ i, (1 - C (α i) * Polynomial.X)
  P : (ρ.poly g).map (toHat a.P) = ∏ i, (1 - C (β i) * Polynomial.X)
  rα : ∀ i, a.Red (α i) (D₀.ξ i g)
  rβ : ∀ i, a.Red (β i) (D₀.ξ i g)
  unit : ∀ i, IsUnit (α i) ∧ IsUnit (β i)
  dist : ∀ i j, i ≠ j → IsUnit (α i - α j) ∧ IsUnit (β i - β j)
  cong : ∀ i, ¬ IsUnit (α i - β i)
end
def ForallFamilyAxes (P : ∀ (p : ℕ) [Fact p.Prime] (D₀ D : Setting p) (k : PadicCoefficientRing₂ p) (m : ℕ) (X : Fam D k m) (ρ : Det D.GK (ZMod p) X.T),
    AxOn D₀ X ρ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] D₀ D k m X ρ a, X.lev = ∅ → DeterminantProperties X ρ → P p D₀ D k m X ρ a
def Alg : Prop := SIn ∧ CompletedLocalRingNormal ∧ HatBasic ∧ HatFinite ∧ HatFlat ∧ FrameExC ∧ R10_2 ∧ GroupElementNotIntegral ∧ VFacts
def CompletedRepresentationExists : Prop := Alg → ForallFamilyAxes fun _ _ _ _ _ _ _ _ a => ∃ r, HatRep a r
def SplitFrobeniusRootsExist : Prop := Alg → ForallFamilyAxes fun _ _ D₀ D _ _ _ _ a => ∀ w, Spl D₀ w → ∀ g : D.GK, w.IsFrob D.K g → ∃ α β, Roots a w g α β
def AxisBaseChange : Prop := SIn → ∀ (p : ℕ) [Fact p.Prime] (𝓦 : FamilySystem p), 𝓦.Laws → ∀ i' i (h : 𝓦.le i' i) k D₀
  (a : AxOn D₀ (𝓦.Y i k) (𝓦.ρ i k)), ∃ a' : AxOn D₀ (𝓦.Y i' k) (𝓦.ρ i' k), a.IsPull a' (𝓦.bc h k).b

def Cyc.Z {F : LimitField p} {f : ℕ} (C : Cyc F f) : Set (Place p) := {w | Tame w ∧ ¬ C.Unr w}
structure Desc {X' : Fam D' k m'} {ρ' : Det D'.GK (ZMod p) X'.T} (a' : AxOn D₀ X' ρ') (B : Fam D k m)
    (s : WeightAlgebra k m' →ₐ[k.O] WeightAlgebra k m) (n : ℕ) (C : Cyc D.F (p ^ n)) where
  pos : 0 < n
  ext₀ : Ext D₀ D
  ext : Ext D D'
  cuts : C.Cuts D'.F
  hK₀ : D.K.toSubgroup ≤ D₀.K
  hK : D'.K.toSubgroup ≤ D.K
  β : HeckeBaseChangeHom₃ X' B s
  lev : B.lev ⊆ C.Z
  𝔭 : Ideal B.T
  [prime : 𝔭.IsPrime]
  ovr : 𝔭.comap β.b = a'.P
  F : Hat a'.P →+* Hat 𝔭
  hF : IsHatMap β.b a'.P 𝔭 F
  r : MatRep D.GK (ZMod p) (Hat 𝔭)
  rep : r.IsRep B.T (D.pR ∪ C.Z)
  triv : ∀ g : D.GK, (g : 𝔾 p) ∈ D.N → r g = 1
  det : ∀ g : D'.GK, (r ⟨g, hK g.2⟩).charpolyRev = (ρ'.poly g).map ((toHat 𝔭).comp β.b)
  red : IsResidualReduction D₀ hK₀ r
attribute [instance] Desc.prime
def FamilySystem.Cong (𝓦 : FamilySystem p) : Prop := ∀ i k D₀ (a : AxOn D₀ (𝓦.Y i k) (𝓦.ρ i k)) w, Spl D₀ w →
  ∀ g : (𝓦.D i).GK, w.IsFrob (𝓦.D i).K g → ∀ α β, Roots a w g α β → ∀ n : ℕ,
    (p : ℤ_[p]) ^ n ∣ w.norm (𝓦.D i).K - 1 → ∀ l, (p : Hat a.P) ^ n ∣ α l - β l
end ArtinGalois.ReciprocityTheoremAssembly

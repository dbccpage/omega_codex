import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.ShapeStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AnalyticProperties.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.SatoTate.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.TransfersStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.Statement

open NumberField Filter Complex RamanujanSelberg Matrix
open GeneralLinearForms.SatakeSystemBackground (ten Par)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Params
open Shape (Frob)
open Analytic (HasPoles DualTwist HasLaw Orders)
open Sato2 (Law Components FiniteDet Moment Spread twist restrict)
open Fields2 (Automorphic)
open Recip (IsWeil IsCompatible IsAdic polynomial)
variable {K : Type} [Field K] [NumberField K] {L : Langlands} {ε : K →+* Qbar} {d : ℕ}

def HasSystem (ρ : UnitaryRep (L.sub ε) d) (a : Pl K → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, ∀ u : L.sub ε, Frob L ε v u → unitaryMatrixEigenvalues (ρ u) = a v
def UnramifiedAt (ρ : UnitaryRep (L.sub ε) d) (v : Pl K) : Prop := ∀ (p : ℕ) [Fact p.Prime] (x : L.Z) (g : WeilDeligne p) (z : L.sub ε),
  L.IsPlace ((L.gal x : Qbar →+* Qbar).comp ε) p v → HasDegree v g 0 → L.fin p g = x * z * x⁻¹ → ρ z = 1
def HasWeight (ρ : UnitaryRep (L.sub ε) d) (k : ℕ) : Prop := ∀ x : L.Z, ∃ h : Fin d → ℕ, (∀ i, h i ≤ k) ∧ ∀ (w : WeilReal) (u : ℂ), w.1.val = (u : Quaternion ℝ) →
  ∃ z : L.sub ε, z.val = x * L.inf w * x⁻¹ ∧ (‖u‖ : ℂ) ^ k * (ρ z).val.trace = ∑ i, u ^ h i * conj u ^ (k - h i)
def HasExponents (ρ : UnitaryRep (L.sub ε) d) (l : (K →+* ℂ) → Multiset ℂ) : Prop := ∀ (x : L.Z) (w : WeilReal) (ζ : ℂ) (z : L.sub ε), w.1.val = ((exp ζ : ℂ) : Quaternion ℝ) →
  L.inf w = x * z * x⁻¹ → unitaryMatrixEigenvalues (ρ z) = (l (L.complex.comp ((L.gal x : Qbar →+* Qbar).comp ε))).map fun y => exp (conj y * ζ - y * conj ζ)
variable (L ε)
def HasParameter (a : Pl K → Multiset ℂ) : Prop := ∃ (d : ℕ) (ρ : UnitaryRep (L.sub ε) d), HasSystem ρ a
def IsSimple (d : ℕ) (a : Pl K → Multiset ℂ) : Prop := ∃ ρ : UnitaryRep (L.sub ε) d, Simple (fun z => (ρ z).val) ∧ HasSystem ρ a

structure Sources : Prop where
  unramified (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) : (∃ a, HasSystem ρ a) ∧ ∀ᶠ v in cofinite, UnramifiedAt ρ v ∧
    ∀ u u' : L.sub ε, Frob L ε v u → Frob L ε v u' → ∃ y, ρ u' = ρ (y * u * y⁻¹)
  embedding (ε' : K →+* Qbar) (a) : HasParameter L ε a ↔ HasParameter L ε' a
  lifts (s m : ℕ) (n : Fin s → ℕ) (a : Fin s → Pl K → Multiset ℂ) (r : UnitaryRep (∀ i, ComplexUnitaryGroup₂ (n i)) m) (U : Pl K → ∀ i, ComplexUnitaryGroup₂ (n i)) :
    (∀ i, HasParameter L ε (a i)) → (∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues (U v i) = a i v) → HasParameter L ε fun v => unitaryMatrixEigenvalues (r (U v))
  two (a : Pl K → Multiset ℂ) (n : ℕ) : n = 1 ∨ n = 2 → (∀ᶠ v in cofinite, (a v).card = n) → (HasParameter L ε a ↔ Automorphic a)
  cuspidal (π : CuspidalRep K) : π.n ≤ 2 → IsSimple L ε π.n π.roots
  exponents (π : CuspidalRep K) (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) : HasSystem ρ π.roots → HasExponents ρ π.exponents
  low (n : ℕ) : (∀ (f : Form K) S a, f.n ≤ n → Par f S a → HasParameter L ε a) → ∀ a, HasParameter L ε a → (∀ᶠ v in cofinite, (a v).card ≤ n) → Automorphic a
  up (a : Pl ℚ → Multiset ℂ) : Automorphic a → HasParameter L ε (restrict K a)
  down (a) : HasParameter L ε a → Automorphic fun v : Pl ℚ => ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 ℚ) = v}, (a w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 ℚ)))
  artin (d : ℕ) : (∀ r : GaloisRep K ℂ d, (Set.range r).Finite → ∃ a, HasParameter L ε a ∧ ∀ᶠ v in cofinite, HasPolynomial r v (monic (a v))) ∧
    ∀ (ρ : UnitaryRep (L.sub ε) d) a, HasSystem ρ a → (Set.range ρ).Finite → ∃ r : GaloisRep K ℂ d, (Set.range r).Finite ∧ ∀ᶠ v in cofinite, HasPolynomial r v (monic (a v))
  compatible (a) (d k : ℕ) : (∃ ρ : UnitaryRep (L.sub ε) d, HasWeight ρ k ∧ HasSystem ρ a) ↔ IsWeil a k ∧ IsCompatible a d k
  onePrime (a) (d k ℓ : ℕ) [Fact ℓ.Prime] : IsWeil a k → IsAdic ℓ a d k → ∃ ρ : UnitaryRep (L.sub ε) d, HasWeight ρ k ∧ HasSystem ρ a
  conjugates (d k : ℕ) (ρ : UnitaryRep (L.sub ε) d) (a) (σ : ℂ →+* ℂ) : HasWeight ρ k → HasSystem ρ a →
    ∃ (ρ' : UnitaryRep (L.sub ε) d) (a' : _), HasWeight ρ' k ∧ HasSystem ρ' a' ∧ ∀ᶠ v in cofinite, polynomial a' k v = (polynomial a k v).map σ
  varieties (X : Variety K) (α) (τ) : X.Counts α → ∀ j ≤ 2 * X.d, ∃ ρ : UnitaryRep (L.sub ε) (Varieties.betti X τ j), HasWeight ρ j ∧ HasSystem ρ (Variety.normalised α j) ∧
    HasExponents ρ fun τ => ∑ a ∈ Finset.range (j + 1), Multiset.replicate (Varieties.hodge X τ j a) ((a : ℂ) - (j : ℂ) / 2)

structure Poles : Prop where
  riemann (a) : HasParameter L ε a → ∃! T, HasPoles a T
  order (u : ℝ) : ∃ η : UnitaryRep (L.sub ε) 1, HasSystem η (fun v => {expImaginaryMul₂ u (Real.log (q v))}) ∧ (u = 0 → η = 1) ∧ ∀ (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) a T, HasSystem ρ a → HasPoles a T →
    T.count u = Set.finrank ℂ {x : Fin d → ℂ | ∀ z, (ρ z).val *ᵥ x = (η z).val.trace • x}
  lifts (s m : ℕ) (n : Fin s → ℕ) (a : Fin s → Pl K → Multiset ℂ) (t) (Γ : Subgroup (∀ i, ComplexUnitaryGroup₂ (n i))) (r : UnitaryRep (∀ i, ComplexUnitaryGroup₂ (n i)) m) (U : Pl K → ∀ i, ComplexUnitaryGroup₂ (n i)) :
    (∀ i, HasParameter L ε (a i)) → HasLaw a t Γ → (∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues (U v i) = a i v) → ∃ T, HasPoles (fun v => unitaryMatrixEigenvalues (r (U v))) T ∧ Orders t Γ r (T.count ·)
  pairs (d e : ℕ) (a b) : IsSimple L ε d a → IsSimple L ε e b → ∃ T, HasPoles (fun v => ten (a v) (b v)) T ∧ T.card ≤ 1 ∧ ∀ u, u ∈ T ↔ DualTwist a b u
  squares (d : ℕ) (a) (ψ : Pl K → ℂ) : IsSimple L ε d a → HasParameter L ε (fun v => {ψ v}) → ∃ T T', HasPoles (fun v => (symmetric 2 (a v)).map (· * ψ v)) T ∧
    HasPoles (fun v => (exterior 2 (a v)).map (· * ψ v)) T' ∧ (T + T').card ≤ 1 ∧ ∀ u, u ∈ T + T' ↔ DualTwist a (fun v => (a v).map (· * ψ v)) u
  adjoint (d : ℕ) (a) : IsSimple L ε d a → HasPoles (fun v => (ten (a v) ((a v).map conj)).erase 1) 0

structure Laws : Prop where
  law (J : Type) [Fintype J] (n : J → ℕ) (a : J → Pl K → Multiset ℂ) : (∀ i, IsSimple L ε (n i) (a i)) → Law n a
  components (J : Type) [Fintype J] (n : J → ℕ) (a : J → Pl K → Multiset ℂ) : (∀ i, IsSimple L ε (n i) (a i)) →
    ∃ t : J → ℝ, (∀ i, FiniteDet (a i) → t i = 0) ∧ ∃ D : Components n fun i => twist (a i) (t i), D.Laws
  algebraic (J : Type) [Fintype J] (n : J → ℕ) (ρ : ∀ i, UnitaryRep (L.sub ε) (n i)) (a : J → Pl K → Multiset ℂ) :
    (∀ i, HasSystem (ρ i) (a i) ∧ ∀ᶠ v in cofinite, ∀ z ∈ a i v, IsAlgebraic ℚ z) → ∃ D : Components n a, D.Laws ∧ ∀ g, g ∈ D.Γ ↔ ∃ z, g = fun i => ρ i z
  square (d : ℕ) (a) : IsSimple L ε d a → Moment a 2 1
  spread (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) (a) : Simple (fun z => (ρ z).val) → HasSystem ρ a →
    (Spread a ↔ ∃ (x : L.Z) (w : WeilReal) (z : L.sub ε), phase w ≠ 0 ∧ z.val = x * L.inf w * x⁻¹ ∧ ∀ c : ℂ, (ρ z).val ≠ c • 1)
  nonscalar (π : CuspidalRep K) : IsSimple L ε π.n π.roots → (Spread π.roots ↔ π.HasDistinctExponents)

structure Shape : Prop where
  fields (K : Type) [Field K] [NumberField K] (ε : K →+* Qbar) : Sources L ε ∧ Poles L ε ∧ Laws L ε

structure Group (𝒢 : FieldClass) (L : Langlands) (K : Type) [Field K] [NumberField K] : Prop where
  automorphic (ε : K →+* Qbar) (a) : HasParameter L ε a ↔ Automorphic a

end GeneralLinearForms.MainStatements₂.Params

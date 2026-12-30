import Gln.AbelianVarieties.UniformBounds.TorsionCoordinates
import Gln.AbelianVarieties.EffectiveTheta.Forms.ConjugateLinearMaps

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds
open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open ThetaBound (PeriodFrame Rank IsAlgebraicMap)
open SiegelZilberPink.MumfordTateComplexityBound (Fld)

variable {K : Ground}
abbrev av (A : AbelianVariety K) : AbelianVarietyPoints.AbVar K := ⟨A.X, A.grp, A.proper, A.integral⟩
def gal (s : Gal K) : AbelianVarietyPoints.Gal K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, m⟩⟩
variable {A B : AbelianVariety K} {g g' : ℕ}
def Real (e : Algebraic →+* ℂ) (Φ : Fr A g) : Prop := ∃ F : PeriodFrame (av A) e g, Φ.L.j = F.complex ∧
  (∀ s, (Φ.L.ρ s).map Subtype.val = F.law (gal s)) ∧
    ∀ (n : ℕ+) (m : Rank g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom
def IsRationalRepresentationMatrix {e : Algebraic →+* ℂ} (F : PeriodFrame (av A) e g) (F' : PeriodFrame (av B) e g')
    (φ : AbelianVarietyPoints.Geo (av A) →+ AbelianVarietyPoints.Geo (av B)) (a : Matrix (Rank g') (Rank g) ℤ) : Prop :=
  ∀ P (x : Rank g → ℝ), AbelianVarietyPoints.AdditivePoints₂.map (av A) e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
    AbelianVarietyPoints.AdditivePoints₂.map (av B) e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((zc ℝ a *ᵥ x) i : ℂ))

def TorsionFrameExistence : Prop := Var fun A _ => ∀ e, ∃ Φ : Fr A A.dimension, Real e Φ
def InvariantPolarizationExistence : Prop := ∀ (K : Ground) [NumberField K], ∃ χ, ∀ (A : AbelianVariety K) e g (Φ : Fr A g), Real e Φ → Pol χ Φ.L
def ComplexLinearityOfHoms : Prop := Var fun A B => ∀ e g g' (F : PeriodFrame (av A) e g) (F' : PeriodFrame (av B) e g'),
  (∀ a, zc ℝ a * F.complex = F'.complex * zc ℝ a → ∃ φ, IsAlgebraicMap φ ∧ IsRationalRepresentationMatrix F F' φ a) ∧
    ∀ φ, IsAlgebraicMap φ → ∃ a, zc ℝ a * F.complex = F'.complex * zc ℝ a ∧ IsRationalRepresentationMatrix F F' φ a
def NormalityOfFrameSystems : Prop := Var fun A B => ∀ e g g' (Φ : Fr A g) (Φ' : Fr B g'), Real e Φ → Real e Φ' → Nor Φ.L Φ'.L
def HomOverGroundFieldDual : Prop := Var fun A B => ∀ e g g' (Φ : Fr A g) (Φ' : Fr B g'), Real e Φ → Real e Φ' →
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)
def HomOverClosureDual : Prop := Var fun A B => ∀ e g g' (Φ : Fr A g) (Φ' : Fr B g') u u', Real e Φ → Real e Φ' → IsUp u → IsUp u' →
  Dual (Φ.up u) (Φ'.up u') (Hom Φ.L Φ'.L ⊥)
def MarkingOfAbelianVariety : Prop := Var fun {K} _ A _ => ∀ e g (Φ : Fr A g) R, Real e Φ → SiegelEffective.Big R → g ≤ R → ∃ k : Fld,
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ SiegelEffective.E 1 R * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
    ∀ k', k ≤ k' → ∀ r : FixingAutomorphisms k' →* Gal K, Res e r → IsMarkedOver k' (Φ.L.comap r)
def PeriodLatticeExistence : Prop := Var fun {K} _ A _ => ∀ σ, (∃ e : Algebraic →+* ℂ, e.comp (algebraMap K _) = σ) ∧ (∃ Λ, A.IsPeriods σ Λ) ∧
  ∀ e g (Φ : Fr A g) Λ, Real e Φ → A.IsPeriods (e.comp (algebraMap K _)) Λ → ∃ P, IsBasis Λ P Φ.L.j

end AbelianUniformBounds

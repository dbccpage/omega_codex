import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open scoped Matrix

namespace TameTaylorWilesSystems
variable {l : ℕ} [Fact l.Prime]

def IsPowerSeriesRing (E : Cf l) (R : Type) [CommRing R] [Algebra (OE E) R] (d : ℕ) : Prop :=
  Nonempty (R ≃ₐ[OE E] MvPowerSeries (Fin d) (OE E))
def RkLe {a : ℕ} {A : Type} [CommRing A] (M : Matrix (Fin a) (Fin a) A) (r : ℕ) : Prop :=
  ∀ f g : Fin (r + 1) → Fin a, (M.submatrix f g).det = 0
def JordanTypeEquations {a s : ℕ} {A : Type} [CommRing A] (n : Fin s → ℕ) (c : Fin s → A)
    (σ : Matrix (Fin a) (Fin a) A) : Prop :=
  σ.charpoly = ∏ j, (X - C (c j)) ^ n j ∧ ∀ I : Finset (Fin s),
    RkLe (aeval σ (∏ j ∈ I, (X - C (c j)))) (a - ∑ j ∈ I, n j)
def Exact {a s : ℕ} (n : Fin s → ℕ) (σ : Matrix (Fin a) (Fin a) (Ql l)) : Prop :=
  ∀ j ≤ s, ∃ I : Finset (Fin s), I.card = j ∧ a ≤ ((σ - 1) ^ j).rank + ∑ i ∈ I, n i

noncomputable def tyI {a s : ℕ} {A : Type} [CommRing A] (n : Fin s → ℕ) (c : Fin s → A)
    (σ : Matrix (Fin a) (Fin a) A) : Ideal A :=
  Ideal.span ({r | ∃ i, r = (σ.charpoly - ∏ j, (X - C (c j)) ^ n j).coeff i} ∪
    {r | ∃ (I : Finset (Fin s)) (f g : Fin (a - ∑ j ∈ I, n j + 1) → Fin a),
      r = ((aeval σ (∏ j ∈ I, (X - C (c j)))).submatrix f g).det})
variable {E : Cf l}
structure IsTameLiftingPair {a : ℕ} (q : ℕ) (z : OE E) (A : CompleteNoetherianLocalAlgebra E) (Φ σ : Matrix (Fin a) (Fin a) A.R) : Prop where
  hΦ : ∀ i j, Φ i j - Matrix.scalar (Fin a) (algebraMap _ A.R z) i j ∈ maximalIdeal A.R
  hσ : ∀ i j, (σ - 1) i j ∈ maximalIdeal A.R
  rel : Φ * σ = σ ^ q * Φ
def IsUniversalTameLiftingPair {a : ℕ} (q : ℕ) (z : OE E) (R : CompleteNoetherianLocalAlgebra E) (Φ σ : Matrix (Fin a) (Fin a) R.R) : Prop :=
  IsTameLiftingPair q z R Φ σ ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (Φ' σ' : Matrix (Fin a) (Fin a) A.R), IsTameLiftingPair q z A Φ' σ' →
    ∃! f : R.R →ₐ[OE E] A.R, Φ.map f = Φ' ∧ σ.map f = σ'
structure TameRingHypotheses {a s : ℕ} (q : ℕ) (z : OE E) (n : Fin s → ℕ) (R : CompleteNoetherianLocalAlgebra E)
    (Φ σ : Matrix (Fin a) (Fin a) R.R) : Prop where
  fd : FiniteDimensional ℚ_[l] E
  la : a < l
  hq : q ≡ 1 [MOD l]
  hz : IsUnit z
  hn : ∑ j, n j = a
  univ : IsUniversalTameLiftingPair q z R Φ σ
def IsRegularTameRootsOfUnity {s : ℕ} (q : ℕ) (c : Fin s → OE E) : Prop :=
  Function.Injective c ∧ ∀ j, c j ^ q = c j ∧ c j - 1 ∈ maximalIdeal (OE E)
noncomputable abbrev TypeIdealOfEigenvalues {a s : ℕ} (n : Fin s → ℕ) (c : Fin s → OE E) (R : CompleteNoetherianLocalAlgebra E) (σ : Matrix (Fin a) (Fin a) R.R) :
    Ideal R.R := tyI n (fun j => algebraMap _ _ (c j)) σ

namespace T
def TameRingSpecialFibreDimension : Prop := ∀ (l a s q : ℕ) [Fact l.Prime] (E : Cf l) (z : OE E) (n : Fin s → ℕ) (R : CompleteNoetherianLocalAlgebra E)
  (Φ σ : Matrix (Fin a) (Fin a) R.R), TameRingHypotheses q z n R Φ σ → ∀ c : Fin s → OE E,
  (∀ j, c j - 1 ∈ maximalIdeal (OE E)) → PolarisedDeformation.quotientKrullDim R (TypeIdealOfEigenvalues n c R σ ⊔ PolarisedDeformation.lam R) ≤ (a ^ 2 : ℕ)
def Chi : Prop := ∀ (l a s q : ℕ) [Fact l.Prime] (E : Cf l) (z : OE E) (n : Fin s → ℕ) (R : CompleteNoetherianLocalAlgebra E)
  (Φ σ : Matrix (Fin a) (Fin a) R.R), TameRingHypotheses q z n R Φ σ → ∀ c, IsRegularTameRootsOfUnity q c →
  PolarisedDeformation.IsGeometricallyIrreducibleSet R (PolarisedDeformation.V R (TypeIdealOfEigenvalues n c R σ)) ∧ (a ^ 2 + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R (PolarisedDeformation.van R (PolarisedDeformation.V R (TypeIdealOfEigenvalues n c R σ)))
def ParahoricIharaAvoidance : Prop := ∀ (l a s q : ℕ) [Fact l.Prime] (E : Cf l) (z : OE E) (n : Fin s → ℕ) (R : CompleteNoetherianLocalAlgebra E)
  (Φ σ : Matrix (Fin a) (Fin a) R.R), TameRingHypotheses q z n R Φ σ → ∀ c, IsRegularTameRootsOfUnity q c →
  ∀ y ∈ PolarisedDeformation.V R (TypeIdealOfEigenvalues n (fun _ => 1) R σ), Exact n (σ.map y) →
    PolarisedDeformation.IharaAvoidanceHypotheses R (TypeIdealOfEigenvalues n (fun _ => 1) R σ) (PolarisedDeformation.van R (PolarisedDeformation.V R (TypeIdealOfEigenvalues n c R σ))) (a ^ 2) y
end T

def GeneratesProLInertia (l : ℕ) (k : Fld) (P : Ideal Zb) (τ : G) : Prop := τ ∈ Ine P ⊓ Gal k ∧
  ∀ (Q : Type) [Group Q] (f : G → Q), IsHom (Ine P ⊓ Gal k) f → Sm (Ine P ⊓ Gal k) f →
    (∀ g ∈ Ine P ⊓ Gal k, ∃ b : ℕ, f g ^ l ^ b = 1) → ∀ g ∈ Ine P ⊓ Gal k, f g ∈ Subgroup.zpowers (f τ)
def Away (l : ℕ) (k : Fld) (P : Ideal Zb) : Prop := FiniteDimensional ℚ k ∧ P.IsMaximal ∧ (l : Zb) ∉ P
noncomputable def residueFieldCard₃ (k : Fld) (P : Ideal Zb) : ℕ :=
  Nat.card (NumberField.RingOfIntegers k ⧸ P.under (NumberField.RingOfIntegers k))
def Box (n h : ℕ) (k : Fld) (P : Ideal Zb) (σ : Rep n (Ol l)) : Prop :=
  PadicHodge.D.cris n l k P σ ∧ ∃ M : HodgeTateWeightFamily l, PadicHodge.D.dR n l k P σ M ∧ ∀ j, Induces j P → ∀ a ∈ M j, 0 ≤ a ∧ a ≤ h

namespace T
def TameGal : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb), Away l k P →
  FiniteDimensional ℚ_[l] E → (∃ τ, GeneratesProLInertia l k P τ) ∧ ∀ φ τ, IsFrob k P φ → GeneratesProLInertia l k P τ →
  ∀ (ρb : Rep n (kl l)) (Φ₀ : Matrix (Fin n) (Fin n) (OE E)), Over E (loc k P) ρb → Unram k P ρb →
    Φ₀.map (rs E) = (ρb φ).val → ∀ A : CompleteNoetherianLocalAlgebra E,
    (∀ ρ, IsLift E (loc k P) ρb (maximalIdeal A.R) ρ →
      (ρ φ).val * (ρ τ).val = (ρ τ).val ^ residueFieldCard₃ k P * (ρ φ).val ∧
      (∀ i j, (ρ φ).val i j - algebraMap _ _ (Φ₀ i j) ∈ maximalIdeal A.R) ∧
      (∀ i j, ((ρ τ).val - 1) i j ∈ maximalIdeal A.R) ∧
      ∀ ρ', IsLift E (loc k P) ρb (maximalIdeal A.R) ρ' → ρ φ = ρ' φ → ρ τ = ρ' τ →
        ∀ g ∈ loc k P, ρ g = ρ' g) ∧
    ∀ Φ σ : Matrix (Fin n) (Fin n) A.R, Φ * σ = σ ^ residueFieldCard₃ k P * Φ →
      (∀ i j, Φ i j - algebraMap _ _ (Φ₀ i j) ∈ maximalIdeal A.R) →
      (∀ i j, (σ - 1) i j ∈ maximalIdeal A.R) →
      ∃ ρ, IsLift E (loc k P) ρb (maximalIdeal A.R) ρ ∧ (ρ φ).val = Φ ∧ (ρ τ).val = σ
def Min : Prop := ∀ (l n e : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l))
  (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), Away l k P → FiniteDimensional ℚ_[l] E → ¬ l ∣ e →
  IsUniv E (loc k P) ρb R ρ → (∀ g ∈ Ine P ⊓ Gal k, ρb g ^ e = 1) →
  IsPowerSeriesRing E (R.R ⧸ Ideal.span {r | ∃ g ∈ Ine P ⊓ Gal k, ∃ i j, r = ((ρ g ^ e).val - 1) i j}) (n ^ 2)
def InducedCharacterLiftingRing : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : Cf l) (k k' : Fld) (P : Ideal Zb) (ρb : Rep n (kl l))
  (X : GL (Fin n) (kl l)) (ψ : Fin n → G → (kl l)ˣ) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), Away l k P →
  FiniteDimensional ℚ_[l] E → k ≤ k' → FiniteDimensional ℚ k' → 0 < n →
  (∀ g ∈ loc k P, ∀ h ∈ loc k' P, g * h * g⁻¹ ∈ loc k' P) → (loc k' P).relIndex (loc k P) = n →
  (∀ i j, X.val i j ∈ (rs E).range) → (∀ g ∈ loc k' P, cj X ρb g = TensorProductLifting.dg ψ g) →
  (∀ i j, i ≠ j → ∃ g ∈ Ine P ⊓ Gal k', ψ i g ≠ ψ j g) →
  (∀ i j, ∃ g ∈ loc k P, (cj X ρb g).val i j ≠ 0) → IsUniv E (loc k P) ρb R ρ →
  FSmooth E R.R ∧ PolarisedDeformation.quotientKrullDim R (PolarisedDeformation.lam R) ≤ (n ^ 2 : ℕ) ∧ PolarisedDeformation.QuotientEllTorsionFree R ⊥ ∧
  (∀ y, PolarisedDeformation.IsGeometricallyIrreducibleSet R (PolarisedDeformation.Comp R ⊥ y) ∧ (n ^ 2 + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R (PolarisedDeformation.van R (PolarisedDeformation.Comp R ⊥ y))) ∧
  (¬ residueFieldCard₃ k' P ≡ 1 [MOD l] → IsPowerSeriesRing E R.R (n ^ 2)) ∧
  ∀ (e : ℕ), ¬ l ∣ e → ∀ y y' : PolarisedDeformation.Pt R, (∀ g ∈ Ine P ⊓ Gal k', (ρ g ^ e).val.map y = 1 ∧
    (ρ g ^ e).val.map y' = 1) → y' ∈ PolarisedDeformation.Comp R ⊥ y
def FontaineLaffailleRingSmooth : Prop := ∀ n h : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb)
  (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), C < l → At l k P → Dec P ≤ Gal k →
  FiniteDimensional ℚ_[l] E → IsUniv E (loc k P) ρb R ρ →
  ∃ I, IsQuot (loc k P) R ρ (Box n h k P) I ∧ (I = ⊤ ∨ ∃ μ : Fin n → ℕ, (∀ i, μ i ≤ h) ∧
    IsPowerSeriesRing E (R.R ⧸ I) (n ^ 2 + (Finset.univ.filter fun ij : Fin n × Fin n => μ ij.1 < μ ij.2).card) ∧
    ∀ σ ∈ Lifts (loc k P) ρb, Box n h k P σ →
      PadicHodge.D.dR n l k P σ fun _ => Finset.univ.val.map fun i => (μ i : ℤ))
def FontaineLaffailleTameWeights : Prop := ∀ n h : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb)
  (σ : Rep n (Ol l)) (μ : Fin n → ℕ) (X : GL (Fin n) (kl l)), C < l → At l k P → Dec P ≤ Gal k →
  (∀ i, μ i ≤ h) → PadicHodge.D.cris n l k P σ →
  (PadicHodge.D.dR n l k P σ fun _ => Finset.univ.val.map fun i => (μ i : ℤ)) →
  (∀ g ∈ loc k P, (cj X (red σ) g).val.BlockTriangular id) →
  ∀ g ∈ Ine P, ∀ ε : Ol l, (ε : Ql l) * eps l g = 1 →
    (red σ g).val.charpoly = ∏ i, (Polynomial.X - Polynomial.C (residue (Ol l) ε ^ μ i))
end T
end TameTaylorWilesSystems

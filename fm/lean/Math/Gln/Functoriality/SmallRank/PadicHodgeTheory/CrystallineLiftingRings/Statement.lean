import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalStatements
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PerfectRingCohomology
variable {l : ℕ} [Fact l.Prime]

def Emb (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) : Set (k →+* Ql l) :=
  {τ | ∃ j : Qb →+* Ql l, Induces j P ∧ ∀ a : k, j a = τ a}
noncomputable def deg (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) : ℕ := (Emb l k P).ncard
noncomputable def ext (k : Fld) (P : Ideal Zb) (τ : k →+* Ql l) : Qb →+* Ql l :=
  Classical.epsilon fun j => Induces j P ∧ ∀ a : k, j a = τ a
def inv (M : Multiset ℤ) : ℕ := ((M ×ˢ M).filter fun x => x.1 < x.2).card
noncomputable def dm (n : ℕ) (k : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily l) : ℕ :=
  n ^ 2 + ∑ᶠ τ ∈ Emb l k P, inv (h (ext k P τ))
def eta (l : ℕ) [Fact l.Prime] (n : ℕ) : HodgeTateWeightFamily l :=
  fun _ => Finset.univ.val.map fun i : Fin n => (i.val : ℤ)
structure UniversalLiftingRingData {n : ℕ} (k : Fld) (P : Ideal Zb) (E : Cf l) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E)
    (ρ : Rep n R.R) : Prop where
  at' : At l k P
  fd : FiniteDimensional ℚ_[l] E
  large : Large E k P
  univ : IsUniv E (loc k P) ρb R ρ

namespace T
def DimTan : Prop := ∀ (n l : ℕ) [Fact l.Prime] k P (E : Cf l) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ h I,
  UniversalLiftingRingData k P E ρb R ρ → IsQuot (loc k P) R ρ (PadicHodge.D.S k k P h) I →
    ∀ y ∈ PolarisedDeformation.V R I, Module.finrank (Ql l) (PolarisedDeformation.Tan R I y) ≤ dm n k P h
def DimTanGe : Prop := ∀ (n l : ℕ) [Fact l.Prime] k P (E : Cf l) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ h I,
  UniversalLiftingRingData k P E ρb R ρ → IsQuot (loc k P) R ρ (PadicHodge.D.S k k P h) I →
    ∀ y ∈ PolarisedDeformation.V R I, dm n k P h ≤ Module.finrank (Ql l) (PolarisedDeformation.Tan R I y)
def DimLe : Prop := ∀ (n l : ℕ) [Fact l.Prime] k P (E : Cf l) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ h I,
  UniversalLiftingRingData k P E ρb R ρ → IsQuot (loc k P) R ρ (PadicHodge.D.S k k P h) I →
  PolarisedDeformation.quotientKrullDim R (I ⊔ PolarisedDeformation.lam R) ≤ dm n k P h ∧ ∀ 𝔮 : Ideal R.R, 𝔮.IsPrime → I ≤ 𝔮 → (l : R.R) ∉ 𝔮 →
    PolarisedDeformation.quotientKrullDim R 𝔮 ≤ (dm n k P h + 1 : ℕ) ∧ PolarisedDeformation.quotientKrullDim R (𝔮 ⊔ PolarisedDeformation.lam R) ≤ dm n k P h
def DimEq : Prop := ∀ (n l : ℕ) [Fact l.Prime] k P (E : Cf l) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ h I,
  UniversalLiftingRingData k P E ρb R ρ → IsQuot (loc k P) R ρ (PadicHodge.D.S k k P h) I →
  ∀ 𝔮 ∈ I.minimalPrimes, PolarisedDeformation.quotientKrullDim R 𝔮 = (dm n k P h + 1 : ℕ)
def BoxCrystallineQuotientExists : Prop := ∀ (n l : ℕ) [Fact l.Prime] k P (E : Cf l) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ (b : ℕ),
  UniversalLiftingRingData k P E ρb R ρ → ∃ J, IsQuot (loc k P) R ρ (TameTaylorWilesSystems.Box n b k P) J ∧ FSmooth E (R.R ⧸ J) ∧
    ∃ (ι : Type) (_ : Finite ι) (μ : ι → HodgeTateWeightFamily l) (I : ι → Ideal R.R),
      (∀ i, IsQuot (loc k P) R ρ (PadicHodge.D.S k k P (μ i)) (I i)) ∧ J = ⨅ i, I i ∧
      ∀ i j, Induces j P → (μ i j).card = n ∧ ∀ a ∈ μ i j, 0 ≤ a ∧ a ≤ b
def Disj : Prop := ∀ (n l : ℕ) [Fact l.Prime] k P (E : Cf l) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ h h' I I',
  UniversalLiftingRingData k P E ρb R ρ → IsQuot (loc k P) R ρ (PadicHodge.D.S k k P h) I →
  IsQuot (loc k P) R ρ (PadicHodge.D.S k k P h') I' → (∃ j, Induces j P ∧ h j ≠ h' j) →
  ∃ a : ℕ, (l : R.R) ^ a ∈ I ⊔ I'
def BoxEta : Prop := ∀ (n l : ℕ) [Fact l.Prime] k P (E : Cf l) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ J I,
  UniversalLiftingRingData k P E ρb R ρ → IsQuot (loc k P) R ρ (TameTaylorWilesSystems.Box n (n - 1) k P) J →
  IsQuot (loc k P) R ρ (PadicHodge.D.S k k P (eta l n)) I →
  dm n k P (eta l n) = n ^ 2 + deg l k P * (n * (n - 1) / 2) ∧ J ≤ I ∧
  PolarisedDeformation.Box R J I (dm n k P (eta l n)) ∧ ∀ 𝔮 : Ideal R.R, 𝔮.IsPrime → J ≤ 𝔮 → (l : R.R) ∉ 𝔮 →
    (dm n k P (eta l n) + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R 𝔮 → I ≤ 𝔮
end T
end PerfectRingCohomology

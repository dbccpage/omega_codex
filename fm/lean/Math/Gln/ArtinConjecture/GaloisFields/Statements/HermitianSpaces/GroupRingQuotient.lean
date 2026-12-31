import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TameGroupRingLocalAlgebra
open Polynomial

abbrev O (p : ℕ) [Fact p.Prime] : Type := ↥(PadicComplexInt p)

def nIdeal (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] (J : Type) (τ : J → Γ) (P : ℕ) :
    Ideal (MonoidAlgebra (O p) Γ) :=
  Ideal.span (Set.range fun q => ∑ i ∈ Finset.range P, MonoidAlgebra.of (O p) Γ (τ q ^ i))

abbrev GroupRingQuotient (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] (J : Type) (τ : J → Γ) (P : ℕ) : Type :=
  MonoidAlgebra (O p) Γ ⧸ nIdeal p Γ J τ P

def cl {p : ℕ} [Fact p.Prime] {Γ : Type} [CommGroup Γ] {J : Type} {τ : J → Γ} {P : ℕ} (g : Γ) :
    GroupRingQuotient p Γ J τ P :=
  Ideal.Quotient.mk _ (MonoidAlgebra.of (O p) Γ g)

def Indep {Γ : Type} [CommGroup Γ] {J : Type} [Fintype J] (τ : J → Γ) (P : ℕ) : Prop :=
  ∀ e : J → ℕ, ∏ q, τ q ^ e q = 1 ↔ ∀ q, P ∣ e q

structure Dat (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] [Fintype Γ] (J : Type) [Fintype J] (τ : J → Γ)
    (k : ℕ) : Prop where
  pGroup₂ : IsPGroup p Γ
  k_pos : 1 ≤ k
  indep : Indep τ (p ^ k)

def FinFree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] [Fintype Γ] (J : Type) [Fintype J] (τ : J → Γ) (k : ℕ),
    Dat p Γ J τ k → Module.Free (O p) (GroupRingQuotient p Γ J τ (p ^ k)) ∧ Module.Finite (O p) (GroupRingQuotient p Γ J τ (p ^ k))

def Chars : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] [Fintype Γ] (J : Type) [Fintype J] (τ : J → Γ) (k : ℕ),
    Dat p Γ J τ k → ∀ χ : Γ →* ℂ_[p]ˣ,
      (∀ q, χ (τ q) ≠ 1) ↔ ∃ φ : GroupRingQuotient p Γ J τ (p ^ k) →ₐ[O p] ℂ_[p], ∀ g, φ (cl g) = (χ g : ℂ_[p])

def Separate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] [Fintype Γ] (J : Type) [Fintype J] (τ : J → Γ) (k : ℕ),
    Dat p Γ J τ k → ∀ a : GroupRingQuotient p Γ J τ (p ^ k),
      (∀ φ : GroupRingQuotient p Γ J τ (p ^ k) →ₐ[O p] ℂ_[p], φ a = 0) → a = 0

def LocHens : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] [Fintype Γ] (J : Type) [Fintype J] (τ : J → Γ) (k : ℕ),
    Dat p Γ J τ k → ∃ _ : HenselianLocalRing (GroupRingQuotient p Γ J τ (p ^ k)),
      Function.Surjective ((IsLocalRing.residue (GroupRingQuotient p Γ J τ (p ^ k))).comp (algebraMap (O p) (GroupRingQuotient p Γ J τ (p ^ k))))

abbrev ResidualGroupRing (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] (J : Type) (τ : J → Γ) (m : ℕ) : Type :=
  MonoidAlgebra (O p ⧸ Ideal.span {((p : O p)) ^ m}) (Γ ⧸ Subgroup.closure (Set.range τ))

def redIdeal (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] (J : Type) (τ : J → Γ) (k m : ℕ) :
    Ideal (MonoidAlgebra (O p) Γ) :=
  nIdeal p Γ J τ (p ^ k) ⊔ Ideal.span ({((p : MonoidAlgebra (O p) Γ)) ^ m} ∪
    Set.range (fun q => MonoidAlgebra.of (O p) Γ (τ q) - 1))

abbrev TameGroupRingReduction (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] (J : Type) (τ : J → Γ) (k m : ℕ) : Type :=
  MonoidAlgebra (O p) Γ ⧸ redIdeal p Γ J τ k m

def Reduce : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] [Fintype Γ] (J : Type) [Fintype J] (τ : J → Γ) (k m : ℕ),
    Dat p Γ J τ k → 1 ≤ m → m ≤ k →
      ∃ e : TameGroupRingReduction p Γ J τ k m ≃+* ResidualGroupRing p Γ J τ m,
        ∀ g : Γ, e (Ideal.Quotient.mk (redIdeal p Γ J τ k m) (MonoidAlgebra.of (O p) Γ g)) = MonoidAlgebra.single (QuotientGroup.mk g) 1

def LocHensBar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] [Fintype Γ] (J : Type) [Fintype J] (τ : J → Γ) (k m : ℕ),
    Dat p Γ J τ k → 1 ≤ m → ∃ _ : HenselianLocalRing (ResidualGroupRing p Γ J τ m),
      Function.Surjective ((IsLocalRing.residue (ResidualGroupRing p Γ J τ m)).comp
        ((algebraMap (O p ⧸ Ideal.span {((p : O p)) ^ m}) (ResidualGroupRing p Γ J τ m)).comp (Ideal.Quotient.mk _)))

def UnitHasTwoSquareRoots : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] [Fintype Γ] (J : Type) [Fintype J] (τ : J → Γ) (k : ℕ),
    p ≠ 2 → Dat p Γ J τ k → ∀ u : GroupRingQuotient p Γ J τ (p ^ k), IsUnit u →
      ∃ y, y ^ 2 = u ∧ y ≠ -y ∧ ∀ y', y' ^ 2 = u → y' = y ∨ y' = -y

def Sqrt2Bar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] [Fintype Γ] (J : Type) [Fintype J] (τ : J → Γ) (k m : ℕ),
    p ≠ 2 → Dat p Γ J τ k → 1 ≤ m → ∀ u : ResidualGroupRing p Γ J τ m, IsUnit u →
      ∃ y, y ^ 2 = u ∧ y ≠ -y ∧ ∀ y', y' ^ 2 = u → y' = y ∨ y' = -y

def fq (R : Type) [CommRing R] (q : ℕ) : R[X] := ∑ i ∈ Finset.range (q + 1), X ^ i

def FDeriv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] [Fintype Γ] (J : Type) [Fintype J] (τ : J → Γ) (k : ℕ),
    Dat p Γ J τ k → ∀ (j : J) (q : ℕ), p ^ k ∣ q + 1 →
      (fq _ q).eval (cl (τ j) : GroupRingQuotient p Γ J τ (p ^ k)) = 0 ∧
      (cl (τ j) - 1) * (derivative (fq _ q)).eval (cl (τ j)) * cl (τ j) = ((q + 1 : ℕ) : GroupRingQuotient p Γ J τ (p ^ k))

def FourSq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ A : Matrix (Fin 4) (Fin 4) ℤ_[p], IsUnit A.det ∧
    A.transpose * A = (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℤ_[p])

def GaussQ : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L], Module.finrank K L = 2 →
    ∀ (χ : MulChar L ℂ) (ψ : AddChar L ℂ), χ ≠ 1 → ψ ≠ 1 →
      (∀ t : K, t ≠ 0 → χ (algebraMap K L t) = 1) → (∀ t : K, ψ (algebraMap K L t) = 1) →
      gaussSum χ ψ = Fintype.card K

end ArtinGalois.TameGroupRingLocalAlgebra

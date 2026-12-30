import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Hypotheses

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting IsLocalRing

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

abbrev Cf (l : ℕ) [Fact l.Prime] : Type := IntermediateField ℚ_[l] (Ql l)
noncomputable def OE (E : Cf l) : Subring (Ql l) := E.toSubring ⊓ (Ol l).toSubring
noncomputable def rs (E : Cf l) : OE E →+* kl l :=
  (residue (Ol l)).comp (Subring.inclusion (T := (Ol l).toSubring) inf_le_right)
def push {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Rep n A) : Rep n B :=
  fun g => Matrix.GeneralLinearGroup.map f (ρ g)
def cj {A : Type} [CommRing A] (X : GL (Fin n) A) (ρ : Rep n A) : Rep n A := fun g => X * ρ g * X⁻¹

def Cont (H : Subgroup G) {A : Type} [CommRing A] (𝔞 : Ideal A) (ρ : Rep n A) : Prop :=
  ∀ N : ℕ, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H → ∀ i j, ((ρ g).val - 1) i j ∈ 𝔞 ^ N
structure IsLift (E : Cf l) (H : Subgroup G) (ρb : Rep n (kl l)) {A : Type} [CommRing A]
    [Algebra (OE E) A] (𝔞 : Ideal A) (ρ : Rep n A) : Prop where
  hom : IsHom H ρ
  cont : Cont H 𝔞 ρ
  red : ∀ g ∈ H, ∀ i j, ∃ o : OE E, (ρ g).val i j - algebraMap _ A o ∈ 𝔞 ∧ rs E o = (ρb g).val i j

structure CompleteNoetherianLocalAlgebra (E : Cf l) : Type 1 where
  R : Type
  [cr : CommRing R]
  [alg : Algebra (OE E) R]
  [noeth : IsNoetherianRing R]
  [lr : IsLocalRing R]
  complete : IsAdicComplete (maximalIdeal R) R
  lam : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ R o ∈ maximalIdeal R
  res : ∀ r : R, ∃ o : OE E, r - algebraMap _ R o ∈ maximalIdeal R
attribute [instance] CompleteNoetherianLocalAlgebra.cr CompleteNoetherianLocalAlgebra.alg CompleteNoetherianLocalAlgebra.noeth CompleteNoetherianLocalAlgebra.lr

def IsUniv (E : Cf l) (H : Subgroup G) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) : Prop :=
  IsLift E H ρb (maximalIdeal R.R) ρ ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep n A.R),
    IsLift E H ρb (maximalIdeal A.R) σ →
    ∃! f : R.R →ₐ[OE E] A.R, ∀ g ∈ H, push (f : R.R →+* A.R) ρ g = σ g

def IsPt (H : Subgroup G) {A : Type} [CommRing A] (ρ : Rep n A) (x : A →+* Ql l)
    (σ : Rep n (Ol l)) : Prop := ∀ g ∈ H, push x ρ g = gen σ g
noncomputable def bar {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A] (x : A →ₐ[OE E] Ql l) :
    Ql l ⊗[OE E] A →ₐ[Ql l] Ql l :=
  Algebra.TensorProduct.lift (AlgHom.id (Ql l) (Ql l)) x fun _ _ => Commute.all _ _
def OnComp {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A] (x₁ x₂ : A →ₐ[OE E] Ql l) : Prop :=
  ∃ 𝔭 ∈ minimalPrimes (Ql l ⊗[OE E] A), 𝔭 ≤ RingHom.ker (bar x₁) ∧ 𝔭 ≤ RingHom.ker (bar x₂)

structure IsQuot (H : Subgroup G) {E : Cf l} (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (S : Rep n (Ol l) → Prop)
    (I : Ideal R.R) : Prop where
  red : IsReduced (R.R ⧸ I)
  tf : ∀ r : R.R, (l : R.R) * r ∈ I → r ∈ I
  pts : ∀ (x : R.R →ₐ[OE E] Ql l) (σ : Rep n (Ol l)), IsPt H ρ (x : R.R →+* Ql l) σ →
    (I ≤ RingHom.ker x ↔ S σ)

def OnQuot (H : Subgroup G) {E : Cf l} (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (I : Ideal R.R)
    (ρ₁ ρ₂ : Rep n (Ol l)) : Prop :=
  ∃ x₁ x₂ : (R.R ⧸ I) →ₐ[OE E] Ql l,
    IsPt H ρ ((x₁ : (R.R ⧸ I) →+* Ql l).comp (Ideal.Quotient.mk I)) ρ₁ ∧
    IsPt H ρ ((x₂ : (R.R ⧸ I) →+* Ql l).comp (Ideal.Quotient.mk I)) ρ₂ ∧ OnComp x₁ x₂

def Induces (j : Qb →+* Ql l) (P : Ideal Zb) : Prop := ∀ x : Zb, x ∈ P ↔ ‖j (x : Qb)‖ < 1
def Large (E : Cf l) (k : Fld) (P : Ideal Zb) : Prop :=
  ∀ j : Qb →+* Ql l, Induces j P → ∀ a ∈ k, j a ∈ E
abbrev HodgeTateWeightFamily (l : ℕ) [Fact l.Prime] : Type := (Qb →+* Ql l) → Multiset ℤ
def Regular (n : ℕ) (P : Ideal Zb) (h : HodgeTateWeightFamily l) : Prop :=
  ∀ j, Induces j P → (h j).Nodup ∧ (h j).card = n

structure PH where
  cris : ∀ n, LocPred n
  dR : ∀ (n l : ℕ) [Fact l.Prime], Fld → Ideal Zb → Rep n (Ol l) → HodgeTateWeightFamily l → Prop

def PH.S (D : PH) (k k' : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily l) (σ : Rep n (Ol l)) : Prop :=
  D.dR n l k P σ h ∧ D.cris n l k' P σ
def PH.IsPotentiallyCrystalline₂ (D : PH) (k : Fld) (P : Ideal Zb) (σ : Rep n (Ol l)) : Prop :=
  ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ D.cris n l k' P σ

def SimNe (H : Subgroup G) (ρ₁ ρ₂ : Rep n (Ol l)) : Prop :=
  ∃ X : GL (Fin n) (Ol l), (∀ g ∈ H, red (cj X ρ₂) g = red ρ₁ g) ∧
    ∃ (E : Cf l) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), FiniteDimensional ℚ_[l] E ∧ IsUniv E H (red ρ₁) R ρ ∧
      ∃ x₁ x₂ : R.R →ₐ[OE E] Ql l, IsPt H ρ (x₁ : R.R →+* Ql l) ρ₁ ∧
        IsPt H ρ (x₂ : R.R →+* Ql l) (cj X ρ₂) ∧ OnComp x₁ x₂

def SimEq (D : PH) (k : Fld) (P : Ideal Zb) (ρ₁ ρ₂ : Rep n (Ol l)) : Prop :=
  ∃ X : GL (Fin n) (Ol l), (∀ g ∈ loc k P, red (cj X ρ₂) g = red ρ₁ g) ∧
    D.IsPotentiallyCrystalline₂ k P ρ₁ ∧ D.IsPotentiallyCrystalline₂ k P ρ₂ ∧ ∃ h : HodgeTateWeightFamily l, D.dR n l k P ρ₁ h ∧ D.dR n l k P ρ₂ h ∧
    ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    ∃ (E : Cf l) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (I : Ideal R.R), FiniteDimensional ℚ_[l] E ∧
      Large E k P ∧ IsUniv E (loc k P) (red ρ₁) R ρ ∧ IsQuot (loc k P) R ρ (D.S k k' P h) I ∧
      OnQuot (loc k P) R ρ I ρ₁ (cj X ρ₂)

def simB (D : PH) (n l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ₁ ρ₂ : Rep n (Ol l)) : Prop :=
  FiniteDimensional ℚ k ∧ P.IsMaximal ∧ IsRep (loc k P) ρ₁ ∧ IsRep (loc k P) ρ₂ ∧
    ((l : Zb) ∉ P → SimNe (loc k P) ρ₁ ρ₂) ∧ ((l : Zb) ∈ P → SimEq D k P ρ₁ ρ₂)

def IsDiagonalizableLift (D : PH) (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol l)) : Prop :=
  D.cris n l k P ρ ∧ ∃ χ : Fin n → G → (Ol l)ˣ, IsRep (loc k P) (dg χ) ∧ D.cris n l k P (dg χ) ∧
    simB D n l k P ρ (dg χ)
def pd (D : PH) (n l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol l)) : Prop :=
  FiniteDimensional ℚ k ∧ P.IsMaximal ∧ (l : Zb) ∈ P ∧ IsRep (loc k P) ρ ∧
    (∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ IsDiagonalizableLift D k' P ρ) ∧ ∃ h, D.dR n l k P ρ h ∧ Regular n P h

def FSmooth (E : Cf l) (A : Type) [CommRing A] [Algebra (OE E) A] : Prop :=
  ∀ (B C : Type) [CommRing B] [Algebra E B] [CommRing C] [Algebra E C], LiftingRingComputation.IsArtinLocalAlgebra E B → LiftingRingComputation.IsArtinLocalAlgebra E C →
    ∀ φ : B →ₐ[E] C, Function.Surjective φ → ∀ f : A →+* C,
    (∀ o : OE E, f (algebraMap _ A o) = algebraMap E C ⟨o, o.2.1⟩) →
    ∃ f' : A →+* B, (∀ o : OE E, f' (algebraMap _ A o) = algebraMap E B ⟨o, o.2.1⟩) ∧
      (φ : B →+* C).comp f' = f

def CrystallineQuotientRingExists (D : PH) : Prop :=
  ∀ (n l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (E : Cf l) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E)
    (ρ : Rep n R.R) (h : HodgeTateWeightFamily l), FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∈ P →
    FiniteDimensional ℚ_[l] E → Large E k P → IsUniv E (loc k P) ρb R ρ →
    ∀ k', k ≤ k' → FiniteDimensional ℚ k' →
      ∃ I, IsQuot (loc k P) R ρ (D.S k k' P h) I ∧ FSmooth E (R.R ⧸ I) ∧
        (Regular n P h → ∀ k'' I'', k' ≤ k'' → FiniteDimensional ℚ k'' →
          IsQuot (loc k P) R ρ (D.S k k'' P h) I'' → I.minimalPrimes ⊆ I''.minimalPrimes)

def Ifl (l : ℕ) (R : Type) [CommRing R] : Ideal R :=
  sInf {I | IsReduced (R ⧸ I) ∧ ∀ r : R, (l : R) * r ∈ I → r ∈ I}
def typeOf (lam : (Qb →+* Ql l) → Fin n → ℤ) : HodgeTateWeightFamily l :=
  fun j => Finset.univ.val.map fun i : Fin n => lam j i + ((n : ℤ) - 1 - i.val)
def Dom (k : Fld) (P : Ideal Zb) (lam : (Qb →+* Ql l) → Fin n → ℤ) : Prop :=
  (∀ j, Induces j P → Antitone (lam j)) ∧
    ∀ j j', Induces j P → Induces j' P → (∀ a ∈ k, j a = j' a) → lam j = lam j'
def PH.ST (D : PH) (k' : Fld) (P : Ideal Zb) (lam : (Qb →+* Ql l) → Fin n → ℤ)
    (σ : Rep n (Ol l)) : Prop := D.cris n l k' P σ ∧ D.dR n l k' P σ (typeOf lam)

def thorneRelation (D : PH) (n l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ₁ ρ₂ : Rep n (Ol l)) : Prop :=
  FiniteDimensional ℚ k ∧ P.IsMaximal ∧ IsRep (loc k P) ρ₁ ∧ IsRep (loc k P) ρ₂ ∧
  ∃ X : GL (Fin n) (Ol l), (∀ g ∈ loc k P, red (cj X ρ₂) g = red ρ₁ g) ∧
    ∃ (E : Cf l) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), FiniteDimensional ℚ_[l] E ∧
      IsUniv E (loc k P) (red ρ₁) R ρ ∧
      ((l : Zb) ∉ P → OnQuot (loc k P) R ρ (Ifl l R.R) ρ₁ (cj X ρ₂)) ∧
      ((l : Zb) ∈ P → Large E k P ∧ ∃ k' lam I, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Dom k P lam ∧
        D.ST k' P lam ρ₁ ∧ D.ST k' P lam ρ₂ ∧ IsQuot (loc k P) R ρ (D.ST k' P lam) I ∧
        OnQuot (loc k P) R ρ I ρ₁ (cj X ρ₂))

end LocalLiftingRing

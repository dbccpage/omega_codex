import Gln.AlgebraicGeometry.Flattening.Defs

open scoped nonZeroDivisors TensorProduct
open MvPolynomial

universe u

namespace FlatteningTheory

abbrev Fr (n r : ℕ) (A : Type u) [CommRing A] : Type u := Fin r → MvPolynomial (Fin n) A

abbrev Sub (n r : ℕ) (A : Type u) [CommRing A] : Type u :=
  Submodule (MvPolynomial (Fin n) A) (Fr n r A)

variable {n r : ℕ} {A O : Type u} [CommRing A] [CommRing O]

noncomputable def fmap (φ : A →+* O) (w : Fr n r A) : Fr n r O := fun i => MvPolynomial.map φ (w i)

noncomputable def bc (φ : A →+* O) (L : Sub n r A) : Sub n r O := Submodule.span _ (fmap φ '' L)

def CoefIn (𝔞 : Ideal A) (w : Fr n r A) : Prop := ∀ i α, (w i).coeff α ∈ 𝔞

def Pure (L : Sub n r A) : Prop :=
  ∀ 𝔞 : Ideal A, ∀ w ∈ L, CoefIn 𝔞 w → w ∈ (𝔞.map (C : A →+* MvPolynomial (Fin n) A)) • L

def FlatQ (L : Sub n r A) : Prop := Module.Flat A (Fr n r A ⧸ L)

def Fine (L : Sub n r A) : Prop := L.FG ∧ FlatQ L

def IsSat (T : Set A) (L N : Sub n r A) : Prop :=
  ∀ w, w ∈ N ↔ ∀ f ∈ T, ∃ k : ℕ, f ^ k • w ∈ L

def Valuative (t : O) : Prop := t ∈ O⁰ ∧ ∀ (x : O) (k : ℕ), x ∣ t ^ k ∨ t ^ k ∣ x

def RowPure : Prop := ∀ (n r : ℕ) (A : Type u) [CommRing A] (L : Sub n r A), FlatQ L ↔ Pure L

def RowBC : Prop := ∀ (n r : ℕ) (A O : Type u) [CommRing A] [CommRing O] [Algebra A O]
  (L : Sub n r A), ∃ q : (Fr n r A ⧸ L) →ₗ[A] (Fr n r O ⧸ bc (algebraMap A O) L),
    IsBaseChange O q ∧ ∀ w, q (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (fmap (algebraMap A O) w)

def RowGen : Prop := ∀ (n r : ℕ) (D : Type u) [CommRing D] [IsDomain D] (L : Sub n r D),
  ∃ g : D, g ≠ 0 ∧ FlatQ (bc (algebraMap D (Localization.Away g)) L)

def RowCrit : Prop := ∀ (n r : ℕ) (A : Type u) [CommRing A] [IsNoetherianRing A] (L : Sub n r A),
  (∀ 𝔭 : Ideal A, 𝔭.IsPrime → ∀ w ∈ L, CoefIn 𝔭 w → ∃ x ∉ 𝔭,
    x • w ∈ (𝔭.map (C : A →+* MvPolynomial (Fin n) A)) • L) → Pure L

def SyzygiesBaseChange : Prop := ∀ (n r s : ℕ) (A O : Type u) [CommRing A] [CommRing O] (φ : A →+* O)
  (l : Fin s → Fr n r A), FlatQ (Submodule.span _ (Set.range l) : Sub n r A) →
  ∀ z : Fr n s O, ∑ j, z j • fmap φ (l j) = 0 →
    z ∈ bc φ (LinearMap.ker (Fintype.linearCombination (MvPolynomial (Fin n) A) l))

def RowDesc : Prop := ∀ (n r : ℕ) (A O : Type u) [CommRing A] [IsNoetherianRing A] [CommRing O]
  [Algebra A O] (L : Sub n r A), FlatQ (bc (algebraMap A O) L) →
  ∃ O₁ : Subalgebra A O, O₁.FG ∧ FlatQ (bc (algebraMap A O₁) L)

def RowVal : Prop := ∀ (n r : ℕ) (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
  (L : Sub n r R), (∀ c : R, c ≠ 0 → ∀ w, c • w ∈ L → w ∈ L) → L.FG

def RowO : Prop := ∀ (n r : ℕ) (O : Type u) [CommRing O] (t : O) (N : Sub n r O), Valuative t →
  (∀ w, t • w ∈ N → w ∈ N) → Fine (bc (algebraMap O (Localization.Away t)) N) → Fine N

def RowLoc : Prop := ∀ (n r : ℕ) (A : Type u) [CommRing A] (L : Sub n r A),
  (∀ (d : A) (w : Fr n r A), fmap (algebraMap A (Localization.Away d)) w ∈
    bc (algebraMap A (Localization.Away d)) L ↔ ∃ k : ℕ, d ^ k • w ∈ L) ∧
  (∀ (d : A) (v : Fr n r (Localization.Away d)), ∃ (k : ℕ) (w : Fr n r A),
    algebraMap A (Localization.Away d) d ^ k • v = fmap (algebraMap A _) w) ∧
  ∀ T : Set A, Ideal.span T = ⊤ →
    (∀ d ∈ T, Fine (bc (algebraMap A (Localization.Away d)) L)) → Fine L

def RowFin : Prop := ∀ (n r : ℕ) (A O : Type u) [CommRing A] [CommRing O] (φ : A →+* O) (t : A)
  (L : Sub n r A) (N : Sub n r O), (bc (algebraMap A (Localization.Away t)) L).FG →
  IsSat {φ t} (bc φ L) N → Fine N →
  ∃ (A' : Type u) (_ : CommRing A') (ι : A →+* A') (ψ : A' →+* O), ι.FinitePresentation ∧
    ψ.comp ι = φ ∧ ∀ (E : Type u) [CommRing E] (χ : A' →+* E), χ (ι t) ∈ E⁰ →
      ∀ N' : Sub n r E, IsSat {χ (ι t)} (bc (χ.comp ι) L) N' → Fine N'

def RowZorn : Prop := ∀ (A : Type u) [CommRing A] (I : Ideal A), I.FG →
  ∀ Q : ∀ (E : Type u) [CommRing E], (A →+* E) → Prop,
  (∀ (E : Type u) [CommRing E] (φ : A →+* E) (T : Set E), Ideal.span T = ⊤ →
    (∀ d ∈ T, Q (Localization.Away d) ((algebraMap E _).comp φ)) → Q E φ) →
  (∀ (O : Type u) [CommRing O] (φ : A →+* O), ∀ t ∈ I, Valuative (φ t) →
    I.map φ = Ideal.span {φ t} →
    ∃ (A' : Type u) (_ : CommRing A') (ι : A →+* A') (ψ : A' →+* O), ι.FinitePresentation ∧
      ψ.comp ι = φ ∧ ∀ (E : Type u) [CommRing E] (χ : A' →+* E), χ (ι t) ∈ E⁰ →
        I.map (χ.comp ι) = Ideal.span {χ (ι t)} → Q E (χ.comp ι)) →
  ∃ J : Ideal A, J.FG ∧ J ≤ I ∧ (∃ k, I ^ k ≤ J) ∧
    ∀ (E : Type u) [CommRing E] (φ : A →+* E), Inv (J.map φ) → Q E φ

def RowCore : Prop := ∀ (n r : ℕ) (A : Type u) [CommRing A] (I : Ideal A) (L : Sub n r A), I.FG →
  (∀ f ∈ I, Fine (bc (algebraMap A (Localization.Away f)) L)) →
  ∃ J : Ideal A, J.FG ∧ J ≤ I ∧ (∃ k, I ^ k ≤ J) ∧
    ∀ (E : Type u) [CommRing E] (φ : A →+* E), Inv (J.map φ) →
      ∀ N : Sub n r E, IsSat (φ '' I) (bc φ L) N → Fine N

def RowAlg : Prop := ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.FiniteType A B] (I : Ideal A), I.FG →
  (∀ f ∈ I, Module.Flat A (Localization.Away (algebraMap A B f)) ∧
    Algebra.FinitePresentation A (Localization.Away (algebraMap A B f))) →
  ∃ J : Ideal A, J.FG ∧ J ≤ I ∧ (∃ k, I ^ k ≤ J) ∧
    ∀ (E D : Type u) [CommRing E] [CommRing D] [Algebra A E] [Algebra A D] [Algebra B D]
      [Algebra E D] [IsScalarTower A B D] [IsScalarTower A E D] [Algebra.IsPushout A B E D],
      Inv (J.map (algebraMap A E)) → ∀ K : Ideal D,
      (∀ x, x ∈ K ↔ ∀ f ∈ I, ∃ k : ℕ, algebraMap A D f ^ k * x = 0) →
      Module.Flat E (D ⧸ K) ∧ Algebra.FinitePresentation E (D ⧸ K)

end FlatteningTheory

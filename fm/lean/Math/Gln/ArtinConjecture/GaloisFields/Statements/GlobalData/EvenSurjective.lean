import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.Omega

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Data
open DworkFamily.St (Fld AbsGaloisRat Gal cyc)
noncomputable section
namespace ArtinGalois.BNodes6

def ForAllDataUpToNine (X : ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
    (d7 : I7 d6) (d8 : I8 d7), I9 d8 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] d1 d2 d3 d4 d5 d6 d7 d8 d9, X p d1 d2 d3 d4 d5 d6 d7 d8 d9
def I9Even : Prop := ForAllDataUpToNine fun _ _ d1 d2 _ _ _ _ _ _ d9 =>
  ∃ m, Module.finrank ℚ d9.F = 2 * m * Module.finrank ℚ (d2.kp ⊔ d1.Q' : Fld)
def I9Onto : Prop := ForAllDataUpToNine fun p _ d1 d2 _ _ _ d6 _ _ d9 =>
  ∀ σ1 ∈ Gal d1.Q', ∀ σ3 : AbsGaloisRat, ∀ σ2 ∈ Gal d2.kp, ∀ σ4 ∈ Gal d2.kp, ∃ g ∈ Gal d9.F, (∀ x ∈ d1.L, g x = σ1 x) ∧
    (∀ x ∈ d2.k, g x = σ2 x) ∧ (∀ x ∈ cyc p, g x = σ3 x) ∧ ∀ x ∈ d6.Mt, g x = σ4 x
def I9Mono : Prop := ForAllDataUpToNine fun p _ d1 d2 _ _ d5 d6 d7 d8 d9 =>
  ∀ (m' : ℕ) (t' : ℕ → Fld), Tower p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9.F) d9.F m' t' → Large d8 (t' m')
def LargeEx : Prop := (∀ (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld), (∀ l ∈ T, l.Prime) → LemmaB2_1 p T T' Fs) →
  ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6)
  (d8 : I8 d7), LargeExist d8

end ArtinGalois.BNodes6

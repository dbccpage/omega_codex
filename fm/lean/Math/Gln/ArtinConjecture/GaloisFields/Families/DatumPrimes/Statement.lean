import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.ConclusionStatement
set_option autoImplicit false
open NumberField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob cyc qN)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum Kf LieOverSamePlace TotReal)
noncomputable section
namespace ArtinGalois.Fam.F0K_dat

def FieldDisjointnessProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (F' : Fld), TotReal F' → d9.F ≤ F' →
  d2.E ⊓ F' = ⊥ ∧ d7.kk ≤ d2.E ⊔ F' ∧ ∀ g ∈ Gal d9.F, ∀ x ∈ d9.K, g x ∈ d9.K

def ExistsPlaceAbovePOutside : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (F' : Fld), FiniteDimensional ℚ F' → d7.kk ≤ d2.E ⊔ F' →
  ∀ vv : RamanujanSelberg.Pl d7.kk, ArtinGalois.Fam.Lies d7.fv vv →
  ∃ v : RamanujanSelberg.Pl F', (p : 𝓞 F') ∈ v.asIdeal ∧ ¬ ∃ w : RamanujanSelberg.Pl (d2.E ⊔ F' : Fld), ArtinGalois.Fam.PlaceLiesAbove w v ∧
    (∃ e : RamanujanSelberg.Pl d2.E, ArtinGalois.Fam.PlaceLiesAbove w e ∧ ArtinGalois.Fam.Ind (d3.j.comp (algebraMap d2.E Qb)) e) ∧ ArtinGalois.Fam.PlaceLiesAbove w vv

def CongruenceSubgroupTorsionFree₂ : Prop := ∀ (B : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum B) (w : RamanujanSelberg.Pl D.K) (v : RamanujanSelberg.Pl D.F) (N : ℕ),
  ArtinGalois.Fam.PlaceLiesAbove w v → (B.p : 𝓞 D.F) ∈ v.asIdeal → WithZero.exp (-(N : ℤ)) ≤ Valued.v (B.p : w.adicCompletion D.K) ^ 2 →
  D.nn = v.asIdeal ^ N → ∀ k ∈ ArtinGalois.Fam.Ucg w, ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1

def PlaceNormIsPower : Prop := ∀ (F F' : Fld) [NumberField F'], F ≤ F' → ∀ (Q : Ideal Zb), Q.IsMaximal → ∀ n : ℕ,
  (qN F Q : ZMod n) = 1 → (Ideal.absNorm (Q.under (𝓞 F')) : ZMod n) = 1

def N_join : Prop := FieldDisjointnessProperties → ExistsPlaceAbovePOutside → CongruenceSubgroupTorsionFree₂ → PlaceNormIsPower → ArtinGalois.Fam.F0_join.DatumExists
end ArtinGalois.Fam.F0K_dat

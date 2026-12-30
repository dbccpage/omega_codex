import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised

open scoped NumberField Polynomial
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements

noncomputable section
namespace FontaineMazurTotallyReal
variable {p : ℕ} [Fact p.Prime]

def IsConj (c : AbsGaloisRat) : Prop := ∃ φ : Qb →+* ℂ, ∀ x, φ (c x) = starRingEnd ℂ (φ x)

def DetForm (F : Fld) (u : ℕ) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) : Prop :=
  ∃ (χ : AbsGaloisRat → (Ql p)ˣ) (m : ℕ), 0 < m ∧ (∀ a ∈ Gal F, ∀ b ∈ Gal F, χ (a * b) = χ a * χ b) ∧
    (∀ g ∈ Gal F, χ g ^ m = 1) ∧ ∀ g ∈ Gal F, (gen r g).val.det * eps p g ^ u = χ g

def IsLocallyPotentiallyCrystalline (F : Fld) (P : Ideal Zb) (j : Qb →+* Ql p) (ρ : Rep p 2) : Prop :=
  ∃ H : Subgroup (Γ p), H ≤ localGaloisSubgroup j F P ∧ IsCrystallineRep H (pullbackToLocalGalois j ρ)

def BigImage (F : Fld) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) : Prop :=
  ∃ (i : ZMod p →+* ladicResidueField p) (Y : GL (Fin 2) (ladicResidueField p)), ∀ s : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
    Y * Matrix.GeneralLinearGroup.map i (s : GL (Fin 2) (ZMod p)) * Y⁻¹ ∈ red r '' (Gal F : Set AbsGaloisRat)

def heckeU {F : Fld} [NumberField F] (u : ℕ) (v : HeightOneSpectrum (𝓞 F)) (a : Multiset ℂ) : ℂ[X] :=
  (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ u * z)).prod

def FontaineMazurOddRankTwo : Prop := ∀ (p u : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsTotallyReal F]
  (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), 24 < p → Odd u → ¬ p ∣ u → IsRep F (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal F, r g = 1) →
  (∀ c, IsConj c → (gen r c).val.det = -1) →
  DetForm F u r →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j, Ind j P → IsLocallyPotentiallyCrystalline F P j (gen r) ∧
    HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) 1 {0, (u : ℤ)}) →
  BigImage F r →
  ∀ ι : Ql p ≃+* ℂ, ∃ φ : RamanujanSelberg.G F 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ {(u : ℂ) / 2, -(u : ℂ) / 2}) ∧
    ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B P →
      v.asIdeal = P.under (𝓞 F) → ∃ a : Multiset ℂ, RamanujanSelberg.Sat v φ a ∧ ∀ s, IsFrob F P s →
        (gen r s⁻¹).val.charpoly.map ι.toRingHom = heckeU u v a
end FontaineMazurTotallyReal

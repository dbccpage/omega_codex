import Gln.ArtinConjecture.GaloisFields.Families.Statements.DatumProperties
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.EvenSurjective
set_option autoImplicit false
open NumberField
open scoped Pointwise
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal cyc)
def AxisGen : Prop := ∀ (p : ℕ) [Fact p.Prime] (G Gv : Fld) (c : AbsGaloisRat) (Pv : Ideal Zb), FiniteDimensional ℚ G →
  ArtinGalois.Data.Over p Pv → ∃ (d : ℕ) (a : AbsGaloisRat → Fin d → ℤ_[p]), ArtinGalois.Data.IsAbelianProPQuotient₂ G Gv c Pv d a
def MuInf : Prop := ∀ (p : ℕ) [Fact p.Prime] (F' K Ω : Fld), 2 < p → FiniteDimensional ℚ F' → F' ≤ Ω → cyc p ≤ K →
  (∀ F1 : Fld, F' ≤ F1 → F1 ≤ Ω → FiniteDimensional ℚ F1 → ∀ F2, ArtinGalois.Data.CycExt p F1 F2 → F2 ≤ Ω) →
  ∀ n, cyc (p ^ n) ≤ K ⊔ Ω
def N_F0_join : Prop := ArtinGalois.BNodes2.DihedralStepTotallyRealClaims → ArtinGalois.BNodes2.TwoStepTowerUnramifiedClaims → ArtinGalois.BNodes6.I9Onto → ArtinGalois.BNodes2.ReflectionPrimesClaims → AxisGen → MuInf → F0_join
end ArtinGalois.Fam

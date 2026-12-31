import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PowerSumData
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.i5
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k]

def toP (p : (places k).P) : RamanujanSelberg.Pl k × ℕ+ := (wOf p, p.1.2.2)

theorem toP_injective : Function.Injective (toP (k := k)) := by
  intro p p' h
  apply (ArtinGaloisProofs.g1true.toPlaceNat_bij (k := k)).1
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x => ((x.2 : ℕ+) : ℕ)) h
  simp only [toP] at h1 h2
  simp only [ArtinGaloisProofs.g1true.toPlaceNat, ArtinGalois.AW.Places.deg, h1, h2]

theorem toP_surjective : Function.Surjective (toP (k := k)) := by
  rintro ⟨w, m⟩
  obtain ⟨p, hp⟩ := (ArtinGaloisProofs.g1true.toPlaceNat_bij (k := k)).2 (w, (m : ℕ) - 1)
  simp only [ArtinGaloisProofs.g1true.toPlaceNat, Prod.mk.injEq, ArtinGalois.AW.Places.deg] at hp
  refine ⟨p, Prod.ext hp.1 (PNat.coe_injective ?_)⟩
  have h1 := p.1.2.2.pos; have h2 := m.pos
  show ((p.1.2.2 : ℕ+) : ℕ) = (m : ℕ)
  omega

theorem pl_eq_of_wOf_eq {p p' : (places k).P} (h : wOf p = wOf p') : pl p = pl p' := by
  let q : (places k).P := ⟨(p'.1.1, p'.1.2.1, p.1.2.2), p'.2⟩
  have hq : q = p := toP_injective (Prod.ext (by show wOf p' = wOf p; exact h.symm) rfl)
  rw [← hq]; rfl

theorem bar_bar (p : (places k).P) : bar (bar p) = p := by
  obtain ⟨⟨v, b, m⟩, hb⟩ := p
  by_cases hs : (places k).split v
  · apply Subtype.ext
    simp [bar, hs]
  · apply Subtype.ext
    simp [bar, hs]

theorem wOf_eq_or_eq_conjOf (v : (places k).V) (p : (places k).P) (h : pl p = v) : wOf p = v.1 ∨ wOf p = conjOf v.1 := by
  subst h
  unfold wOf pl
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

end ArtinGaloisProofs.i5

theorem ArtinGalois.EulerProductComparison.i5_holds : ArtinGalois.EulerProductComparison.I5 := by
  unfold ArtinGalois.EulerProductComparison.I5
  intro k _ _
  refine ⟨Equiv.ofBijective _ ⟨ArtinGaloisProofs.i5.toP_injective (k := k), ArtinGaloisProofs.i5.toP_surjective⟩, fun p => ⟨rfl, rfl⟩,
    ArtinGaloisProofs.i5.bar_bar, fun p p' h => ArtinGaloisProofs.i5.pl_eq_of_wOf_eq h, ArtinGaloisProofs.g1true.absNorm_wOf, ArtinGaloisProofs.i5.wOf_eq_or_eq_conjOf⟩

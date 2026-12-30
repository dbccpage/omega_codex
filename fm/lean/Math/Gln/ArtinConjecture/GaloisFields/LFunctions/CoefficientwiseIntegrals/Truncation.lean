import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.FactorizationPieces
import Gln.ArtinConjecture.GaloisFields.LFunctions.CoefficientwiseIntegrals.TruncatedData
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Trunc
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.CoefficientwiseIntegralClaims ArtinGaloisProofs.MeanCoefficientwiseIntegral

theorem part_floor {P : Places} {s : ℝ} (hs : 0 ≤ s) (a : P.P → ℂ) :
    part 0 s a = tr ⌊s⌋₊ a := by
  funext p
  simp only [tr, part, Nat.cast_le, Nat.le_floor_iff hs]

theorem fam_floor {P : Places} {U : Type} [MeasurableSpace U] {m : Measure U} {G : U → ℂ}
    {a : U → P.P → ℂ} {L s : ℝ} (hLs : L ≤ s) (hf : Fam m G a L) :
    Fam m G a (⌊s⌋₊ : ℝ) :=
  ⟨hf.1, hf.2.1, hf.2.2.1, fun μ hμ => hf.2.2.2 μ
    (hLs.trans_lt (Nat.lt_of_floor_lt (by exact_mod_cast hμ)))⟩

end ArtinGaloisProofs.A6Trunc

namespace ArtinGalois.SelectionFamilyTruncation
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.CoefficientwiseIntegralClaims ArtinGaloisProofs.MeanCoefficientwiseIntegral ArtinGaloisProofs.A6Trunc

theorem truncN_holds : TruncN := by
  rintro ⟨⟨hM, hX, -⟩, hE, -⟩ P hP U inst m G a L s l hL hLs hf
  have hs : (0 : ℝ) ≤ s := (zero_le_one.trans hL).trans hLs
  have hf' := fam_floor hLs hf
  have h := seriesIntegral_quadraticExpSeries hM hX hE hP hf' le_rfl (fun p (_ : Unit) => l p) ()
  rw [seriesIntegral_eq_sum_coeff hM hP _ hf'.2.2.2 ()] at h
  simp only [part_floor hs]
  refine Eq.trans ?_ h
  rw [finsum_eq_sum_of_support_subset (s := ((hM P hP).2.1 (⌊s⌋₊ : ℝ)).2.toFinset) _ ?_]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [(hX P (Unit → ℂ)).2.2.2.2 Unit (fun p _ => l p) μ ()]
  · intro μ hμ
    rw [Set.Finite.coe_toFinset]
    by_contra hc
    exact hμ (by simp only; rw [hf'.2.2.2 μ (not_le.1 hc), zero_mul])

end ArtinGalois.SelectionFamilyTruncation

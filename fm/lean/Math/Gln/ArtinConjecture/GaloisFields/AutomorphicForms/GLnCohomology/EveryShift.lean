import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IntegralShift
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ShiftIntegralityCases
open ArtinGalois.ZCoh

theorem shift_cases (hP : ClozelPurityShift) (hN : NoHalfInt) (L : NumberFieldOddRank) [NumberField.IsTotallyComplex L.K] (f : RamanujanSelberg.Form L.K) (x : ℝ)
    (hn : f.n = L.N) (hs : ArtinGalois.Aut.Sph f.φ) (hr : RegAlgX L f x) :
    (∃ m : ℤ, x = m) ∨ (HalfChar L ∧ ∃ m : ℤ, x = m + 1 / 2) := by
  by_cases hh : HalfChar L
  · obtain ⟨m, hm⟩ := hP L f x hn hs hr
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Or.inl ⟨k, ?_⟩
      subst hk; push_cast at hm; linarith
    · refine Or.inr ⟨hh, k, ?_⟩
      subst hk; push_cast at hm; linarith
  · exact Or.inl (hN L f x hn hs hr hh)

end ArtinGaloisProofs.ShiftIntegralityCases

open ArtinGalois.ZCoh in
theorem ArtinGalois.ZCoh.twistedCohomologyOfPurity_holds : ArtinGalois.ZCoh.TwistedCohomologyOfPurity := by
  unfold ArtinGalois.ZCoh.TwistedCohomologyOfPurity
  intro hP hN hI hH L _
  unfold ArtinGalois.ZCoh.TwistedCohomologyAllShifts
  intro wt V _ _ σ hwt U Uw S f x A hn hLev hs hr hA hne
  rcases ArtinGaloisProofs.ShiftIntegralityCases.shift_cases hP hN L f x hn hs hr with ⟨m, rfl⟩ | ⟨hh, m, rfl⟩
  · exact hI L m wt σ hwt U Uw S f A hn hLev hs hr hA hne
  · exact hH L m hh wt σ hwt U Uw S f A hn hLev hs hr hA hne

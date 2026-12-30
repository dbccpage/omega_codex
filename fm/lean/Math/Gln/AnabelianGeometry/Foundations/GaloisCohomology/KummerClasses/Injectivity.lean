import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SUnits.Defs

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

theorem fixedRootMemBaseField_holds : FixedRootMemBaseField := by
  intro p hp K' _ _ N hN hpN d hfix hdN
  obtain ⟨b, hb⟩ := hdN
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [map_zero] at hb
    have : d = 0 := pow_eq_zero_iff (by omega) |>.1 hb.symm
    exact ⟨0, by rw [this, map_zero]⟩
  have hsep : (Polynomial.X ^ N - Polynomial.C b).Separable :=
    Polynomial.separable_X_pow_sub_C' p N b hpN hb0
  have hint : IsIntegral K' d := Algebra.IsIntegral.isIntegral d
  have hdv : minpoly K' d ∣ Polynomial.X ^ N - Polynomial.C b := by
    apply minpoly.dvd
    simp [hb]
  have hds : IsSeparable K' d := hsep.of_dvd hdv
  have hmem : d ∈ separableClosure K' (Cl K') := (mem_separableClosure_iff).2 hds
  set e : separableClosure K' (Cl K') := ⟨d, hmem⟩
  have hfe : ∀ f : Gal((separableClosure K' (Cl K'))/K'), f e = e := by
    intro f
    apply Subtype.ext
    have h1 := AlgEquiv.liftNormal_commutes f (Cl K') e
    have h2 := hfix (f.liftNormal (Cl K'))
    change (f e : Cl K') = d
    calc (f e : Cl K') = algebraMap (separableClosure K' (Cl K')) (Cl K') (f e) := rfl
      _ = f.liftNormal (Cl K') (algebraMap (separableClosure K' (Cl K')) (Cl K') e) := h1.symm
      _ = f.liftNormal (Cl K') d := rfl
      _ = d := h2
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed e).2 hfe
  refine ⟨a, ?_⟩
  have := congrArg (fun x : separableClosure K' (Cl K') => (x : Cl K')) ha
  simpa using this

end KummerReductionSourceData
end G
end PadicSections

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.CrossedHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.Factorization
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.ProjectorMultiple

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ex_ext : Ext_Cut p := by
  intro hExp H0 F _ _ _ _ _ _ ρ V W N L A κ r c _ hNW hidx hNn hNab hκ hCro hDvP hSpl hGram
  obtain ⟨E, hEd, hcomm, hN⟩ := ex_proj hExp N A κ r c hNW hidx hNn hNab hκ hCro hDvP hSpl hGram
  have hh : 4 ≤ L.h := hSpl.1
  exact ex_fin A N c (ex_fac A (by omega)) (ex_ne A (by omega)) E hEd hcomm hN

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

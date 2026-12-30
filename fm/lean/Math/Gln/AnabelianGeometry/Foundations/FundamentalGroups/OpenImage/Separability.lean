import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GaloisCompactness

noncomputable section

namespace PadicSections
namespace G
namespace TameExtensionSeparable

theorem constantExtension_le_separableClosure {p : ℕ} [Fact p.Prime] :
    HE.kz (F := ZMod p) p ≤ separableClosure (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) := by
  rw [le_separableClosure_iff, HE.kz, IntermediateField.isSeparable_adjoin_iff_isSeparable]
  rintro c ⟨n, hn, hc⟩
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  have hsep : (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial (RatFunc (ZMod p))).Separable :=
    galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))
  exact hsep.of_dvd (minpoly.dvd _ _ (by simp [hc]))

theorem mSep {p : ℕ} [Fact p.Prime] (T : Set (HE.Cl (RatFunc (ZMod p)))) :
    ∀ x ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p T, IsSeparable (RatFunc (ZMod p)) x := by
  have hle : MaximalSolvablePrimeToPExtension (F := ZMod p) p T ≤ separableClosure (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) := by
    rw [MaximalSolvablePrimeToPExtension]
    refine iSup_le fun E => ?_
    obtain ⟨E, hfd, hgal, -, -, -⟩ := E
    intro x hx
    have : Algebra.IsSeparable (RatFunc (ZMod p)) (HE.kz (F := ZMod p) p) :=
      (le_separableClosure_iff _ _ _).mp constantExtension_le_separableClosure
    have h1 : IsSeparable (HE.kz (F := ZMod p) p) (⟨x, hx⟩ : E) := Algebra.IsSeparable.isSeparable _ _
    have h2 : IsSeparable (HE.kz (F := ZMod p) p) x := by
      unfold IsSeparable at h1 ⊢
      rw [← minpoly.algebraMap_eq (algebraMap E (HE.Cl (RatFunc (ZMod p)))).injective] at h1
      exact h1
    exact mem_separableClosure_iff.mpr (IsSeparable.of_algebra_isSeparable_of_isSeparable _ h2)
  exact fun x hx => mem_separableClosure_iff.mp (hle hx)

end TameExtensionSeparable
end G
end PadicSections

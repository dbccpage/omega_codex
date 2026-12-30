import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerDefs

noncomputable section

namespace PadicSections
namespace G

theorem residue_algebraMap_eq_residueHom {L T K : Type} [Field L] [Field T] [Algebra L T] [Field K]
    (W : ValuationSubring T) (f : IsLocalRing.ResidueField W →+* K)
    (b : W.comap (algebraMap L T)) :
    f (IsLocalRing.residue W ⟨algebraMap L T b, b.2⟩) =
      f (grdOneResHom (algebraMap L T) (W.comap (algebraMap L T)) W (fun _ => Iff.rfl)
        (IsLocalRing.residue _ b)) := by
  unfold grdOneResHom
  rw [IsLocalRing.ResidueField.map_residue]
  rfl

theorem exists_residue_map_eq_inv {T K : Type} [Field T] [Field K] (W : ValuationSubring T)
    (f : IsLocalRing.ResidueField W →+* K) (r : W) (hr : f (IsLocalRing.residue W r) ≠ 0) :
    ∃ r' : W, f (IsLocalRing.residue W r') = (f (IsLocalRing.residue W r))⁻¹ := by
  have hres : IsLocalRing.residue W r ≠ 0 := by
    intro h0; apply hr; rw [h0, map_zero]
  obtain ⟨u, rfl⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit r).1 hres
  refine ⟨((u⁻¹ : Wˣ) : W), eq_inv_of_mul_eq_one_left ?_⟩
  rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]

end G
end PadicSections

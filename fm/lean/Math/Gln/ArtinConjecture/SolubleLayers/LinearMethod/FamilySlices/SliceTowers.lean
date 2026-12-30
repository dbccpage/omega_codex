import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.TowerEulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Blocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Construction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.InducedLimitForms
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.InducedAxis.SliceAxis
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
namespace ArtinSoluble.L.Cut
open Filter Polynomial Fam Main.LayerFamilies
open Z (Reached reached_K)
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : G.Model B.toZ)

include M in
theorem isIso : IsIso B := ⟨fun _ => J.iC.surjective.exists.trans (exists_congr fun a => (M.base.ι a).congr_left.trans eq_comm)⟩

theorem Raw.sliceTower_aux {A : R.Slice M.S} {F s Q} (r : Raw (B := B) A F) (h : G.IsPushedForwardFamily (F _ (reached_K _)) s Q) : G.IsPushedForwardFamily (r.fam _ (reached_K _)) s Q :=
  ⟨h.rank, h.level, fun x => (and_iff_left (absurd rfl)).trans (h.pts x), fun x m => h.forms x m.1, fun v w n l => (r.H_off _ _ n).trans (h.H v w n l)⟩

theorem of_axis {p : ℕ} [Fact p.Prime] {D : R.Setting p} {Y : R.Family D} {A : R.Slice D} (m : Cut Y A) {P : Y.𝕋[X]} {φ}
    (k : P.map Y.axis = (Y.ind φ).charpolyRev) : (P.map (m.f.comp (algebraMap Y.𝕋 _))).map (Ideal.Quotient.mk A.𝔓) = (A.V φ).charpolyRev := by
  obtain ⟨d, u, e⟩ := exists_diag m.a m.a_of m.a_ψ
  refine .trans ?_ (charpolyRev_diag (M := Y.ind.map m.a φ) u (e φ))
  refine .trans ?_ (show (Y.ind φ).charpolyRev.map m.a = _ from congrArg (·.poly φ) (Det.map_of Y.ind m.a))
  rw [← k]; ext; simp [m.a_axis]

end ArtinSoluble.L.Cut

namespace ArtinSoluble.L.Model.Slices
end ArtinSoluble.L.Model.Slices

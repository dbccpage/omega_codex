import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Blocks
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slices.Ramified
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Cut
open Filter Topology Polynomial Ultra Main.LayerFamilies

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {Bz : Z.Base J.p}

theorem _root_.ArtinSoluble.L.Model.Slices.eulerDvd {B : Base J.p} {M : Model G B} (s : M.Slices) (hF : Main.FamilyTheorems) [Fam.IsIso M.setting.B] (b : Bool) {q : Marked J.p}
    (hw : q.w ∈ M.setting.R) (hq : q.IsOver M.setting.K) : (s.𝒯.fam _ (Z.reached_K _)).EulerDvd q.w ⟨q.τ, hq.isTau.1.2⟩ ⟨q.φ, hq.isFrob.1⟩
      (cond b (s.X₀.δ q) 1) (cond b s.X₀.Hminus s.X₀.Hplus q) := by
  have : M.setting.B.Over M.setting.K.toSubgroup := M.setting.isOver M.setting.K_le_kF
  refine Cut.eulerDvd (B := M.setting.B) ⟨hq, M.setting.R_deep _ hw⟩ (n := s.X₀.n) (by cases b; exacts [one_pow _, s.cut₀.laws.δ_pow q hw hq]) (block J b) fun x hx => ?_
  obtain ⟨χ, y, Fs, ap, ext, is⟩ := s.fake.forms x hx
  obtain ⟨v, t, f, γ, h, k⟩ := exists_sumLim hF M.toPreModel.1 hw hq ap is
  have e (a) : ArtinGalois.Fam.cstQ J.p (y (M.e a)) = x (s.cut₀.f.comp (algebraMap M.Y.𝕋 M.Y.𝕋W) a) := by
    rw [← ext.1, ← M.extendedEquiv_algebraMap]; exact congrArg x (s.e_s _)
  refine ⟨v, t, f, γ, h, fun j hj => ?_, fun i => ?_⟩
  · refine (congrArg _ ((e _).trans (congrArg x ?_))).mp ((k b).1 j hj)
    cases b; exacts [RingHom.map_one _, (s.cut₀.δ q).symm]
  · refine (congrArg _ ((e _).trans (congrArg x ((coeff_map ..).symm.trans (congrArg (coeff · i) ?_))))).mp ((k b).2 i)
    cases b; exacts [(s.cut₀.Hplus q).symm, (s.cut₀.Hminus q).symm]

end ArtinSoluble.L.Cut

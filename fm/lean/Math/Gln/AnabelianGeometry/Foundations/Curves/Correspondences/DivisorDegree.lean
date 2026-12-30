import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Explicit
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B

theorem divisor_pullback_of_isPullback {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Field E] [Algebra k F]
    [Algebra k E] (hF : IsFunField k F) (hE : IsFunField k E) (a : F →ₐ[k] E) (D : HDiv k F)
    (D' : HDiv k E) (h : IsDivisorPullback₂ a D D') : PadicSections.G.IsDivisorPullback a D D' := by
  intro P T hT
  refine ⟨fun V t hV ht => h P V t T hV.symm ht hT, fun hn => ?_⟩
  exact absurd (rfl : PadicSections.G.VBelow a P (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a P)) (hn _)

theorem deg_eq_sum_coeff_of_place_deg_one {k L : Type} [Field k] [Field L] [Algebra k L]
    (h1 : ∀ V : HPlace k L, V.deg = 1) (D : HDiv k L) : D.deg = D.sum fun _ n => n := by
  unfold HDiv.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [h1 V]; simp

theorem cg_of : CorrespondenceKeepsDegreeZero := by
  intro k F E F' _ _ _ _ _ _ _ _ hF hE hF' a b D D' D'' hPu hPh hD
  classical
  have h1E : ∀ W : HPlace k E, W.deg = 1 := (PadicSections.V.CBaseT_base k E hE).2.2.2.2.2.1
  have h1F : ∀ W : HPlace k F, W.deg = 1 := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1
  have h1F' : ∀ W : HPlace k F', W.deg = 1 := (PadicSections.V.CBaseT_base k F' hF').2.2.2.2.2.1
  have hD' : D'.deg = 0 := by
    rw [PadicSections.G.PullbackAdditiveUnique.uniq hF hE a D D' _ (divisor_pullback_of_isPullback hF hE a D D' hPu)
      (PadicSections.G.PullbackExistsPrincipal.pull_spec hF hE a D),
      PadicSections.G.VDegPull.deg_pull hF hE a (PadicSections.G.VDegTow.idx a) h1F
        (fun V => PadicSections.G.VDegMain.single_deg hF hE a V) D, hD, mul_zero]
  have hmap : D'' = Finsupp.mapDomain (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF' hE b) D' := by
    ext V
    rw [hPh V, Finsupp.mapDomain, Finsupp.sum_apply]
    refine Finsupp.sum_congr fun W _ => ?_
    rw [Finsupp.single_apply]
    have : (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF' hE b W = V) ↔ W.1.comap b.toRingHom = V.1 := by
      constructor
      · intro h; rw [← h]; rfl
      · intro h; exact Subtype.ext h
    by_cases hW : W.1.comap b.toRingHom = V.1
    · rw [if_pos (this.2 hW), if_pos hW]
    · rw [if_neg (fun h => hW (this.1 h)), if_neg hW]
  rw [hmap, deg_eq_sum_coeff_of_place_deg_one h1F', Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
    ← deg_eq_sum_coeff_of_place_deg_one h1E, hD']

end PadicSections.G.ZarhinThetaJacobians

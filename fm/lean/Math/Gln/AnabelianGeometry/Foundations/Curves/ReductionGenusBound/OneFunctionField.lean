import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionGenusBound.Defs
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.ResidueFieldClosed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.BaseLayer
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B Classical

theorem grdOne2D2Core_of (hB : GenusLowerBoundFromReductions) (hCc : ReductionGraphConnected) (hD : ExistsSeparatingFunctionNonempty)
    (hE : ExistsGaussReductionData) (hComb : ConnectedRelationDisjointFamily) (hRel : ClassRelationTransitive)
    (hLift : GoodReductionHasNonconstant) (hGen : ReductionGenusIndependent) : ReductionGenusSumLe := by
  intro k₁ F _ _ _ p O z₀ hset hO gF hgF m w hw gs hgs
  choose y hyc hyw hyv using fun i => hLift k₁ F O (w i) (gs i) (hgs i)
  have hov : ∀ i, (w i).comap (algebraMap k₁ F) = O := fun i => by
    obtain ⟨h, -⟩ := hgs i
    ext c
    rw [ValuationSubring.mem_comap]
    exact h c
  obtain ⟨z, hz, hzG⟩ : ∃ z : F, GrdSet (k₁ := k₁) p z ∧ ∀ i, GrdGauss O z (w i) := by
    by_cases hm : (Finset.univ.image y).Nonempty
    · obtain ⟨z, hz, -, -, hW⟩ := hD k₁ F p O z₀ hset (Finset.univ.image y) hm (by
        intro a ha
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
        exact hyc i)
      exact ⟨z, hz, fun i => hW (w i) (hov i)
        ⟨y i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hyw i, hyv i⟩⟩
    · refine ⟨z₀, hset, fun i => ?_⟩
      exact absurd ⟨y i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ hm
  obtain ⟨ι, hι, Wv, Fb, hF, hA, res, hdat, -⟩ := hE k₁ F p O z hz
  letI := hι
  letI := hF
  letI := hA
  choose j hj using fun i => hdat.2.2.1 (w i) (hzG i)
  have hjinj : Function.Injective j := fun a b h => hw (by rw [← hj a, ← hj b, h])
  haveI hAC : IsAlgClosed (IsLocalRing.ResidueField O) := GrdNineBAlgCl_holds k₁ O hz.1
  have gex : ∀ t, ∃ g : ℤ, (∀ i, j i = t → g = gs i) ∧ 0 ≤ g ∧
      IsGenus (IsLocalRing.ResidueField O) (Fb t) g := by
    intro t
    by_cases ht : ∃ i, j i = t
    · obtain ⟨i, rfl⟩ := ht
      have hg' := hgs i
      rw [← hj i] at hg'
      obtain ⟨h, -, hgen⟩ := hg'
      have hd := hdat.2.2.2 (j i)
      have hG := hGen k₁ F O (Wv (j i)) h (Fb (j i)) (res (j i)) hd.1 hd.2.1 hd.2.2.1 (gs i) hgen
      exact ⟨gs i, fun i' h' => by rw [hjinj h'], UltralimitFunctionField.genus_nonneg_of_isAlgClosed₂ hAC hd.2.2.2 hG, hG⟩
    · obtain ⟨g, hg⟩ := (V.CBaseT_base (IsLocalRing.ResidueField O) (Fb t) (hdat.2.2.2 t).2.2.2).1
      exact ⟨g, fun i h => absurd ⟨i, h⟩ ht, by positivity, hg⟩
  choose gv hgv1 hgv0 hgvG using gex
  have hsymm : ∀ P Q : GrdPt O Fb, GrdSame O z Wv Fb res P Q → GrdSame O z Wv Fb res Q P := by
    intro P Q h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, fun b hb => (h3 b hb).imp fun c hc => ⟨hc.2, hc.1⟩⟩
    · exact Or.inr ⟨h2, h1, fun b hb => (h3 b hb).imp fun c hc => ⟨hc.2, hc.1⟩⟩
  obtain ⟨cl, hdisj, hcls, hcnt⟩ := hComb ι (GrdPt O Fb) Sigma.fst (GrdSame O z Wv Fb res) hsymm
    (hRel k₁ F O z ι Wv Fb res) (fun I h1 h2 => hCc k₁ F p O z hz hO ι Wv Fb res hdat I h1 h2)
  have hb := hB k₁ F p O z hz ι Wv Fb res hdat gF hgF gv hgvG cl hdisj hcls
  have hsum : ∑ i, gs i ≤ ∑ t, gv t := by
    calc ∑ i, gs i = ∑ i, gv (j i) := Finset.sum_congr rfl fun i _ => (hgv1 _ i rfl).symm
      _ = ∑ t ∈ Finset.univ.image j, gv t :=
          (Finset.sum_image (fun a _ b _ h => hjinj h)).symm
      _ ≤ ∑ t, gv t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun t _ _ => hgv0 t)
  linarith

end G
end PadicSections

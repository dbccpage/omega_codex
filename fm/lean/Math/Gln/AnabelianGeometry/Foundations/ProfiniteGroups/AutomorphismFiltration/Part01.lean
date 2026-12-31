import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Statements
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas
import Gln.AnabelianGeometry.Foundations.Parts.Part09

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

theorem automorphismFiltration_lemma2 {H D : Type} [Group D] [TopologicalSpace D] (r r' : H → D ≃ₜ* D) (h : H)
    (b : D ≃ₜ* D) (hc : ∀ y, r' h (b y) = b (r h y)) (y : D) :
    (((r' h).symm.trans (b.trans (r' h))).trans b.symm) y = (zA r r' h).symm y := by
  apply (zA r r' h).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  simp only [zA, ContinuousMulEquiv.trans_apply]
  have h1 : r' h (b ((r' h).symm y)) = b (r h ((r' h).symm y)) := hc _
  rw [h1, ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply,
    ContinuousMulEquiv.apply_symm_apply]

theorem automorphismFiltration_lemma1 (hPw : TowerAuxiliaryStatement₂) :
    AutMemNextLevel := by
  intro l _ D _ _ _ _ _ I _ _ x i0 ch H _ _ _ _ r r' LD h0 q0 J ctx j hj hP hz t ht
  obtain ⟨hne, hD, -, -, hLD, -, -, -⟩ := ctx
  obtain ⟨hq, -, hc, hconj⟩ := hLD t ht
  choose g hg using hconj
  refine hPw l D I x i0 ch hne hD j hj t.2.1 (r' t.1) t.2.2 g hq hg (hP.2 t ht) ?_
  obtain ⟨f, hf⟩ := hz t.1
  have hs := conjugatorFamily_symm hf
  refine ⟨_, fun i => ?_, hs.2⟩
  rw [automorphismFiltration_lemma2 r r' t.1 t.2.1 hc]
  exact hs.1 i

end AutFiltrationInduction
end G
end PadicSections

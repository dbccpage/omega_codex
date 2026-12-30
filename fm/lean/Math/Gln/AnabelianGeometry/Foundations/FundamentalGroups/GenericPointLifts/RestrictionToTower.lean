import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem normal_twT {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) : Normal L (twT k L A l S) := by
  unfold twT
  exact IntermediateField.normal_iSup (h := fun E => by have := E.2.2.1; infer_instance)

theorem exists_apply_embedding_eq_embedding {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
    {S : Set (HPlace k L)} {S' : Set (HPlace A F)}
    (io : twT k L A l S →+* twT A F AA l S')
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (σ : towerGaloisGroup₂ A F AA l S') (y : twT k L A l S) : ∃ y' : twT k L A l S, σ (io y) = io y' := by
  have : Normal L (twT k L A l S) := normal_twT l S
  have hint : IsIntegral L y := Algebra.IsIntegral.isIntegral y
  have hs := Normal.splits (inferInstance : Normal L (twT k L A l S)) y
  have h0 : (minpoly L y).map (algebraMap L (twT k L A l S)) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  set φ := io.comp (algebraMap L (twT k L A l S)) with hφ
  have hσφ : (σ : twT A F AA l S' →+* twT A F AA l S').comp φ = φ := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, φ, hio]
    exact σ.commutes _
  have hr : (((minpoly L y).map (algebraMap L _)).map io).IsRoot (σ (io y)) := by
    rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map, ← hφ, ← hσφ]
    have h1 := Polynomial.hom_eval₂ (minpoly L y) φ (σ : twT A F AA l S' →+* twT A F AA l S') (io y)
    have h2 := Polynomial.hom_eval₂ (minpoly L y) (algebraMap L (twT k L A l S)) io y
    rw [← RingHom.coe_coe σ, ← h1, hφ, ← h2, ← Polynomial.aeval_def, minpoly.aeval, map_zero, map_zero]
  obtain ⟨y', hy'⟩ := hs.mem_range_of_isRoot h0 hr
  exact ⟨y', hy'.symm⟩

theorem restriction_preserves_tower_image : GenericPointIsoRestriction := by
  intro _ k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l x z W Wc D e hr eb O _ G io R hc x' y
  have hio := hc.2.2.2.2.2.1
  have hdat := hc.2.2.2.2.1.1
  set σ := R.red.symm (e x') with hσ
  have hphi : (GenericPointGroupIso e R) x' = σ := rfl
  rw [hphi]
  obtain ⟨y', hy'⟩ := exists_apply_embedding_eq_embedding io hio σ y
  rw [hy']
  congr 1
  obtain ⟨h1, h1'⟩ := R.reduction_towerEmbedding y
  obtain ⟨h2, h2'⟩ := R.red_r σ ⟨io y, h1⟩
  obtain ⟨h3, h3'⟩ := R.reduction_towerEmbedding y'
  have e1 : (⟨σ (io y), h2⟩ : R.B) = ⟨io y', h3⟩ := Subtype.ext hy'
  have hred : R.red σ = e x' := by rw [hσ]; exact R.red.apply_symm_apply _
  apply Subtype.ext
  rw [← h3', ← e1, h2', hred]
  exact (hdat x' y _ h1').symm

end G
end PadicSections

end

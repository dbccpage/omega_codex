import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.SectionExtension

noncomputable section
open NumberField
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (Qb residueFieldSize₂)
theorem xa_holds : XA := by
  intro F
  have := FourPuncturedLine.isAlgClosure_algebraicClosure_rat ℂ
  have : Normal F Qb := Normal.tower_top_of_normal ℚ F Qb
  have r : ∀ (σ : HilbertEigenformVarieties.ComplexAutomorphismsOver F) x, (AlgEquiv.restrictNormalHom Qb σ x : ℂ) = σ x := fun σ x => σ.restrictNormal_commutes Qb x
  refine ⟨⟨AlgEquiv.restrictNormalHom Qb, fun g => ?_, r⟩, fun p _ e => ⟨fun x y a _ => ?_, fun σ τ a b x y c d => ?_⟩⟩
  · obtain ⟨s, h⟩ := FourPuncturedLine.exists_ringEquiv_extending_of_isAlgClosed₂ (algebraMap Qb ℂ) g.toRingEquiv
    exact ⟨.ofRingEquiv (f := s) fun x => (h x).trans (congrArg _ (g.commutes x)), AlgEquiv.ext fun x => Subtype.ext ((r _ x).trans (h x))⟩
  · obtain rfl : y = x := Subtype.ext a
    simp
  · have u := b x _ (r τ x) d
    have v := a _ y (c.trans (congrArg σ (r τ x).symm)) (by
      simpa using (IsUltrametricDist.norm_add_le_max _ (e x)).trans (max_le u.le d))
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt v u)
end ProPGrothendieck.GrothendieckReductions.S

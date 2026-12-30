import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.DualPairingVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.SubgroupsAndLogarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspOrthogonality.Main
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.DeterminantFactorization
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

theorem continuous_mulAut_conj_toMonoidHom₂ (s : D) : Continuous ((MulAut.conj s).toMonoidHom : D →* D) :=
  (continuous_const.mul continuous_id).mul continuous_const

theorem UP_conj {n : ℕ} {x : Fin n → F} {i i' : F →* D} {t : Fin n → D} {c0 : Fin n}
    (hUP : doubleUniversalProperty p x i i' t c0) (s : D) :
    doubleUniversalProperty p x ((MulAut.conj s).toMonoidHom.comp i) ((MulAut.conj s).toMonoidHom.comp i')
      (fun c => s * t c * s⁻¹) c0 := by
  intro P _ _ _ _ _ _ hP u u' τ hu hu' hτ hc
  obtain ⟨h, ⟨hh, hhi, hhi', hht⟩, huq⟩ := hUP P hP u u' τ hu hu' hτ hc
  have e : ∀ d : D, s⁻¹ * (s * d * s⁻¹) * s⁻¹⁻¹ = d := fun d => by group
  refine ⟨h.comp (MulAut.conj s⁻¹).toMonoidHom, ⟨hh.comp (continuous_mulAut_conj_toMonoidHom₂ s⁻¹), fun z => ?_,
    fun z => ?_, fun c => ?_⟩, fun h' ⟨hc', hi1, hi2, ht'⟩ => ?_⟩
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, e, hhi]
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, e, hhi']
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, e, hht]
  · have h2 := huq (h'.comp (MulAut.conj s).toMonoidHom) ⟨hc'.comp (continuous_mulAut_conj_toMonoidHom₂ s),
      fun z => by simpa using hi1 z, fun z => by simpa using hi2 z, fun c => by simpa using ht' c⟩
    have key : ∀ d, h' d = h (s⁻¹ * d * s) := fun d => by
      have := DFunLike.congr_fun h2 (s⁻¹ * d * s)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
      rw [← this, show s * (s⁻¹ * d * s) * s⁻¹ = d by group]
    ext d
    rw [key]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
end

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble

import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.PeriodModule
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.Sd4L_Set_A
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR

variable {l n : ℕ} {F : Type} [Field F] (a : Fin n → Option F)

theorem alg_eq (c : F) : algebraMap F (MarkedLineTower l a) c = cM l a c := rfl

theorem t_transc : Transcendental F (tM l a) := by
  unfold tM
  rw [transcendental_algebraMap_iff (algebraMap (RatFunc F) (MarkedLineTower l a)).injective]
  rw [← RatFunc.algebraMap_X, transcendental_algebraMap_iff (RatFunc.algebraMap_injective F)]
  exact Polynomial.transcendental_X F

theorem map_eq : ((algebraMap F⟮tM l a⟯ (MarkedLineTower l a)).comp
    (RatFunc.algEquivOfTranscendental (tM l a) (t_transc a)).toRingEquiv.toRingHom) =
      algebraMap (RatFunc F) (MarkedLineTower l a) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial F))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_ringEquiv]
    rw [RatFunc.algebraMap_C]
    exact congrArg Subtype.val ((RatFunc.algEquivOfTranscendental (tM l a) (t_transc a)).commutes c)
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_ringEquiv]
    rw [RatFunc.algebraMap_X]
    exact RatFunc.algEquivOfTranscendental_X (tM l a) (t_transc a)

theorem alg_over : Algebra.IsAlgebraic F⟮tM l a⟯ (MarkedLineTower l a) := by
  constructor
  intro z
  have hz : IsAlgebraic (RatFunc F) z := by
    rw [IntermediateField.isAlgebraic_iff]
    exact Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨p, hp, hp0⟩ := hz
  set φ := (RatFunc.algEquivOfTranscendental (tM l a) (t_transc a)).toRingEquiv.toRingHom
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, map_eq a, ← Polynomial.aeval_def]
  exact hp0

theorem exists_gaussPoint_valuation [Fact l.Prime] [IsAlgClosed F] (hGx : GaussNormProlongation) (ι : F →+* ℂ_[l]) (b : F) (α : ℚ) :
    ∃ v, IsIrrationalGaussNorm ι (tM l a) b ((l : ℝ) ^ ((α : ℝ) - √2)) v :=
  hGx l F (MarkedLineTower l a) ι (tM l a) b inferInstance (t_transc a) (alg_over a) α

end PadicSections.G.Sd4L_Set_A

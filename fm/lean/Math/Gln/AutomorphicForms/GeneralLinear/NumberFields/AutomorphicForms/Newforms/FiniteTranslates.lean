import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.GlobalWhittaker

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction (restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong aJ LevelPartOfTranslateSpan)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces)
open GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint (localMeasureActionLinear localMeasureActionLinear_apply aJ_cv_eq_aJ_aJ aJ_single_eq_mul)

namespace GOne
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k} {L : Loc F v}
variable {n : ℕ} {φ ψ : G k n → ℂ}

theorem self : φ ∈ gen φ := Submodule.subset_span ⟨1, map_one _, by simp⟩

theorem tr (h : ψ ∈ gen φ) {y} (hy : glInfiniteComponent y = 1) : (fun g => ψ (g * y)) ∈ gen φ := by
  refine (Submodule.span_le (p := (gen φ).comap (LinearMap.funLeft ℂ ℂ (· * y)))).2 ?_ h
  rintro _ ⟨z, hz, rfl⟩
  exact Submodule.subset_span ⟨y * z, by simp [hy, hz], funext fun g => by simp [mul_assoc]⟩

theorem le (h : ψ ∈ gen φ) : gen ψ ≤ gen φ := Submodule.span_le.2 (by rintro _ ⟨y, hy, rfl⟩; exact tr h hy)

end GOne
open GOne in
theorem s_gOne (hb : St_base) (hl : St_gLeast) (ho : GlobalOldformsTheorem) (hw : GlobalNewformWhittakerFormula) : St_gOne := by
  intro k _ _ _ m F L 𝔠 h𝔠 (φ : G k (m + 1) → ℂ) hc lv
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  have B := fun v => hb k m F v (L v)
  have := (numberFieldPlaces_residueCard_holds k).2.1
  obtain ⟨U, -, hU⟩ := (B (Classical.arbitrary _)).sub
  obtain ⟨W, hW⟩ := (B (Classical.arbitrary _)).existsWhittakerLinearMap 1
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  obtain ⟨w1, w2⟩ := hw k m F L 𝔠 h𝔠
  have h0 : φ ≠ 0 := hc.1.ne
  have V : ∀ ψ ∈ gen φ, F.V ψ := fun ψ h => (hU ψ).1 <| Submodule.span_le.2 (by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨S, hS, κ, k1, k2, k3, k4⟩ := NewformWhittakerFunction.split y 𝔠.support
    refine (hU _).2 (or_iff_not_imp_left.2 (s_LocalZetaFunction_classClosedUnderSpan k F.f φ _ S hc (Submodule.subset_span ⟨y * κ⁻¹, ⟨by simp [hy, k1], fun v hv => by simp [k4 v hv]⟩, funext fun g => ?_⟩)))
    rw [← NewformWhittakerFunction.right_invariant_of_integral_off_level L B hc lv k1 k2 (fun v hv => k3 v (hS hv)) (g * (y * κ⁻¹)), mul_assoc, inv_mul_cancel_right]) h
  have st : ∀ ψ ∈ gen φ, ∀ v, F.Stable v (gen ψ) := fun ψ h v θ hθ => ⟨V θ (le h hθ), fun x => tr hθ (C.jF v x).1⟩
  have hΔ : glInfiniteComponent (dg fun i => D ^ (m - i.val) : G k (m + 1)) = 1 := QuotientMeasureTorusModulus.infComponent_diagonalGL_of_infPart_eq_one _ fun i => by simp [hD.1]
  have mult : ∀ ψ ∈ gen φ, ∃ b : ℂ, ∀ g, W ψ (jE g * dg fun i => D ^ (m - i.val)) = b * W φ (jE g * dg fun i => D ^ (m - i.val)) := fun ψ h => by
    induction h using Submodule.span_induction with
    | mem ψ h =>
      rw [hW _ (V ψ (Submodule.subset_span h)), hW φ (Or.inr hc)]
      obtain ⟨y, hy, rfl⟩ := h
      simpa only [(s_Rw_St_co1 k _ 1).rt, mul_assoc] using w2 φ D hc lv hD (_ * y) (by rw [map_mul, hΔ, hy, one_mul])
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h h' => exact ⟨h.choose + h'.choose, fun g => by rw [map_add, Pi.add_apply, add_mul, ← h.choose_spec, ← h'.choose_spec]⟩
    | smul c _ _ h => exact ⟨c * h.choose, fun g => by rw [map_smul, Pi.smul_apply, mul_assoc, ← h.choose_spec, smul_eq_mul]⟩
  have sm : ∀ b : ℂ, b • φ ∈ gen φ ∧ Level 𝔠 (b • φ) := fun b => ⟨(gen φ).smul_mem b self, fun v ϖ u κ h h' g => congrArg (b * ·) (lv v ϖ u κ h h' g)⟩
  have line : ∀ ψ ∈ gen φ, Level 𝔠 ψ → ∃ b : ℂ, b • φ = ψ := fun ψ h l => by
    obtain ⟨b, e⟩ := mult ψ h
    have v := V _ ((gen φ).sub_mem (sm b).1 h)
    refine ⟨b, sub_eq_zero.1 (v.resolve_right fun c => ?_)⟩
    obtain ⟨g, hg⟩ := (w1 _ D c (fun v ϖ u κ h h' g => congrArg₂ (· - ·) ((sm b).2 v ϖ u κ h h' g) (l v ϖ u κ h h' g)) hD).1
    exact hg (by rw [← hW _ v]; simp [e])
  refine ⟨fun ψ h n => ?_, fun j => ?_⟩
  · obtain ⟨θ, mθ, θ0, l⟩ := (hl k m F L 𝔠 h𝔠 _ (st ψ h) ((Submodule.ne_bot_iff _).2 ⟨ψ, self, n⟩) 𝔠).2 le_rfl
    obtain ⟨b, rfl⟩ := line θ (le h mθ) l
    exact ((gen ψ).smul_mem_iff (left_ne_zero_of_smul θ0)).1 mθ
  · obtain ⟨ν, -, h⟩ := ho k m F L 𝔠 h𝔠 j
    replace h := h _ (st φ self)
    have e : ∀ b : Fin (count m j) → ℂ, ∑ i, act (ν i) (b i • φ) = ∑ i, b i • act (ν i) φ := fun b => by simp only [LocalHeckeEigenvalue.act_smul]
    have li : LinearIndependent ℂ fun i => act (ν i) φ := Fintype.linearIndependent_iffₛ.2 fun b b' z i =>
      smul_left_injective ℂ h0 (congrFun (h.2.1 (fun i => sm (b i)) (fun i => sm (b' i)) ((e b).trans (z.trans (e b').symm))) i)
    have : {ψ | ψ ∈ gen φ ∧ Level (𝔠 + j) ψ} = Submodule.span ℂ (Set.range fun i => act (ν i) φ) := by
      ext ψ
      rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun hψ => ?_, fun ⟨b, z⟩ => z ▸ e b ▸ h.1 fun i => sm (b i)⟩
      obtain ⟨θ, hθ, rfl⟩ := h.2.2 hψ
      choose b z using fun i => line _ (hθ i).1 (hθ i).2
      exact ⟨b, by rw [← e]; simp only [z]⟩
    rw [Set.finrank, this, Submodule.span_eq, finrank_span_eq_card li, Fintype.card_fin]

end GeneralLinearForms.Newforms

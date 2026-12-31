import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Expansion.Congruence

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Model
open MvPowerSeries Expansion

variable {ι : ℂ ≃+* ℂ_[2]} (H : CoordinatesExist ι)
include H

theorem modelsHaveSeries : ModelsHaveSeries ι := fun g Ω M => Expansion.hasSeries M (H g Ω M.isPeriodMatrix M.good)

theorem coordinatesAreBounded : CoordinatesAreBounded ι := fun g Ω M s => by
  obtain ⟨n, a, t, h⟩ := exists_boundedBy M (H g Ω M.isPeriodMatrix M.good) 3 (by decide) (thetaForm_mem M.isPeriodMatrix s)
  rw [← quotient_pow, pow_one] at h
  exact ⟨_, h⟩

theorem seriesAreCongruent : SeriesAreCongruent ι := fun g g' l _ Ω Ω' M M' γ ψ ψ' hl h h' => by
  obtain ⟨ρ, lt, -, hρ⟩ := IsSmall.uniform fun a => isSmall_of_hasExpansion (H g Ω M.isPeriodMatrix M.good) hl
    (h.pullback _ _ (hasExpansion_parameter l M' a)) (h'.pullback _ _ (hasExpansion_parameter l M' a))
  simp only [subst_X (hasSubst_of_constantCoeff_zero h.constantCoeff_eq),
    subst_X (hasSubst_of_constantCoeff_zero h'.constantCoeff_eq)] at hρ
  exact ⟨ρ, lt, hρ⟩

theorem congruencesRepresent : CongruencesRepresent ι := fun g l _ Ω Ω' M M' γ c hl hc hr hs => by
  have H' := H g Ω' M'.isPeriodMatrix M'.good
  obtain ⟨E⟩ := nonempty_presentation M' H'
  have forms (j) : IsCongruentPullback ι Ω γ c 1 (M.form j) (M'.form j) :=
    ⟨form_mem M j, M.parameters.integral j, by simp only [form_origin], by simpa [form] using hr j⟩
  have partners (i) : ∃ f, IsCongruentPullback ι Ω γ c 1 f (E.w i) := by
    obtain ⟨s', e⟩ := E.isForm i
    obtain ⟨s, bs, h⟩ := hs s' (e ▸ E.integral i)
    exact exists_isCongruentPullback (forms none) (thetaForm_mem M.isPeriodMatrix s) bs (E.integral i) (e ▸ h)
  choose w hw using partners
  refine ⟨constantCoeff_X, boundedBy_X, fun f h => ?_⟩
  rw [subst_self]
  exact hasExpansion_pullback hc (E := E) (w := Sum.elim M.form (w ∘ .inr))
    (Sum.forall.2 ⟨fun j => E.w_inl j ▸ forms j, fun _ => hw _⟩) (H g Ω M.isPeriodMatrix M.good) hl (fun _ => rfl) H'

end MainClauses.AnabelianReciprocity.ProP.Two.Model

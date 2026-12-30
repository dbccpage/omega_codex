import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Prime.Parts
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open Filter Matrix Forms.Siegel.Galois ProP.Motives.Adelic ProP.Count ProP.Count.Prime

variable {g r l l' : ℕ} [Fact l.Prime] [Fact l'.Prime] (κ : ℂ ≃+* ℂ_[l]) (κ' : ℂ ≃+* ℂ_[l'])
  {Ω : Mat g ℂ} (R : Summand Ω r)

theorem compress_eq {ρ} (h : IsAction Ω ρ) (hΩ : IsVarietyOver ∅ Ω) :
    ∀ᶠ σ in numberGalois, compress R (betti κ (ρ σ)) = κ.symm.mapMatrix (R.rep κ σ) := by
  obtain ⟨U, hU, unique⟩ := (facts l hΩ).1
  rw [Prime.algebraicOver_empty] at hU
  filter_upwards [h, hU] with σ h hσ
  rw [Summand.rep, ← ((unique σ hσ).1 _).1 (isTateMatrix l h.1 h.2), ← ofForms_map,
    show betti κ (ρ σ) = _ from (ofForms_map (component κ) _).symm]
  simp only [Summand.block, RingEquiv.mapMatrix_apply, Matrix.map_mul, Matrix.map_map, Function.comp_def,
    RingEquiv.symm_apply_apply]
  rfl

theorem eventually_det_ne_zero (hΩ : IsVarietyOver ∅ Ω) :
    ∀ᶠ σ in numberGalois, (κ.symm.mapMatrix (R.rep κ σ)).det ≠ 0 := by
  have h := (facts l hΩ).2.1
  rw [Prime.algebraicOver_empty] at h
  have : Continuous (R.block κ) := (continuous_const.matrix_mul (continuous_id.matrix_map
    ((continuous_algebraMap ℚ_[l] ℂ_[l]).comp continuous_subtype_val))).matrix_mul continuous_const
  simp only [← RingEquiv.map_det, map_ne_zero]
  refine ((this.matrix_det.tendsto 1).comp h).eventually_ne ?_
  simp [Summand.block, ← Matrix.map_mul, R.proj_mul_incl]

variable (core : MumfordTateTateForms.CoreGen) (hΩ : IsVarietyOver ∅ Ω)
include core hΩ

theorem isFull_of_isFull (full : IsFull numberGalois (R.rep κ)) : IsFull numberGalois (R.rep κ') := by
  obtain ⟨ρ, h⟩ := exists_isAction hΩ
  have := ((h.specialises κ' κ core).map (compress R ∘ₗ ofForms.toLinearMap)
    (compress_eq κ' R h hΩ) (compress_eq κ R h hΩ)).isFull (isFull_map κ.symm full)
  simpa only [← RingEquiv.mapMatrix_symm, RingEquiv.apply_symm_apply] using isFull_map κ' this

theorem isLinked_of_isLinked (R' : Summand Ω r) (τ : ℂ ≃+* ℂ)
    (link : IsLinked numberGalois (R.rep κ) fun σ => R'.rep κ (τ⁻¹ * σ * τ)) :
    IsLinked numberGalois (R.rep κ') fun σ => R'.rep κ' (τ⁻¹ * σ * τ) := by
  obtain ⟨ρ, h⟩ := exists_isAction hΩ
  obtain ⟨Ω', w, hw⟩ := exists_isConjugate τ hΩ.1
  obtain ⟨v, hvw, hwv, hv⟩ := hw.exists_inverse
  let S := compress R' (betti κ v * betti κ' w)
  let T := compress R' (betti κ' v * betti κ w)
  have key (u) : compress R' (betti κ v * betti κ' (w * u * v) * betti κ w) =
      S * compress R' (betti κ' u) * T := by
    rw [← compress_mul R' (.inl (commute_betti κ κ' R' hw hvw)),
      ← compress_mul R' (.inr (commute_betti κ' κ R' hw hvw))]
    simp only [map_mul, mul_assoc]
  have inv : S * T = 1 := by
    simpa only [mul_one, hwv, map_one, ← map_mul, hvw, compress_apply, Matrix.mul_one, R'.proj_mul_incl]
      using (key 1).symm
  have special : Specialises ℂ numberGalois
      (fun σ => (κ.symm.mapMatrix (R.rep κ σ), κ.symm.mapMatrix (R'.rep κ (τ⁻¹ * σ * τ))))
      fun σ => (κ'.symm.mapMatrix (R.rep κ' σ), S * κ'.symm.mapMatrix (R'.rep κ' (τ⁻¹ * σ * τ)) * T) := by
    refine (h.specialises_pair κ κ' core (h.conj hw hv hwv)).map
      ((compress R).prodMap (compress R' ∘ₗ .mulLeftRight ℂ (betti κ v, betti κ w))) ?_ ?_
    · filter_upwards [compress_eq κ R h hΩ,
        (tendsto_conj τ).eventually (compress_eq κ R' h hΩ)] with σ h₁ h₂
      refine Prod.ext h₁ ((congrArg (compress R') ?_).trans h₂)
      change betti κ v * betti κ (w * _ * v) * betti κ w = _
      rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, hvw, one_mul, mul_assoc _ v, hvw, mul_one]
    · filter_upwards [compress_eq κ' R h hΩ,
        (tendsto_conj τ).eventually (compress_eq κ' R' h hΩ)] with σ h₁ h₂
      exact Prod.ext h₁ ((key _).trans (by rw [h₂]))
  have := isLinked_of_conj inv <| special.isLinked ((eventually_det_ne_zero κ R hΩ).and
    ((tendsto_conj τ).eventually (eventually_det_ne_zero κ R' hΩ)))
    ((eventually_det_ne_zero κ' R hΩ).and <| by
      simpa only [det_mul_right_comm S _ T, inv, one_mul] using
        (tendsto_conj τ).eventually (eventually_det_ne_zero κ' R' hΩ)) (isLinked_map κ.symm link)
  simpa only [← RingEquiv.mapMatrix_symm, RingEquiv.apply_symm_apply] using isLinked_map κ' this

end MainClauses.AnabelianReciprocity.ProP.Two.Tate

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FreeProPActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.TranslatedFamily

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open ProPGrothendieck.SurfaceGroupOuterActions.B (openPolydiscSubalgebra polydiscEvalAlgHom polydiscEval₂ mvPowerSeries_C_apply_ite hasSum_polydiscEval gw_of_norm_coeff_le_one continuous_polydiscEval_family norm_polydiscEval_le_one_of_integral)
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Finite σ]
theorem exists_integral_specialisation {X : Fr p} {n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)} (h : IsIntegralFamily₂ ρ)
    {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) : ∃ ρ', IsSpecialisationAt ρ t ρ' ∧ IsIntegralFamily₂ ρ' := by
  have b : ∀ q k l I, ‖ρ q k l I‖ ≤ 1 := fun q k l I => ((h k l I).2 q).1
  let a : X.Q →* Matrix n n (openPolydiscSubalgebra p σ) :=
    { toFun q := .of fun k l => ⟨ρ q k l, gw_of_norm_coeff_le_one (b q k l)⟩
      map_one' := by
        ext k l : 2
        simp only [map_one, Matrix.of_apply, Matrix.one_apply]
        split_ifs <;> rfl
      map_mul' x y := by
        ext k l : 2
        simp [Matrix.mul_apply] }
  let ρ' : X.Q →* Matrix n n (PS p Empty) :=
    (((MvPowerSeries.C (σ := Empty)).comp (polydiscEvalAlgHom t ht).toRingHom).mapMatrix.toMonoidHom).comp a
  have e : ∀ q k l, ρ' q k l 0 = polydiscEval₂ (ρ q k l) t := fun q k l => by
    have : ρ' q k l = MvPowerSeries.C (polydiscEvalAlgHom t ht (a q k l)) := by simp [ρ']
    rw [this, mvPowerSeries_C_apply_ite, if_pos rfl]; rfl
  refine ⟨ρ', ⟨ht, fun q k l => e q k l ▸ hasSum_polydiscEval (gw_of_norm_coeff_le_one (b q k l)) ht⟩, fun k l I => ?_⟩
  obtain rfl : I = 0 := Subsingleton.elim _ _
  simp only [e]
  refine ⟨continuous_polydiscEval_family (fun q => b q k l) (fun I => (h k l I).1) ht, fun q => ⟨(norm_polydiscEval_le_one_of_integral (b q k l) ht).1, ?_⟩⟩
  have o : (1 : Matrix n n (PS p Empty)) k l 0 = (1 : Matrix n n (PS p σ)) k l 0 := by
    simp only [Matrix.one_apply]
    split_ifs
    · classical
      rw [← map_one (MvPowerSeries.C (σ := σ) (R := ℂ_[p])), ← map_one (MvPowerSeries.C (σ := Empty) (R := ℂ_[p])),
        mvPowerSeries_C_apply_ite, mvPowerSeries_C_apply_ite, if_pos rfl, if_pos rfl]
    · rfl
  have : (ρ' q - 1) k l 0 = (polydiscEval₂ (ρ q k l) t - ρ q k l 0) + (ρ q - 1) k l 0 := by
    show ρ' q k l 0 - (1 : Matrix n n (PS p Empty)) k l 0 = _ + (ρ q k l 0 - (1 : Matrix n n (PS p σ)) k l 0)
    rw [e, o]; ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (norm_polydiscEval_le_one_of_integral (b q k l) ht).2 ((h k l 0).2 q).2)
end ProPGrothendieck.SurfaceGroupOuterActions.K

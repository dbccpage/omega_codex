import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.RationalLineDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LimitsOfSolutions

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q}
def gwI : ℂ_[p]⟦X⟧ →+* PolynomialPowerSeries ℂ_[p]⟦X⟧ := (C : _ →+* (Polynomial ℂ_[p]⟦X⟧)⟦X⟧).comp Polynomial.C
theorem cf_constantEmbedding (f : ℂ_[p]⟦X⟧) (i n j) : cf i n j (gwI f) = if n = 0 ∧ j = 0 then coeff i f else 0 := by
  by_cases a : n = 0 <;> by_cases b : j = 0 <;> simp [cf, gwI, coeff_C, Polynomial.coeff_C, a, b]
omit [TopologicalSpace Q] in
theorem lw_zero₂ (d : MulAut Q →₀ ℂ_[p]) : lw d (0 : Q → ℂ_[p]) = 0 := Finset.sum_eq_zero fun k _ => funext fun y => mul_eq_zero_of_right _ (Tendsto.limUnder_eq (by simpa using tendsto_const_nhds))
omit [TopologicalSpace Q] in
theorem Ac_constantEmbedding {L : (Q → ℂ_[p]) → Q → ℂ_[p]} (z : L 0 = 0) {c c' : U → ℂ_[p]⟦X⟧} (h : ∀ i (y : U), coeff i (c' y) = L (lec c i) y) : ActsOnCoefficients L (gwI ∘ c) (gwI ∘ c') := fun i n j y => by
  simp only [Function.comp_def, cf_constantEmbedding]
  split_ifs
  · exact h i y
  · rw [show Function.extend Subtype.val (fun _ : U => (0 : ℂ_[p])) 0 = 0 from Function.extend_const _ _, z]; rfl
variable {x : Q → ℂ_[p]} {t : U →* ℂ_[p]} {Ψ : U →* ℂ_[p]⟦X⟧} (h : ∀ y, Ψ y = t y • rescale (x y) (exp ℂ_[p]))
include h
omit [TopologicalSpace Q] in
theorem rationalLine_expansion_at_zero (y) : PlaneCharacter x 0 t y = gwI (Ψ y) := PowerSeries.ext fun j => Polynomial.ext fun n => PowerSeries.ext fun i => (cf_Ex_eq t y i n j).trans (.trans (by
  rw [h, coeff_smul_rescale_exp]
  by_cases a : n = 0 <;> by_cases b : j = 0 <;> simp [a, b, Polynomial.coeff_one, mul_div_assoc]) (cf_constantEmbedding _ i n j).symm)
theorem constantEmbedding_comp_mem_Zq {c} (m : c ∈ ContinuousTwistedCocycles Ψ) : gwI ∘ c ∈ PlaneCocycles (PlaneCharacter x 0 t) := Submodule.subset_span ⟨fun i n j => by
  simp only [Function.comp_def, cf_constantEmbedding]
  exact .if_const _ ((WithPiTopology.continuous_coeff _ i).comp (continuous_and_cocycle_of_mem_Zc₂ m).1) continuous_const, fun y z => by simp only [Function.comp, (continuous_and_cocycle_of_mem_Zc₂ m).2, map_add, map_mul, rationalLine_expansion_at_zero h]⟩
omit h
theorem genericWeightsOnRationalLine_holds : GWn := fun p _ Q _ _ U θ d x ⟨m, H⟩ => ⟨m, fun t a b Ψ h c z i y o => by
  have z0 : ∀ j, ad θ d 0 1 j 0 = 0 := fun j => by
    induction j with
    | zero => exact lw_zero₂ d
    | succ j ih => rw [ad, Function.iterate_succ_apply', ← ad]; simp [br, ih, lw_zero₂]
  have := X_pow_dvd_iff.1 (H t a b 0 ⟨0, by simp⟩ (fun i => ⟨continuous_const, by simp, by simp⟩) _ (constantEmbedding_comp_mem_Zq h z) _ (Ac_constantEmbedding (c' := fun y => mk fun i => ad θ d 0 1 (m + 1) (lec c i) y) (z0 _) fun i y => coeff_mk _ _) y o) 0 one_pos
  simpa [gwI] using congrArg (coeff i <| ·.coeff 0) this⟩
theorem genericTransferOnRationalLine_holds : GTr := fun p _ Q _ _ U d x t Ψ h b m F k => ⟨_, constantEmbedding_comp_mem_Zq h m, gwI F, fun y => by simp [cf_constantEmbedding], by
  convert Ac_constantEmbedding (lw_zero₂ d) k using 1; exact funext fun y => by simp [rationalLine_expansion_at_zero h]⟩
end ProPGrothendieck.SO.F

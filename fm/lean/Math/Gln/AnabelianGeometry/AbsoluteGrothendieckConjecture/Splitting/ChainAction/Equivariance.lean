import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainAction.Substitution

namespace AbsoluteGrothendieck.WeightTowerSplitting.Real
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ}

variable {M : Matrix (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (padicIntMvPowerSeries p h)}
  {e : MulAut W} {c : ℤ_[p]}

theorem re_b_eqv (hP : ProP p F) (hW : IsOpen (W : Set F)) (hS : Sys p W g s) (hC : Chr p W ab ψ) (he : Continuous e)
    (hK : re_K s ψ e M) (hc : IsUnit c) (hO : ProPSurfaceGroupDuality.Over p s (e ∘ s) c (Equiv.refl (Fin 0)) (fun _ => c) Fin.elim0)
    (S : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h) (h2 : ∀ v, S (ψ v) = ψ (e v)) (h3 : ∀ f, S (inv p h f) = inv p h (S f))
    (N : Subgroup F) (v w : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h) (hv : (al p s ab ψ N).d v = 0)
    (hw : (al p s ab ψ N).d w = 0) :
    ProPSurfaceGroupDuality.bf (ψ ∘ s) (fun j => (M *ᵥ fun r => S (v r)) (eG g j)) (fun j => inv p h ((M *ᵥ fun r => S (w r)) (eG g j))) =
      MvPowerSeries.C c * S (ProPSurfaceGroupDuality.bf (ψ ∘ s) (fun j => v (eG g j)) fun j => inv p h (w (eG g j))) := by
  have hv' := (re_d N hC v).symm.trans hv
  have hw' : ProPSurfaceGroupDuality.bd (ψ ∘ s) ⬝ᵥ (fun j => w (eG g j)) = 0 := (re_d N hC w).symm.trans hw
  have := re_nat hP hW hS he hK hc hO ((ProPSurfaceGroupDuality.coefficientProperties_holds p).2 h).1 (θ := RingHom.id _) continuous_id re_inv_cont
    (TorsionPointWeights.continuous_groupRing_character hC) (fun _ => rfl) (fun v => (character_inv_coe_eq_inv hC v).trans (ChainComplexLemmas.inversionAlgHom_apply _).symm) S h2 v
    (fun r => inv p h (w r)) hv' (by rw [re_inv_dot hC fun j => w (eG g j), hw', ChainComplexLemmas.ap_inv_zero])
  rw [MvPowerSeries.smul_eq_C_mul] at this
  rw [← this]
  congr 1
  funext j
  simp only [mulVec, dotProduct, Matrix.map_apply, h3]
  simp only [← ChainComplexLemmas.inversionAlgHom_apply, map_sum, map_mul]
  rfl

def re_chi (ψ : W →* (padicIntMvPowerSeries p h)ˣ) {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : W →* ℂ_[p]ˣ :=
  (Units.map (ChainComplexLemmas.torsionEvalHom hζ).toMonoidHom).comp ψ

theorem re_chi_inv (hC : Chr p W ab ψ) {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (v : W) :
    (((re_chi ψ hζ v)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) = ChainComplexLemmas.torsionEvalHom (ChainComplexLemmas.ap_tor_inv hζ) (ψ v) := by
  rw [ChainComplexLemmas.torsionEvalHom_apply, ← ChainComplexLemmas.ap_ev_inv hζ, ← character_inv_coe_eq_inv hC, ← ChainComplexLemmas.torsionEvalHom_apply hζ]
  rfl

theorem eval_formMatrix_eq_form_at_character (hS : Sys p W g s) {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ)
    (v w : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p]) :
    w ⬝ᵥ ((Matrix.reindex (eG g) (eG g) (ProPSurfaceGroupDuality.ChainToCochainMatrix (ψ ∘ s))).map (ev p ζ) *ᵥ v) =
      ProPSurfaceGroupDuality.bf (re_chi ψ hζ ∘ s) (fun j => v (eG g j)) fun j => w (eG g j) := by
  have hrel : ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ s) = 1 := by rw [surfaceRelator_comp_monoidHom, (TorsionPointWeights.pres_of_sys hS).1, map_one]
  have hB := (ProPSurfaceGroupDuality.leafBaseOverGaussField_holds.1 _ _ (ChainComplexLemmas.torsionEvalHom hζ) g 0 (ψ ∘ s) (re_chi ψ hζ ∘ s) hrel fun j => rfl).2.2
  simp only [ProPSurfaceGroupDuality.bf, hB, dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
    ChainComplexLemmas.torsionEvalHom_apply]
  rw [← (eG g).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← (eG g).sum_comp]
  simp

theorem eval_formMatrix_equivariant (hP : ProP p F) (hW : IsOpen (W : Set F)) (hS : Sys p W g s) (hC : Chr p W ab ψ)
    (he : Continuous e) (hK : re_K s ψ e M) (hc : IsUnit c)
    (hO : ProPSurfaceGroupDuality.Over p s (e ∘ s) c (Equiv.refl (Fin 0)) (fun _ => c) Fin.elim0) {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ)
    (h2 : ∀ v, ev p ζ (ψ v) = ev p ζ (ψ (e v))) (v w : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p])
    (hv : (fun r => ev p ζ (th p (ab (s ((eG g).symm r))) - 1)) ⬝ᵥ v = 0)
    (hw : (fun r => ev p ζ⁻¹ (th p (ab (s ((eG g).symm r))) - 1)) ⬝ᵥ w = 0) :
    (M.map (ev p ζ⁻¹) *ᵥ w) ⬝ᵥ ((Matrix.reindex (eG g) (eG g) (ProPSurfaceGroupDuality.ChainToCochainMatrix (ψ ∘ s))).map (ev p ζ) *ᵥ
        (M.map (ev p ζ) *ᵥ v)) =
      GaussFieldAbelConverse.zc p c * (w ⬝ᵥ ((Matrix.reindex (eG g) (eG g) (ProPSurfaceGroupDuality.ChainToCochainMatrix (ψ ∘ s))).map (ev p ζ) *ᵥ v)) := by
  letI := TorsionPointWeights.padicIntAlgebraCp p
  have hζ' := ChainComplexLemmas.ap_tor_inv hζ
  have e1 : ⇑(ChainComplexLemmas.torsionEvalHom hζ) = ev p ζ := funext (ChainComplexLemmas.torsionEvalHom_apply hζ)
  have e2 : ⇑(ChainComplexLemmas.torsionEvalHom hζ') = ev p ζ⁻¹ := funext (ChainComplexLemmas.torsionEvalHom_apply hζ')
  have := re_nat hP hW hS he hK hc hO (TorsionPointWeights.isCoef_padicComplex p) (re_ev_cont hζ) (re_ev_cont hζ') (χ := re_chi ψ hζ)
    ((re_ev_cont hζ).comp (TorsionPointWeights.continuous_groupRing_character hC)) (fun _ => rfl) (re_chi_inv hC hζ) (RingHom.id _)
    (fun v => by show ChainComplexLemmas.torsionEvalHom hζ _ = ChainComplexLemmas.torsionEvalHom hζ _; rw [e1]; exact h2 v) v w
    (by
      rw [← hv, dotProduct, dotProduct, ← (eG g).sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Equiv.symm_apply_apply, ← e1, map_sub, map_one, ← hC.2.2]
      rfl)
    (by
      rw [← hw, dotProduct, dotProduct, ← (eG g).sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Equiv.symm_apply_apply, ← e2, map_sub, map_one, ← hC.2.2, ← re_chi_inv hC hζ]
      rfl)
  rw [eval_formMatrix_eq_form_at_character hS hζ, eval_formMatrix_eq_form_at_character hS hζ]
  rw [e1, e2, Algebra.smul_def] at this
  exact this

end
end AbsoluteGrothendieck.WeightTowerSplitting.Real

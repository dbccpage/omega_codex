import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainAction.FoxCrossedHomValues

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

def re_K (s : ProPSurfaceGroupDuality.Gen g 0 → W) (ψ : W →* (padicIntMvPowerSeries p h)ˣ) (e : W → W)
    (M : Matrix (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (padicIntMvPowerSeries p h)) : Prop :=
  ∀ (R' : Type) [CommRing R'] [TopologicalSpace R'] [T2Space R'] [IsTopologicalRing R'] (θ : padicIntMvPowerSeries p h →+* R'),
    Continuous θ → ∀ χ : W →* R'ˣ, (∀ v, (χ v : R') = θ (ψ v)) → ∀ φ : W → R', ProPSurfaceGroupDuality.IsCoc χ φ →
    ∀ r, φ (e (s ((eG g).symm r))) = ∑ l, φ (s ((eG g).symm l)) * θ (M l r)

variable {M : Matrix (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (padicIntMvPowerSeries p h)}

theorem re_K_sum {e : W → W} (hK : re_K s ψ e M) {R' : Type} [CommRing R'] [TopologicalSpace R'] [T2Space R']
    [IsTopologicalRing R'] {θ : padicIntMvPowerSeries p h →+* R'} (hθ : Continuous θ) {χ : W →* R'ˣ}
    (hχ : ∀ v, (χ v : R') = θ (ψ v)) {φ : W → R'} (hφ : ProPSurfaceGroupDuality.IsCoc χ φ)
    (x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → R') :
    ∑ r, φ (e (s ((eG g).symm r))) * x r = ∑ l, φ (s ((eG g).symm l)) * (M.map θ *ᵥ x) l := by
  simp only [hK R' θ hθ χ hχ φ hφ, mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem re_push {e : W → W} (hK : re_K s ψ e M) {R' : Type} [CommRing R'] [TopologicalSpace R'] [T2Space R']
    [IsTopologicalRing R'] {θ : padicIntMvPowerSeries p h →+* R'} (hθ : Continuous θ) {χ : W →* R'ˣ}
    (hχ : ∀ v, (χ v : R') = θ (ψ v)) (x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → R') :
    ProPSurfaceGroupDuality.Push χ (e ∘ s) (fun j => x (eG g j)) s fun j => (M.map θ *ᵥ x) (eG g j) := by
  intro φ hφ
  have := re_K_sum hK hθ hχ hφ x
  rw [← (eG g).sum_comp, ← (eG g).sum_comp] at this
  simpa [dotProduct] using this

theorem re_nat (hP : ProP p F) (hW : IsOpen (W : Set F)) (hS : Sys p W g s) {e : MulAut W} (he : Continuous e)
    (hK : re_K s ψ e M) {c : ℤ_[p]} (hc : IsUnit c)
    (hO : ProPSurfaceGroupDuality.Over p s (e ∘ s) c (Equiv.refl (Fin 0)) (fun _ => c) Fin.elim0)
    {R' : Type} [CommRing R'] [Algebra ℤ_[p] R'] [UniformSpace R'] (hR : ProPSurfaceGroupDuality.IsCoef p R')
    {θ θ' : padicIntMvPowerSeries p h →+* R'} (hθ : Continuous θ) (hθ' : Continuous θ') {χ : W →* R'ˣ}
    (hχc : Continuous fun v => (χ v : R')) (hχ : ∀ v, (χ v : R') = θ (ψ v))
    (hχ' : ∀ v, ((χ v)⁻¹ : R'ˣ) = θ' (ψ v)) (τ : R' →+* R') (hτ : ∀ v, τ (χ v) = χ (e v))
    (v w : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → R') (hv : ProPSurfaceGroupDuality.bd (χ ∘ s) ⬝ᵥ (fun j => v (eG g j)) = 0)
    (hw : ProPSurfaceGroupDuality.bd (χ ∘ s)⁻¹ ⬝ᵥ (fun j => w (eG g j)) = 0) :
    ProPSurfaceGroupDuality.bf (χ ∘ s) (fun j => (M.map θ *ᵥ fun r => τ (v r)) (eG g j))
      (fun j => (M.map θ' *ᵥ fun r => τ (w r)) (eG g j)) =
      c • τ (ProPSurfaceGroupDuality.bf (χ ∘ s) (fun j => v (eG g j)) fun j => w (eG g j)) := by
  have : CompactSpace W := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen W hW).isCompact
  have := hR.2.1
  have := hR.2.2.2.2.1
  have hrel : ProPSurfaceGroupDuality.surfaceRelator₄ (χ ∘ s) = 1 := by rw [surfaceRelator_comp_monoidHom, (TorsionPointWeights.pres_of_sys hS).1, map_one]
  exact ((ProPSurfaceGroupDuality.surfaceDuality_naturality p W g 0 s e c (Equiv.refl _) Fin.elim0 (TorsionPointWeights.proP_of_isOpen_subgroup₂ hP hW) (TorsionPointWeights.pres_of_sys hS) he hc hO R' hR χ
    hχc R' τ (χ ∘ s) hrel (fun j => hτ _) _ _ hv hw).2 _ _ (re_push hK hθ hχ fun r => τ (v r))
    (re_push (χ := χ⁻¹) hK hθ' hχ' fun r => τ (w r))).2

theorem isChainOf_map_automorphism {e : MulAut W} (he : Continuous e) (hK : re_K s ψ e M) (S S' : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h)
    (hS' : Continuous S') (h1 : ∀ f, S (S' f) = f) (h2 : ∀ v, S' (ψ (e v)) = ψ v) {y : W}
    {k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h} (hk : IsChainOf₂ p s ψ y k) :
    IsChainOf₂ p s ψ (e y) (M *ᵥ fun r => S (k r)) := by
  intro φ hφ
  have e1 := congrArg S (hk (fun v => S' (φ (e v))) ⟨hS'.comp (hφ.1.comp he), fun v w => by
    simp only [map_mul, hφ.2, map_add, h2]⟩)
  simp only [h1, map_sum, map_mul] at e1
  rw [e1]
  exact re_K_sum hK (θ := RingHom.id _) continuous_id (fun _ => rfl) hφ _

theorem re_d_map (hC : Chr p W ab ψ) {e : W → W} (hK : re_K s ψ e M) (S : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h)
    (h2 : ∀ v, S (ψ v) = ψ (e v)) (x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h) :
    L0.dZ p (fun r => ab (s ((eG g).symm r))) (M *ᵥ fun r => S (x r)) =
      S (L0.dZ p (fun r => ab (s ((eG g).symm r))) x) := by
  have := re_K_sum hK (θ := RingHom.id _) continuous_id (fun _ => rfl) (re_cob hC) fun r => S (x r)
  simp only [L0.dZ, map_sum, map_mul, map_sub, map_one, ← hC.2.2, h2, mul_comm (S _), mul_comm ((M *ᵥ _) _)]
  exact this.symm

end
end AbsoluteGrothendieck.WeightTowerSplitting.Real

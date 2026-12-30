import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Statement

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section

theorem sh_cor {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (W W' : Subgroup F) (hW' : IsOpen (W' : Set F)) (hle : W' ≤ W)
    (hN : ∀ w ∈ W, ∀ y ∈ W', w * y * w⁻¹ ∈ W')
    (m : ℕ) (t : Fin m → F) (ht : ∀ q, t q ∈ W) (hu : ∀ w ∈ W, ∃! q : Fin m, (t q)⁻¹ * w ∈ W')
    (ψ : W →* Rˣ) (γ : F → R) (hc : ContinuousOn γ W')
    (hγ : ∀ (v w : F) (hv : v ∈ W'), w ∈ W' → γ (v * w) = γ v + (ψ ⟨v, hle hv⟩ : R) * γ w) :
    ∃ C : W → R, ProPSurfaceGroupDuality.IsCoc ψ C ∧
      ∀ w : W, (w : F) ∈ W' → C w = ∑ q : Fin m, (ψ ⟨t q, ht q⟩ : R) * γ ((t q)⁻¹ * w * t q) := by
  classical
  have ex : ∀ (w : W) (q : Fin m), ∃ r : Fin m, (t q)⁻¹ * w * t r ∈ W' := fun w q => by
    obtain ⟨r, hr, -⟩ := hu ((w : F)⁻¹ * t q) (W.mul_mem (W.inv_mem w.2) (ht q))
    exact ⟨r, by simpa [mul_assoc] using W'.inv_mem hr⟩
  choose r hr using ex
  have uq : ∀ (w : W) (q a : Fin m), (t q)⁻¹ * w * t a ∈ W' → r w q = a := fun w q a h =>
    (hu ((w : F)⁻¹ * t q) (W.mul_mem (W.inv_mem w.2) (ht q))).unique
      (by simpa [mul_assoc] using W'.inv_mem (hr w q)) (by simpa [mul_assoc] using W'.inv_mem h)
  have inj : ∀ w : W, Function.Injective (r w) := fun w q q' h => by
    have h1 := hr w q
    have h2 := hr w q'
    rw [← h] at h2
    exact (hu (w * t (r w q)) (W.mul_mem w.2 (ht _))).unique (by simpa [mul_assoc] using h1)
      (by simpa [mul_assoc] using h2)
  refine ⟨fun w => ∑ q : Fin m, (ψ ⟨t q, ht q⟩ : R) * γ ((t q)⁻¹ * w * t (r w q)), ⟨?_, fun v w => ?_⟩, fun w hw => ?_⟩
  · refine continuous_finsetSum _ fun q _ => continuous_const.mul ?_
    have lc : IsLocallyConstant fun w : W => r w q := by
      rw [IsLocallyConstant.iff_exists_open]
      intro w
      exact ⟨(fun v : W => (t q)⁻¹ * v * t (r w q)) ⁻¹' W', hW'.preimage (by fun_prop), hr w q,
        fun v hv => uq v q _ hv⟩
    exact hc.comp_continuous ((continuous_const.mul continuous_subtype_val).mul (lc.comp t).continuous) fun w => hr w q
  · have e : ∀ q, r (v * w) q = r w (r v q) := fun q => uq _ _ _ (by
      have := W'.mul_mem (hr v q) (hr w (r v q))
      simpa [mul_assoc] using this)
    beta_reduce
    rw [← Equiv.sum_comp (Equiv.ofBijective (r v) (Finite.injective_iff_bijective.1 (inj v)))
      fun q : Fin m => (ψ ⟨t q, ht q⟩ : R) * γ ((t q)⁻¹ * w * t (r w q)), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e1 : (t q)⁻¹ * ((v * w : W) : F) * t (r w (r v q)) =
        ((t q)⁻¹ * v * t (r v q)) * ((t (r v q))⁻¹ * w * t (r w (r v q))) := by
      rw [Subgroup.coe_mul]; group
    have e2 : (⟨t q, ht q⟩ : W) * ⟨(t q)⁻¹ * v * t (r v q), hle (hr v q)⟩ = v * ⟨t (r v q), ht _⟩ :=
      Subtype.ext (by simp [mul_assoc])
    have e3 := congrArg (fun x : W => (ψ x : R)) e2
    simp only [map_mul, Units.val_mul] at e3
    rw [e, e1, hγ _ _ (hr v q) (hr w _), Equiv.ofBijective_apply, mul_add, ← mul_assoc, e3, mul_assoc (ψ v : R)]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [uq w q q (by simpa using hN _ (W.inv_mem (ht q)) _ hw)]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

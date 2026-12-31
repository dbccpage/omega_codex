import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.RestrictionWeightCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.WeightsOfRestrictions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.AdaptedBasis

namespace AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas Matrix
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor lin)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open AbsoluteGrothendieck.L0 (chi)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {ζ : Fin h → ℂ_[p]}
variable {N : Subgroup F} {χ : W →* ℂ_[p]ˣ} {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {act : OpenInertiaAction p h}
variable {M : Subgroup F}

theorem exists_weight_basis_isotypic_forms (D : FloorTorsionPointCharacter N s ab ψ ζ χ) (hG : SenOperatorClosedSurface.GalHypS p H0 F ρ) (hP : Pair p ρ W act ab)
    (hMW : M ≤ W) (hMo : IsOpen (M : Set F)) {HN : Subgroup (padicInertiaSubgroup p)} (hNo : IsOpen (HN : Set (padicInertiaSubgroup p)))
    (hNK : actionPreservesSubgroup p ρ HN N) :
    ∃ (m : ℕ) (f : Fin m → M → ℂ_[p]) (k : Fin m → ℤ) (I : Finset (Fin m)), (∀ i, f i ∈ HomsOfWeight₂ p ρ M (k i)) ∧
      LinearIndependent ℂ_[p] f ∧ Submodule.span ℂ_[p] (Set.range f) = isotypicFormsAsFunctions M W χ ∧
      ∀ f', f' ∈ Submodule.span ℂ_[p] (f '' I) ↔ f' ∈ isotypicFormsAsFunctions M W χ ∧ ∀ u : M, (u : F) ∈ N → f' u = 0 := by
  have hA := hG.2.2.2.2.1
  obtain ⟨Hz, hzo, hzG, hz⟩ := exists_open_subgroup_fixing_ev hA hP D.tor
  obtain ⟨HK, hKo, hK0, hK, hsp⟩ := hG.2.2.2.2.2 M hMo
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M) := SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd ρ hG M hMo
  have hac : ∀ σ (hσ : σ ∈ HK) (y : M), ((acW p ρ M σ y : M) : F) = ρ ⟨σ, hK0 hσ⟩ y := fun σ hσ y => by
    rw [acW, dif_pos ⟨hK0 hσ, (hK ⟨σ, hK0 hσ⟩ hσ y).2 y.2⟩]
  let E' : Submodule ℂ_[p] (M → ℂ_[p]) :=
    { carrier := {f | ∀ u : M, (u : F) ∈ N → f u = 0}
      add_mem' := fun ha hb u hu => by rw [Pi.add_apply, ha u hu, hb u hu, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c f ha u hu => by rw [Pi.smul_apply, ha u hu, smul_zero] }
  have hs : ∀ σ ∈ HK ⊓ Hz ⊓ HN, ∀ f ∈ isotypicFormsAsFunctions M W χ, (fun y : M => σ⁻¹ • f (acW p ρ M σ y)) ∈ isotypicFormsAsFunctions M W χ := by
    intro σ hσ f hf
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_isotypicFormsAsFunctions.1 hf
    refine mem_isotypicFormsAsFunctions.2 ⟨⟨?_, fun u v => ?_⟩, fun v x y hxy => ?_⟩
    · refine (galoisExtendCompletion_continuous ((σ⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)).comp (h1.comp ?_)
      rw [Topology.IsInducing.subtypeVal.continuous_iff]
      have e : Subtype.val ∘ acW p ρ M σ = fun y : M => ρ ⟨σ, hK0 hσ.1.1⟩ y := funext (hac σ hσ.1.1)
      exact (congrArg Continuous e).mpr (hA.comp (continuous_const.prodMk continuous_subtype_val))
    · beta_reduce
      rw [show acW p ρ M σ (u * v) = acW p ρ M σ u * acW p ρ M σ v from Subtype.ext (by
        simp only [hac σ hσ.1.1, Subgroup.coe_mul, map_mul]), h2, CleanQuotientHodgeTate.cl_smul_add]
    · have hv : ρ ⟨σ, hK0 hσ.1.1⟩ v ∈ W := (hP.2.1 _ (hzG hσ.1.2) v).2 v.2
      rw [h3 ⟨_, hv⟩ (acW p ρ M σ x) (acW p ρ M σ y) (by simp only [hac σ hσ.1.1, hxy, map_mul, map_inv]),
        CleanQuotientHodgeTate.cl_smul_mul, D.chi, D.chi, D.chr.2.2, D.chr.2.2,
        (OpenGroupFoxCalculus.coordinatesExist_holds₃ p H0 F ρ hA W h act ab hP).1 ⟨σ, hK0 hσ.1.1⟩ (hzG hσ.1.2) v v.2, (hz σ hσ.1.2 _).1,
        (hz σ⁻¹ (Hz.inv_mem hσ.1.2) _).2]
  obtain ⟨m, f, k, I, h1, h2, h3, h4⟩ := exists_weight_basis_adapted_to_stable_subspace M (acW p ρ M) (HK ⊓ Hz ⊓ HN) (isotypicFormsAsFunctions M W χ) (isotypicFormsAsFunctions M W χ ⊓ E')
    (by unfold isotypicFormsAsFunctions; infer_instance) (fun f hf => by
      obtain ⟨n, c, φ, k, h1, h2⟩ := hsp f (mem_isotypicFormsAsFunctions.1 hf).1
      have e : f = ∑ i, c i • φ i := by rw [h2]; funext u; simp [Finset.sum_apply]
      rw [e]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k i, trivial, fun σ hσ y => ?_⟩)
      have := (h1 i).2 ⟨σ, hK0 hσ.1.1⟩ hσ.1.1 y ((hK ⟨σ, hK0 hσ.1.1⟩ hσ.1.1 y).2 y.2)
      rw [show acW p ρ M σ y = ⟨_, (hK ⟨σ, hK0 hσ.1.1⟩ hσ.1.1 y).2 y.2⟩ from Subtype.ext (hac σ hσ.1.1 y)]
      exact this) inf_le_left hs (fun σ hσ f hf => ⟨hs σ hσ f hf.1, fun u hu => by
      show σ⁻¹ • f (acW p ρ M σ u) = 0
      rw [hf.2 _ (by rw [hac σ hσ.1.1]; exact (hNK ⟨σ, hK0 hσ.1.1⟩ hσ.2 u).2 hu)]
      exact map_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ⁻¹)⟩)
  refine ⟨m, f, k, I, fun i => ⟨HK ⊓ Hz ⊓ HN, (hKo.inter hzo).inter hNo, fun σ hσ => hK0 hσ.1.1,
    (mem_isotypicFormsAsFunctions.1 (h3 ▸ Submodule.subset_span ⟨i, rfl⟩ : f i ∈ isotypicFormsAsFunctions M W χ)).1, fun σ hσ u hu => ?_⟩, h2, h3,
    fun f' => by rw [h4]; rfl⟩
  have := h1 i σ hσ u
  rwa [show acW p ρ M σ u = ⟨_, hu⟩ from Subtype.ext (hac σ hσ.1.1 u)] at this

end
end AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights

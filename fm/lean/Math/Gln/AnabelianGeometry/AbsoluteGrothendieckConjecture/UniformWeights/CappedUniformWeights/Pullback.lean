import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.EigenBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement

namespace AbsoluteGrothendieck.UniformWeights.CapU
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F E : Type} [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E]

def continuousHomPullback (π : F →* E) (hπ : Continuous π) (M : Subgroup E) (N : Subgroup F)
    (hN : ∀ u : F, u ∈ N ↔ π u ∈ M) : ContinuousPadicComplexHoms p M →ₗ[ℂ_[p]] ContinuousPadicComplexHoms p N where
  toFun φ := ⟨fun u => (φ : M → ℂ_[p]) ⟨π u, (hN u).1 u.2⟩,
    ⟨φ.2.1.comp ((hπ.comp continuous_subtype_val).subtype_mk _), fun u v => by
      have e : (⟨π ((u * v : N) : F), (hN _).1 (u * v).2⟩ : M) =
          ⟨π u, (hN u).1 u.2⟩ * ⟨π v, (hN v).1 v.2⟩ := Subtype.ext (map_mul π _ _)
      exact (congrArg (φ : M → ℂ_[p]) e).trans (φ.2.2 _ _)⟩⟩
  map_add' φ ψ := Subtype.ext rfl
  map_smul' r φ := Subtype.ext rfl

variable {π : F →* E} {hπ : Continuous π} {M : Subgroup E} {N : Subgroup F}
  {hN : ∀ u : F, u ∈ N ↔ π u ∈ M}

theorem continuousHomPullback_apply (φ : ContinuousPadicComplexHoms p M) (u : N) :
    ((continuousHomPullback p π hπ M N hN φ : ContinuousPadicComplexHoms p N) : N → ℂ_[p]) u = (φ : M → ℂ_[p]) ⟨π u, (hN u).1 u.2⟩ :=
  rfl

theorem continuousHomPullback_injective (hs : Function.Surjective π) : Function.Injective (continuousHomPullback p π hπ M N hN) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  apply Subtype.ext
  funext u'
  obtain ⟨u, hu⟩ := hs u'
  have huN : u ∈ N := (hN u).2 (hu ▸ u'.2)
  have h1 := congrArg (fun f : ContinuousPadicComplexHoms p N => (f : N → ℂ_[p]) ⟨u, huN⟩) hφ
  have e : u' = ⟨π u, (hN u).1 huN⟩ := Subtype.ext hu.symm
  show (φ : M → ℂ_[p]) u' = 0
  rw [e]
  exact h1.trans rfl

theorem iota_c (hMn : M.Normal) (hNn : N.Normal) (d : E) (d' : F) (hd : π d' = d)
    (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (c' : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hc : CSpecC p M d c)
    (hc' : CSpecC p N d' c') (φ : ContinuousPadicComplexHoms p M) :
    continuousHomPullback p π hπ M N hN (c φ) = c' (continuousHomPullback p π hπ M N hN φ) := by
  apply Subtype.ext
  funext u
  show (c φ : M → ℂ_[p]) ⟨π u, (hN u).1 u.2⟩ = (c' (continuousHomPullback p π hπ M N hN φ) : N → ℂ_[p]) u
  rw [hc φ ⟨π u, (hN u).1 u.2⟩ ⟨d * π u * d⁻¹, hMn.conj_mem _ ((hN u).1 u.2) d⟩ rfl,
    hc' (continuousHomPullback p π hπ M N hN φ) u ⟨d' * u * d'⁻¹, hNn.conj_mem _ u.2 d'⟩ rfl, continuousHomPullback_apply]
  exact congrArg (φ : M → ℂ_[p]) (Subtype.ext (by subst hd; simp [map_mul, map_inv]))

variable {H0 : Subgroup (padicInertiaSubgroup p)}

theorem iota_Th {ρ : H0 →* MulAut F} {ρ' : H0 →* MulAut E} (hG1 : openSubgroupHomologyHodgeTate p H0 E ρ')
    (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z)) (hMo : IsOpen (M : Set E))
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M)] (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M))
    (ThF : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hTh : ThSpec p ρ' M Th) (hThF : ThSpec p ρ N ThF)
    (φ : ContinuousPadicComplexHoms p M) : continuousHomPullback p π hπ M N hN (Th φ) = ThF (continuousHomPullback p π hπ M N hN φ) := by
  obtain ⟨H, ι', _, bs, w, hH, hHH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_basis ρ' hG1 M hMo
  have hKN : actionPreservesSubgroup p ρ H N := by
    intro σ hσ u
    rw [hN, hN, he]
    exact hK σ hσ (π u)
  have key : ∀ i, (continuousHomPullback p π hπ M N hN) (Th (bs i)) = ThF (continuousHomPullback p π hπ M N hN (bs i)) := by
    intro i
    rw [hTh H (w i) (bs i) hH hHH0 hK (hw i), map_smul]
    refine (hThF H (w i) _ hH hHH0 hKN ⟨(continuousHomPullback p π hπ M N hN (bs i)).2, ?_⟩).symm
    intro σ hσ u h
    have h0 : ρ' σ (π u) ∈ M := by rw [← he]; exact (hN _).1 h
    have h1 := (hw i).2 σ hσ ⟨π u, (hN u).1 u.2⟩ h0
    have e : (⟨π (ρ σ (u : F)), (hN _).1 h⟩ : M) = ⟨ρ' σ (π u), h0⟩ := Subtype.ext (he σ u)
    exact (congrArg (bs i : M → ℂ_[p]) e).trans h1
  have hlin : (continuousHomPullback p π hπ M N hN) ∘ₗ Th = ThF ∘ₗ (continuousHomPullback p π hπ M N hN) := bs.ext key
  exact LinearMap.congr_fun hlin φ

end
end
end AbsoluteGrothendieck.UniformWeights.CapU

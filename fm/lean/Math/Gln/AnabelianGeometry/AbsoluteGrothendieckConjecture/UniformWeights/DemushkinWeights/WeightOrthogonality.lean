import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.GenusStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightDuality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.WeightZero

namespace AbsoluteGrothendieck.UniformWeights.DemushkinWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem span_orth {M : Type*} [AddCommGroup M] [Module ℂ_[p] M] (B : M →ₗ[ℂ_[p]] M →ₗ[ℂ_[p]] ℂ_[p])
    {S T : Set M} (h : ∀ x ∈ S, ∀ y ∈ T, B x y = 0) :
    ∀ x ∈ Submodule.span ℂ_[p] S, ∀ y ∈ Submodule.span ℂ_[p] T, B x y = 0 := by
  intro x hx y hy
  have h1 : ∀ x ∈ S, Submodule.span ℂ_[p] T ≤ LinearMap.ker (B x) := fun x hx =>
    Submodule.span_le.2 fun y hy => by rw [SetLike.mem_coe, LinearMap.mem_ker]; exact h x hx y hy
  have h2 : Submodule.span ℂ_[p] S ≤ LinearMap.ker (B.flip y) :=
    Submodule.span_le.2 fun x hx' => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
      exact h1 x hx' hy
  have := h2 hx
  rwa [LinearMap.mem_ker, LinearMap.flip_apply] at this

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

def homsOfWeight (ρ : H0 →* MulAut F) (V : Subgroup F) (k : ℤ) : Set (ContinuousPadicComplexHoms p V) :=
  {φ | ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V ∧
    isCyclotomicEigenHom p ρ V H k (φ : V → ℂ_[p])}

theorem eig_mono {ρ : H0 →* MulAut F} {V : Subgroup F} {H H' : Subgroup (padicInertiaSubgroup p)} {k : ℤ}
    {φ : V → ℂ_[p]} (h : isCyclotomicEigenHom p ρ V H k φ) (hle : H' ≤ H) : isCyclotomicEigenHom p ρ V H' k φ :=
  ⟨h.1, fun σ hσ => h.2 σ (hle hσ)⟩

theorem keeps_subgroup_of_le {ρ : H0 →* MulAut F} {V : Subgroup F} {H H' : Subgroup (padicInertiaSubgroup p)}
    (h : actionPreservesSubgroup p ρ H V) (hle : H' ≤ H) : actionPreservesSubgroup p ρ H' V :=
  fun σ hσ => h σ (hle hσ)

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_sen_eigenspace_eq_span_homsOfWeight {ρ : H0 →* MulAut F} (hG : GalHypS p H0 F ρ) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ Th, ThSpec p ρ V Th ∧ ∀ k : ℤ,
      Module.End.eigenspace Th (k : ℂ_[p]) = Submodule.span ℂ_[p] (homsOfWeight ρ V k) := by
  classical
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd ρ hG V hV
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_basis ρ hG.2.2.2.2.2 V hV
  have hspec := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_spec (diffQuotientLimitZero_of_ne_two hG.1) ρ V bs w H hH hHH0 hK hw
  refine ⟨_, hspec, fun k => le_antisymm ?_ ?_⟩
  · intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    have h1 : AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_Th bs w v =
        bs.equivFun.symm (fun i => bs.equivFun v i * ((w i : ℤ) : ℂ_[p])) := by
      rw [Module.Basis.equivFun_symm_apply, AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_Th, Module.Basis.constr_apply_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    have h2 := congrArg bs.equivFun (h1.symm.trans hv)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul] at h2
    have hc : ∀ i, bs.equivFun v i * ((w i : ℤ) : ℂ_[p]) = (k : ℂ_[p]) * bs.equivFun v i :=
      fun i => by simpa using congrFun h2 i
    rw [← bs.sum_equivFun v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : w i = k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨H, hH, hHH0, hK, hi ▸ hw i⟩)
    · have hne : ((w i : ℤ) : ℂ_[p]) - (k : ℂ_[p]) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast hi
      have h0 : bs.equivFun v i = 0 := by
        have : bs.equivFun v i * (((w i : ℤ) : ℂ_[p]) - (k : ℂ_[p])) = 0 := by
          rw [mul_sub, hc i]; ring
        exact (mul_eq_zero.1 this).resolve_right hne
      rw [h0, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro φ ⟨H', hH', hH'H0, hK', hE⟩
    exact Module.End.mem_eigenspace_iff.2 (hspec H' k φ hH' hH'H0 hK' hE)

theorem finrank_span_homsOfWeight {ρ : H0 →* MulAut F} (hG : GalHypS p H0 F ρ) {s : ℤ → ℕ} (hU : SenWeightsSurfaceGroups.Unif p ρ s)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) (k : ℤ) :
    Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (homsOfWeight ρ V k)) =
      V.index * s k + ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)) := by
  obtain ⟨Th, hTh, he⟩ := exists_sen_eigenspace_eq_span_homsOfWeight hG V hV
  have := AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.weight_multiplicity_of_open_subgroup p hG hU V hV Th hTh k
  rw [mult, he k] at this
  exact this

theorem form_eq_zero_of_weight_add_ne_one {ρ : H0 →* MulAut F} (hp : p ≠ 2) {V : Subgroup F} (hV : IsOpen (V : Set F))
    {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b) (hrel : AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.formScaledByCyclotomic p ρ V a b)
    {k k' : ℤ} (hk : k + k' ≠ 1) :
    ∀ x ∈ Submodule.span ℂ_[p] (homsOfWeight ρ V k), ∀ y ∈ Submodule.span ℂ_[p] (homsOfWeight ρ V k'),
      AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionBilinCp p a b x y = 0 := by
  obtain ⟨H, hHo, hHH0, hHK, hrel'⟩ := hrel
  refine span_orth _ ?_
  rintro φ ⟨H1, hH1, -, -, hE1⟩ ψ ⟨H2, hH2, -, -, hE2⟩
  rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionBilinCp_apply]
  have hH12 : IsOpen ((H1 ⊓ H2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH1.inter hH2
  exact AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_eigOrth p (diffQuotientLimitZero_of_ne_two hp) ρ hV hS hHo hHH0 hHK hrel' hH12
    (eig_mono hE1 inf_le_left) (eig_mono hE2 inf_le_right) hk

end
end
end AbsoluteGrothendieck.UniformWeights.DemushkinWeights

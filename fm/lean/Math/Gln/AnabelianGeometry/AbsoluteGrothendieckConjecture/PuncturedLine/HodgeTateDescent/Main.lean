import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.EigenvectorApproximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.ContinuousHomomorphisms

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorFreeProP

variable {p : ℕ} [Fact p.Prime]

theorem hodgeTate_descent_single_weight {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F)
    (hAct : AbsoluteGrothendieck.PuncturedLineInertia.Act1 p ρ1 ρ) (hfg : ∃ S : Finset F, (Subgroup.closure (S : Set F)).topologicalClosure = ⊤)
    (V : Subgroup F) (hVo : IsOpen (V : Set F)) [CompactSpace V]
    (H : Subgroup (padicInertiaSubgroup p)) (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (k : ℤ) (ψ : V → ℂ_[p])
    (hψ : isCyclotomicEigenHom p ρ V H k ψ) :
    ψ ∈ Submodule.span ℂ_[p]
      {ψ : V → ℂ_[p] | isContinuousHomToCp p V ψ ∧ ∃ (k : ℤ) (H : Subgroup (padicAbsGaloisGroup p)), IsOpen (H : Set (padicAbsGaloisGroup p)) ∧
        ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ H → ∀ u : V, ∃ hu : ρ1 σ (u : F) ∈ V,
          ψ ⟨ρ1 σ (u : F), hu⟩ = chi p σ ^ k * (σ : padicAbsGaloisGroup p) • ψ u} := by
  set T := {ψ : V → ℂ_[p] | isContinuousHomToCp p V ψ ∧ ∃ (k : ℤ) (H : Subgroup (padicAbsGaloisGroup p)), IsOpen (H : Set (padicAbsGaloisGroup p)) ∧
        ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ H → ∀ u : V, ∃ hu : ρ1 σ (u : F) ∈ V,
          ψ ⟨ρ1 σ (u : F), hu⟩ = chi p σ ^ k * (σ : padicAbsGaloisGroup p) • ψ u} with hTdef
  haveI : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := finiteDimensional_continuousHom_of_isOpen hfg V hVo
  let L : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] C(V, ℂ_[p]) :=
    { toFun := fun f => ⟨f, f.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Sp : Submodule ℂ_[p] (ContinuousPadicComplexHoms p V) := (Submodule.span ℂ_[p] T).comap (ContinuousPadicComplexHoms p V).subtype
  let S' := Sp.map L
  haveI : FiniteDimensional ℂ_[p] S' := Module.Finite.map Sp L
  have hS'c : IsClosed (S' : Set C(V, ℂ_[p])) := S'.closed_of_finiteDimensional
  let ψh : ContinuousPadicComplexHoms p V := ⟨ψ, hψ.1⟩
  suffices h : L ψh ∈ S' by
    obtain ⟨y, hy, hyL⟩ := h
    have : y = ψh := by
      apply Subtype.ext; funext u; exact DFunLike.congr_fun hyL u
    rw [this] at hy; exact hy
  rw [← SetLike.mem_coe, ← hS'c.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨φ', hφP, ⟨H', hH'o, hH'⟩, hd⟩ := exists_open_subgroup_eigenvector_norm_sub_le₂ ρ1 ρ hAct V hVo H hHo k ψ hψ (ε / 2) (by positivity)
  refine ⟨φ', ⟨⟨φ', φ'.continuous, hφP⟩, Submodule.subset_span ⟨⟨φ'.continuous, hφP⟩, k, H', hH'o, hH'⟩, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt hd (half_lt_self hε)

theorem puncturedLineGroup_langFixedVectorBasis : AbsoluteGrothendieck.PuncturedLineInertia.LangStatement p := by
  intro G1 H0 F _ _ _ _ _ _ ρ1 ρ hAct hfg hG1 V hVo φ hφ
  haveI : CompactSpace V := compact_of_open V hVo
  obtain ⟨H, hHo, -, -, hdec⟩ := hG1 V hVo
  obtain ⟨n, c, ψ, k, hψ, rfl⟩ := hdec φ hφ
  have e : (fun u => ∑ i, c i * ψ i u) = ∑ i, c i • ψ i := by
    ext u; simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (hodgeTate_descent_single_weight ρ1 ρ hAct hfg V hVo H hHo (k i) (ψ i) (hψ i))

end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.InertiaExtension.TwistedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Statement

namespace AbsoluteGrothendieck.UniformWeights.InertiaExtension₂
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent

variable {p : ℕ} [Fact p.Prime] {G1 : Type} [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1]
  [CompactSpace G1] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

theorem exists_open_subgroup_eigenvector_norm_sub_le (j : G1 →* padicAbsGaloisGroup p) (hj : Continuous j) (ρ1 : G1 →* MulAut F)
    (hcont : Continuous fun q : G1 × F => ρ1 q.1 q.2) (V : Subgroup F) (hVo : IsOpen (V : Set F))
    [CompactSpace V] (O : Subgroup G1) (hOo : IsOpen (O : Set G1)) (k : ℤ) (ψ : V → ℂ_[p])
    (hψ : isContinuousHomToCp p V ψ) (hE : ∀ σ ∈ O, σ ∈ subgroupPreservingElements ρ1 V → j σ ∈ padicInertiaSubgroup p → ∀ (u : V) (hu : ρ1 σ (u : F) ∈ V),
      ψ ⟨ρ1 σ (u : F), hu⟩ = chi p (j σ) ^ k * j σ • ψ u) (η : ℝ) (hη : 0 < η) :
    ∃ φ : C(V, ℂ_[p]), φ ∈ continuousHomSubmodule₄ V ∧ (∃ H' : Subgroup G1, IsOpen (H' : Set G1) ∧
      ∀ σ ∈ H', ∀ u : V, ∃ hu : ρ1 σ (u : F) ∈ V, φ ⟨ρ1 σ (u : F), hu⟩ = chi p (j σ) ^ k * j σ • φ u) ∧
      ‖φ - ⟨ψ, hψ.1⟩‖ ≤ η := by
  let K2 : Subgroup G1 := subgroupPreservingElements ρ1 V ⊓ O
  have hK2 : continuousSubgroupPreservingAction j ρ1 V K2 := ⟨hcont, hj, fun σ hσ => hσ.1⟩
  have hK2o : IsOpen (K2 : Set G1) := (isOpen_subgroupPreservingElements ρ1 hcont V hVo).inter hOo
  haveI : CompactSpace K2 := compact_of_open K2 hK2o
  let A2 := tateTwistedSemilinearAction hK2 k
  let ψc : C(V, ℂ_[p]) := ⟨ψ, hψ.1⟩
  let B := almostFixingSubgroup A2 ψc η hη.le
  have hBo : IsOpen (B : Set K2) := isOpen_almostFixingSubgroup A2 ψc η hη
  haveI : CompactSpace B := compact_of_open B hBo
  let jB : B →* padicAbsGaloisGroup p := j.comp (K2.subtype.comp B.subtype)
  have hjB : Continuous jB := hj.comp (continuous_subtype_val.comp continuous_subtype_val)
  let AB := semilinearIsometricActionComap A2 B.subtype continuous_subtype_val
  have hT : hasTraceOneAveragingElements AB ((padicInertiaSubgroup p).comap jB) := hasTraceOneAveragingElements_comap_inertia jB hjB AB fun σ c => rfl
  have hI : ((padicInertiaSubgroup p).comap jB).Normal := padicInertiaSubgroup_normal.comap jB
  have hψI : ∀ i ∈ (padicInertiaSubgroup p).comap jB, AB.a i ψc = ψc := by
    intro i hi
    let σ : G1 := ((i : K2) : G1)
    ext u
    show chi p (j σ) ^ k * (j σ • ψ (inverseActionOnSubgroup₂ hK2 (i : K2) u)) = ψ u
    have h0 : ρ1 σ (inverseActionOnSubgroup₂ hK2 (i : K2) u : F) = u := by
      show ρ1 σ (ρ1 σ⁻¹ (u : F)) = u
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rw [← hE σ (i : K2).2.2 (i : K2).2.1 hi _ (by rw [h0]; exact u.2)]
    congr 1
    exact Subtype.ext h0
  obtain ⟨φ, hφP, hφfix, hφd⟩ := exists_fixed_norm_sub_le_of_almost_fixed AB (padicInertiaSubgroup p |>.comap jB) hI hT (continuousHomSubmodule₄ V) (isClosed_continuousHomSubmodule V)
    (fun σ x hx => tateTwistedFunctionAction_mem hK2 k _ x hx) ψc hψ.2 hψI η hη (fun σ => σ.2)
  refine ⟨φ, hφP, ⟨B.map K2.subtype, ?_, ?_⟩, hφd⟩
  · rw [Subgroup.coe_map]
    exact hK2o.isOpenMap_subtype_val _ hBo
  · intro σ hσ u
    obtain ⟨y, hyB, rfl⟩ := Subgroup.mem_map.mp hσ
    have hu : ρ1 (y : G1) (u : F) ∈ V := (hK2.keep _ y.2 u).mpr u.2
    refine ⟨hu, ?_⟩
    have h := DFunLike.congr_fun (hφfix ⟨y, hyB⟩) ⟨ρ1 (y : G1) (u : F), hu⟩
    refine h.symm.trans ?_
    show chi p (j (y : G1)) ^ k * (j (y : G1) • φ (inverseActionOnSubgroup₂ hK2 y _)) = chi p (j (y : G1)) ^ k * (j (y : G1) • φ u)
    congr 3
    apply Subtype.ext
    show ρ1 (y : G1)⁻¹ (ρ1 (y : G1) (u : F)) = u
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

theorem inertia_eigenvector_mem_span (j : G1 →* padicAbsGaloisGroup p) (hj : Continuous j) (ρ1 : G1 →* MulAut F)
    (hcont : Continuous fun q : G1 × F => ρ1 q.1 q.2) (V : Subgroup F) (hVo : IsOpen (V : Set F))
    (hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V)) (O : Subgroup G1) (hOo : IsOpen (O : Set G1)) (k : ℤ)
    (ψ : V → ℂ_[p]) (hψ : isContinuousHomToCp p V ψ)
    (hE : ∀ σ ∈ O, σ ∈ subgroupPreservingElements ρ1 V → j σ ∈ padicInertiaSubgroup p → ∀ (u : V) (hu : ρ1 σ (u : F) ∈ V),
      ψ ⟨ρ1 σ (u : F), hu⟩ = chi p (j σ) ^ k * j σ • ψ u) (T : Set (V → ℂ_[p]))
    (hT : ∀ φ, isContinuousHomToCp p V φ → (∃ H' : Subgroup G1, IsOpen (H' : Set G1) ∧ ∀ σ ∈ H', ∀ u : V,
      ∃ hu : ρ1 σ (u : F) ∈ V, φ ⟨ρ1 σ (u : F), hu⟩ = chi p (j σ) ^ k * j σ • φ u) → φ ∈ T) :
    ψ ∈ Submodule.span ℂ_[p] T := by
  haveI : CompactSpace V := compact_of_open V hVo
  let L : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] C(V, ℂ_[p]) :=
    { toFun := fun f => ⟨f, f.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Sp : Submodule ℂ_[p] (ContinuousPadicComplexHoms p V) := (Submodule.span ℂ_[p] T).comap (ContinuousPadicComplexHoms p V).subtype
  let S' := Sp.map L
  haveI : FiniteDimensional ℂ_[p] S' := Module.Finite.map Sp L
  have hS'c : IsClosed (S' : Set C(V, ℂ_[p])) := S'.closed_of_finiteDimensional
  let ψh : ContinuousPadicComplexHoms p V := ⟨ψ, hψ⟩
  suffices h : L ψh ∈ S' by
    obtain ⟨y, hy, hyL⟩ := h
    have : y = ψh := by
      apply Subtype.ext; funext u; exact DFunLike.congr_fun hyL u
    rw [this] at hy; exact hy
  rw [← SetLike.mem_coe, ← hS'c.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨φ', hφP, hH', hd⟩ := exists_open_subgroup_eigenvector_norm_sub_le j hj ρ1 hcont V hVo O hOo k ψ hψ hE (ε / 2) (by positivity)
  refine ⟨φ', ⟨⟨φ', φ'.continuous, hφP⟩, Submodule.subset_span (hT _ ⟨φ'.continuous, hφP⟩ hH'), rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt hd (half_lt_self hε)

end
end AbsoluteGrothendieck.UniformWeights.InertiaExtension₂

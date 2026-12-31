import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.EigenvectorSubgroups

namespace AbsoluteGrothendieck.UniformWeights.InertiaExtension₂
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent

variable {p : ℕ} [Fact p.Prime] {G1 : Type} [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1]
  {F : Type} [Group F] [TopologicalSpace F]

def subgroupPreservingElements (ρ1 : G1 →* MulAut F) (V : Subgroup F) : Subgroup G1 where
  carrier := {σ | ∀ u, ρ1 σ u ∈ V ↔ u ∈ V}
  mul_mem' := by
    intro a b ha hb u
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, MulAut.mul_apply, ha, hb]
  one_mem' := by intro u; simp
  inv_mem' := by
    intro a ha u
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [← ha (ρ1 a⁻¹ u), map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply]

theorem isOpen_subgroupPreservingElements [CompactSpace F] [IsTopologicalGroup F] (ρ1 : G1 →* MulAut F)
    (hcont : Continuous fun q : G1 × F => ρ1 q.1 q.2) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    IsOpen (subgroupPreservingElements ρ1 V : Set G1) := by
  have hVc : IsCompact (V : Set F) := (Subgroup.isClosed_of_isOpen V hV).isCompact
  let R : C(G1 × F, F) := ⟨fun q => ρ1 q.1 q.2, hcont⟩
  have hW1 : IsOpen {σ : G1 | Set.MapsTo (ρ1 σ) V V} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hVc hV).preimage R.curry.continuous
  have hW2 : IsOpen {σ : G1 | Set.MapsTo (ρ1 σ⁻¹) V V} := hW1.preimage continuous_inv
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    ((hW1.inter hW2).mem_nhds ⟨fun u hu => by simpa using hu, fun u hu => by simpa using hu⟩) ?_)
  rintro σ ⟨h1, h2⟩ u
  refine ⟨fun h => ?_, fun h => h1 h⟩
  have := h2 h
  simpa [map_inv] using this

structure continuousSubgroupPreservingAction (j : G1 →* padicAbsGaloisGroup p) (ρ1 : G1 →* MulAut F) (V : Subgroup F) (K : Subgroup G1) : Prop where
  cont : Continuous fun q : G1 × F => ρ1 q.1 q.2
  jc : Continuous j
  keep : ∀ σ ∈ K, ∀ u, ρ1 σ u ∈ V ↔ u ∈ V

variable {j : G1 →* padicAbsGaloisGroup p} {ρ1 : G1 →* MulAut F} {V : Subgroup F} {K : Subgroup G1} (hK : continuousSubgroupPreservingAction j ρ1 V K)

def inverseActionOnSubgroup₂ (σ : K) (u : V) : V := ⟨ρ1 ((σ : G1)⁻¹) u, (hK.keep _ (K.inv_mem σ.2) u).mpr u.2⟩

theorem continuous_inverseActionOnSubgroup₂ : Continuous fun q : K × V => inverseActionOnSubgroup₂ hK q.1 q.2 := by
  have h : Continuous fun q : K × V => ρ1 ((q.1 : G1)⁻¹) (q.2 : F) :=
    hK.cont.comp ((continuous_subtype_val.comp continuous_fst).inv.prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact h.subtype_mk _

theorem inverseActionOnSubgroup_mul₂ (σ τ : K) (u : V) : inverseActionOnSubgroup₂ hK (σ * τ) u = inverseActionOnSubgroup₂ hK τ (inverseActionOnSubgroup₂ hK σ u) := by
  apply Subtype.ext
  simp [inverseActionOnSubgroup₂, mul_inv_rev, map_mul, MulAut.mul_apply]

theorem inverseActionOnSubgroup_one₂ (u : V) : inverseActionOnSubgroup₂ hK 1 u = u := by
  apply Subtype.ext; simp [inverseActionOnSubgroup₂]

theorem inverseActionOnSubgroup_map_mul₂ (σ : K) (u v : V) : inverseActionOnSubgroup₂ hK σ (u * v) = inverseActionOnSubgroup₂ hK σ u * inverseActionOnSubgroup₂ hK σ v := by
  apply Subtype.ext; simp [inverseActionOnSubgroup₂]

variable [CompactSpace V] (k : ℤ)

def tateTwistedFunctionAction (σ : K) (f : C(V, ℂ_[p])) : C(V, ℂ_[p]) :=
  ⟨fun u => chi p (j (σ : G1)) ^ k * ((j (σ : G1)) • f (inverseActionOnSubgroup₂ hK σ u)),
    continuous_const.mul ((continuous_const_smul _).comp
      (f.continuous.comp ((continuous_inverseActionOnSubgroup₂ hK).comp (continuous_const.prodMk continuous_id))))⟩

theorem tateTwistedFunctionAction_apply (σ : K) (f : C(V, ℂ_[p])) (u : V) :
    tateTwistedFunctionAction hK k σ f u = chi p (j (σ : G1)) ^ k * ((j (σ : G1)) • f (inverseActionOnSubgroup₂ hK σ u)) := rfl

theorem tateTwistedFunctionAction_mul (σ τ : K) (f : C(V, ℂ_[p])) : tateTwistedFunctionAction hK k (σ * τ) f = tateTwistedFunctionAction hK k σ (tateTwistedFunctionAction hK k τ f) := by
  ext u
  simp only [tateTwistedFunctionAction_apply, inverseActionOnSubgroup_mul₂, Subgroup.coe_mul, map_mul, padicComplex_chi_mul, mul_zpow, padicGalois_smul_mul, padicGalois_smul_chi_zpow,
    padicGalois_mul_smul₂]
  ring

theorem tateTwistedFunctionAction_one (f : C(V, ℂ_[p])) : tateTwistedFunctionAction hK k 1 f = f := by
  ext u
  simp only [tateTwistedFunctionAction_apply, inverseActionOnSubgroup_one₂, OneMemClass.coe_one, map_one, padicComplex_chi_one, one_zpow, one_mul, padicGalois_one_smul]

theorem norm_tateTwistedFunctionAction_le (σ : K) (f : C(V, ℂ_[p])) : ‖tateTwistedFunctionAction hK k σ f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun u => by
    rw [tateTwistedFunctionAction_apply, norm_mul, chi_zpow_norm, one_mul, norm_padicAbsGalois_smul]
    exact f.norm_coe_le_norm _

theorem continuous_tateTwistedFunctionAction (f : C(V, ℂ_[p])) : Continuous fun σ : K => tateTwistedFunctionAction hK k σ f := by
  let Fu : C(K × V, ℂ_[p]) :=
    ⟨fun q => chi p (j (q.1 : G1)) ^ k * ((j (q.1 : G1)) • f (inverseActionOnSubgroup₂ hK q.1 q.2)),
      ((continuous_chi_zpow k).comp (hK.jc.comp (continuous_subtype_val.comp continuous_fst))).mul
        ((hK.jc.comp (continuous_subtype_val.comp continuous_fst)).smul
          (f.continuous.comp (continuous_inverseActionOnSubgroup₂ hK)))⟩
  have : (fun σ : K => tateTwistedFunctionAction hK k σ f) = fun σ => Fu.curry σ := by
    funext σ; ext u; rfl
  rw [this]
  exact Fu.curry.continuous

def tateTwistedSemilinearAction : semilinearIsometricAction ℂ_[p] C(V, ℂ_[p]) K where
  g σ c := (j (σ : G1)) • c
  a σ f := tateTwistedFunctionAction hK k σ f
  g_mul σ τ c := by simp only [Subgroup.coe_mul, map_mul]; exact padicGalois_mul_smul₂ _ _ _
  a_mul σ τ f := tateTwistedFunctionAction_mul hK k σ τ f
  g_norm σ c := norm_padicAbsGalois_smul _ c
  a_add σ f g := by ext u; simp only [tateTwistedFunctionAction_apply, ContinuousMap.add_apply, padicGalois_smul_add, mul_add]
  a_smul σ c f := by
    ext u; simp only [tateTwistedFunctionAction_apply, ContinuousMap.smul_apply, smul_eq_mul, padicGalois_smul_mul]; ring
  a_norm σ f := le_antisymm (norm_tateTwistedFunctionAction_le hK k σ f) (by
    have h := norm_tateTwistedFunctionAction_le hK k σ⁻¹ (tateTwistedFunctionAction hK k σ f)
    rwa [← tateTwistedFunctionAction_mul, inv_mul_cancel, tateTwistedFunctionAction_one] at h)
  cont f := continuous_tateTwistedFunctionAction hK k f

theorem tateTwistedFunctionAction_mem (σ : K) (f : C(V, ℂ_[p])) (hf : f ∈ continuousHomSubmodule₄ V) : tateTwistedFunctionAction hK k σ f ∈ continuousHomSubmodule₄ V := by
  intro u v
  simp only [tateTwistedFunctionAction_apply, inverseActionOnSubgroup_map_mul₂, hf _ _, padicGalois_smul_add]; ring

end
end AbsoluteGrothendieck.UniformWeights.InertiaExtension₂

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem additive_padicComplex_conj_eq (U : Subgroup F) (φ : U → ℂ_[p]) (h : ∀ u v : U, φ (u * v) = φ u + φ v)
    (a b : U) : φ (a * b * a⁻¹) = φ b := by
  have h1 : φ 1 = 0 := by
    have := h 1 1
    rw [mul_one] at this
    linear_combination -this
  have h2 := h a a⁻¹
  rw [mul_inv_cancel, h1] at h2
  rw [h (a * b) a⁻¹, h a b]
  linear_combination -h2

theorem isHom_apply_conj_of_mem (V : Subgroup F) (lam : F → ℤ_[p]) (h : IsHom p V lam) {a b : F}
    (ha : a ∈ V) (hb : b ∈ V) : lam (a * b * a⁻¹) = lam b := by
  have h1 : lam 1 = 0 := by
    have := h.2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    linear_combination -this
  have h2 := h.2 a ha a⁻¹ (V.inv_mem ha)
  rw [mul_inv_cancel, h1] at h2
  rw [h.2 (a * b) (V.mul_mem ha hb) a⁻¹ (V.inv_mem ha), h.2 a ha b hb]
  linear_combination -h2
end

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

theorem crossedHom_cocycle_apply_one (ρ : H0 →* MulAut F) (k : H0 → F)
    (hcoc : ∀ σ τ, k (σ * τ) = k σ * ρ σ (k τ)) : k 1 = 1 := by
  have h := hcoc 1 1
  rw [mul_one, map_one, MulAut.one_apply] at h
  calc k 1 = (k 1)⁻¹ * (k 1 * k 1) := by group
    _ = 1 := by rw [← h, inv_mul_cancel]

def actionAndCocycleTrivialModSubgroup (ρ : H0 →* MulAut F) (k : H0 → F) (hcoc : ∀ σ τ, k (σ * τ) = k σ * ρ σ (k τ))
    (V : Subgroup F) : Subgroup H0 where
  carrier := {σ | (∀ z, z⁻¹ * ρ σ z ∈ V) ∧ k σ ∈ V}
  one_mem' := by
    refine ⟨fun z => ?_, ?_⟩
    · rw [map_one, MulAut.one_apply, inv_mul_cancel]; exact V.one_mem
    · rw [crossedHom_cocycle_apply_one p ρ k hcoc]; exact V.one_mem
  mul_mem' := by
    rintro σ τ ⟨h1σ, h2σ⟩ ⟨h1τ, h2τ⟩
    refine ⟨fun z => ?_, ?_⟩
    · have hz : z⁻¹ * (ρ (σ * τ)) z = (z⁻¹ * ρ τ z) * ((ρ τ z)⁻¹ * ρ σ (ρ τ z)) := by
        rw [map_mul, MulAut.mul_apply]; group
      rw [hz]; exact V.mul_mem (h1τ z) (h1σ (ρ τ z))
    · rw [hcoc]
      have : ρ σ (k τ) = k τ * ((k τ)⁻¹ * ρ σ (k τ)) := by group
      rw [this]
      exact V.mul_mem h2σ (V.mul_mem h2τ (h1σ _))
  inv_mem' := by
    rintro σ ⟨h1, h2⟩
    have hw : ∀ y, ρ σ (ρ σ⁻¹ y) = y := fun y => by
      rw [map_inv]; exact MulAut.apply_inv_self F (ρ σ) y
    refine ⟨fun z => ?_, ?_⟩
    · have h := V.inv_mem (h1 (ρ σ⁻¹ z))
      rwa [hw, mul_inv_rev, inv_inv] at h
    · have hc := hcoc σ σ⁻¹
      rw [mul_inv_cancel, crossedHom_cocycle_apply_one p ρ k hcoc] at hc
      have hr : ρ σ (k σ⁻¹) = (k σ)⁻¹ := by
        have e : ρ σ (k σ⁻¹) = (k σ)⁻¹ * (k σ * ρ σ (k σ⁻¹)) := by group
        rw [e, ← hc, mul_one]
      have : k σ⁻¹ = ρ σ (k σ⁻¹) * ((k σ⁻¹)⁻¹ * ρ σ (k σ⁻¹))⁻¹ := by group
      rw [this]
      exact V.mul_mem (hr ▸ V.inv_mem h2) (V.inv_mem (h1 _))

def cocycleCongruenceInertia (ρ : H0 →* MulAut F) (k : H0 → F) (hcoc : ∀ σ τ, k (σ * τ) = k σ * ρ σ (k τ))
    (V : Subgroup F) : Subgroup (padicInertiaSubgroup p) :=
  (actionAndCocycleTrivialModSubgroup p ρ k hcoc V).map H0.subtype

theorem cocycleCongruenceInertia_mem (ρ : H0 →* MulAut F) (k : H0 → F)
    (hcoc : ∀ σ τ, k (σ * τ) = k σ * ρ σ (k τ)) (V : Subgroup F) (σ : H0)
    (hσ : (σ : padicInertiaSubgroup p) ∈ cocycleCongruenceInertia p ρ k hcoc V) : (∀ z, z⁻¹ * ρ σ z ∈ V) ∧ k σ ∈ V := by
  obtain ⟨σ0, h0, he⟩ := Subgroup.mem_map.mp hσ
  have : σ0 = σ := Subtype.ext he
  subst this
  exact h0

theorem cocycleCongruenceInertia_le (ρ : H0 →* MulAut F) (k : H0 → F)
    (hcoc : ∀ σ τ, k (σ * τ) = k σ * ρ σ (k τ)) (V : Subgroup F) :
    cocycleCongruenceInertia p ρ k hcoc V ≤ H0 := by
  rintro _ ⟨σ0, -, rfl⟩; exact σ0.2

theorem cocycleCongruenceInertia_open [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ)
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (k : H0 → F) (hkc : Continuous k)
    (hcoc : ∀ σ τ, k (σ * τ) = k σ * ρ σ (k τ)) (V : Subgroup F) (hVo : IsOpen (V : Set F)) :
    IsOpen (cocycleCongruenceInertia p ρ k hcoc V : Set (padicInertiaSubgroup p)) := by
  obtain ⟨U, hUo, hU1, hU⟩ := grp_loc_triv p ρ hA V hVo
  set W : Set H0 := U ∩ k ⁻¹' (V : Set F)
  have hWo : IsOpen W := hUo.inter (hVo.preimage hkc)
  have hW1 : (1 : H0) ∈ W := ⟨hU1, by
    show k 1 ∈ V
    rw [crossedHom_cocycle_apply_one p ρ k hcoc]; exact V.one_mem⟩
  have hsub : (Subtype.val : H0 → padicInertiaSubgroup p) '' W ⊆ (cocycleCongruenceInertia p ρ k hcoc V : Set (padicInertiaSubgroup p)) := by
    rintro _ ⟨σ, ⟨hσU, hσk⟩, rfl⟩
    exact ⟨σ, ⟨hU σ hσU, hσk⟩, rfl⟩
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_nhds_iff.2 ⟨_, hsub,
    hH0.isOpenMap_subtype_val W hWo, ⟨1, hW1, rfl⟩⟩)

theorem eigenHom_of_actions_conj (ρ ρ' : H0 →* MulAut F) (k : H0 → F) (U : Subgroup F)
    (H H' : Subgroup (padicInertiaSubgroup p)) (hHH : H' ≤ H) (hk : ∀ σ f, ρ' σ f = k σ * ρ σ f * (k σ)⁻¹)
    (hin : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H' → k σ ∈ U)
    (hkeep : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H' → ∀ u ∈ U, ρ σ u ∈ U) (kk : ℤ) (ψ : U → ℂ_[p])
    (h : isCyclotomicEigenHom p ρ U H kk ψ) : isCyclotomicEigenHom p ρ' U H' kk ψ := by
  refine ⟨h.1, fun σ hσ u hu' => ?_⟩
  have hu : ρ σ (u : F) ∈ U := hkeep σ hσ u u.2
  have e : (⟨ρ' σ (u : F), hu'⟩ : U) =
      ⟨k σ, hin σ hσ⟩ * ⟨ρ σ (u : F), hu⟩ * (⟨k σ, hin σ hσ⟩ : U)⁻¹ :=
    Subtype.ext (by simp [hk])
  rw [e, additive_padicComplex_conj_eq p U ψ h.1.2, h.2 σ (hHH hσ) u hu]
end

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (ρ ρ' : H0 →* MulAut F) (k : H0 → F) (hk : ∀ σ f, ρ' σ f = k σ * ρ σ f * (k σ)⁻¹)
  (hcoc : ∀ σ τ, k (σ * τ) = k σ * ρ σ (k τ)) (hkc : Continuous k) (hA : isJointlyContinuousAction p H0 F ρ)
  (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)))
include hk hcoc hkc hA hH0

theorem act_mem_iff_of_mem_cocycleCongruenceInertia (V : Subgroup F) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ cocycleCongruenceInertia p ρ k hcoc V)
    (u : F) : ρ' σ u ∈ V ↔ u ∈ V := by
  obtain ⟨h1, h2⟩ := cocycleCongruenceInertia_mem p ρ k hcoc V σ hσ
  have hr : ρ σ u ∈ V ↔ u ∈ V := by
    constructor
    · intro h
      have : u = ρ σ u * (u⁻¹ * ρ σ u)⁻¹ := by group
      rw [this]; exact V.mul_mem h (V.inv_mem (h1 u))
    · intro h
      have : ρ σ u = u * (u⁻¹ * ρ σ u) := by group
      rw [this]; exact V.mul_mem h (h1 u)
  rw [hk, ← hr]
  constructor
  · intro h
    have : ρ σ u = (k σ)⁻¹ * (k σ * ρ σ u * (k σ)⁻¹) * k σ := by group
    rw [this]; exact V.mul_mem (V.mul_mem (V.inv_mem h2) h) h2
  · intro h
    exact V.mul_mem (V.mul_mem h2 h) (V.inv_mem h2)

theorem ZG_subset_ZG_of_sections : GaloisEigenclassElements p ρ ⊆ GaloisEigenclassElements p ρ' := by
  intro d hd V hVo hdV
  obtain ⟨H, hHo, hHH0, hK, hm⟩ := hd V hVo hdV
  refine ⟨H ⊓ cocycleCongruenceInertia p ρ k hcoc V, hHo.inter (cocycleCongruenceInertia_open p ρ hA hH0 k hkc hcoc V hVo),
    inf_le_left.trans hHH0, fun σ hσ u => act_mem_iff_of_mem_cocycleCongruenceInertia p ρ ρ' k hk hcoc hkc hA hH0 V σ hσ.2 u,
    fun σ hσ => ?_⟩
  obtain ⟨u, hu⟩ := hm σ hσ.1
  refine ⟨u, fun lam hlam => ?_⟩
  have h2 := (cocycleCongruenceInertia_mem p ρ k hcoc V σ hσ.2).2
  have hρd : ρ σ d ∈ V := (hK σ hσ.1 d).2 hdV
  rw [hk, isHom_apply_conj_of_mem p V lam hlam h2 hρd, hu lam hlam]

theorem g1_tr (hG : openSubgroupHomologyHodgeTate p H0 F ρ) : openSubgroupHomologyHodgeTate p H0 F ρ' := by
  intro U hUo
  obtain ⟨H, hHo, hHH0, -, hdec⟩ := hG U hUo
  refine ⟨H ⊓ cocycleCongruenceInertia p ρ k hcoc U, hHo.inter (cocycleCongruenceInertia_open p ρ hA hH0 k hkc hcoc U hUo),
    inf_le_left.trans hHH0, fun σ hσ u => act_mem_iff_of_mem_cocycleCongruenceInertia p ρ ρ' k hk hcoc hkc hA hH0 U σ hσ.2 u,
    fun φ hφ => ?_⟩
  obtain ⟨n, c, ψ, kk, hψ, hφeq⟩ := hdec φ hφ
  refine ⟨n, c, ψ, kk, fun i => ?_, hφeq⟩
  refine eigenHom_of_actions_conj p ρ ρ' k U H _ inf_le_left hk
    (fun σ hσ => (cocycleCongruenceInertia_mem p ρ k hcoc U σ hσ.2).2) (fun σ hσ u hu => ?_) (kk i) (ψ i) (hψ i)
  have h1 := (cocycleCongruenceInertia_mem p ρ k hcoc U σ hσ.2).1 u
  have : ρ σ u = u * (u⁻¹ * ρ σ u) := by group
  rw [this]; exact U.mul_mem hu h1

theorem w01_tr (hW : OnlyWeightsZeroOne p ρ) : OnlyWeightsZeroOne p ρ' := by
  intro V H kk φ hVo hHo hHH0 hφ heig
  refine hW V (H ⊓ cocycleCongruenceInertia p ρ k hcoc V) kk φ hVo
    (hHo.inter (cocycleCongruenceInertia_open p ρ hA hH0 k hkc hcoc V hVo)) (inf_le_left.trans hHH0) hφ ?_
  refine eigenHom_of_actions_conj p ρ' ρ (fun σ => (k σ)⁻¹) V H _ inf_le_left (fun σ f => by rw [hk]; group)
    (fun σ hσ => V.inv_mem (cocycleCongruenceInertia_mem p ρ k hcoc V σ hσ.2).2) (fun σ hσ u hu => ?_) kk φ heig
  exact (act_mem_iff_of_mem_cocycleCongruenceInertia p ρ ρ' k hk hcoc hkc hA hH0 V σ hσ.2 u).2 hu
end

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem act_of_fromExt (π : E →* H0) (ρ : H0 →* MulAut π.ker) (h : FromExt p π ρ) :
    isJointlyContinuousAction p H0 π.ker ρ := by
  obtain ⟨s, hs, -, hρ⟩ := h
  show Continuous fun q : H0 × π.ker => ρ q.1 q.2
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ fun q : H0 × π.ker => ρ q.1 q.2) =
      fun q => s q.1 * q.2 * (s q.1)⁻¹ := by
    funext q; exact hρ q.1 q.2
  rw [this]
  exact ((hs.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
    (hs.comp continuous_fst).inv

theorem exists_cocycle_conj_of_fromExt (π : E →* H0) (ρ ρ' : H0 →* MulAut π.ker) (h : FromExt p π ρ)
    (h' : FromExt p π ρ') :
    ∃ k : H0 → π.ker, Continuous k ∧ (∀ σ f, ρ' σ f = k σ * ρ σ f * (k σ)⁻¹) ∧
      ∀ σ τ, k (σ * τ) = k σ * ρ σ (k τ) := by
  obtain ⟨s, hs, hsπ, hρ⟩ := h
  obtain ⟨s', hs', hsπ', hρ'⟩ := h'
  have hmem : ∀ σ, s' σ * (s σ)⁻¹ ∈ π.ker := fun σ => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hsπ, hsπ', mul_inv_cancel]
  refine ⟨fun σ => ⟨s' σ * (s σ)⁻¹, hmem σ⟩, ?_, fun σ f => Subtype.ext ?_,
    fun σ τ => Subtype.ext ?_⟩
  · exact Continuous.subtype_mk (hs'.mul hs.inv) _
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, hρ, hρ']; group
  · simp only [Subgroup.coe_mul, hρ, map_mul]; group
end

theorem cuspClassesIndependent_holds : IndependenceStatement₂ p := by
  intro H0 E _ _ _ _ _ _ π ρ ρ' hH0 hπ h h'
  have hcl : IsClosed (π.ker : Set E) := isClosed_singleton.preimage hπ
  have : CompactSpace π.ker := isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨k, hkc, hk, hcoc⟩ := exists_cocycle_conj_of_fromExt p π ρ ρ' h h'
  obtain ⟨k', hkc', hk', hcoc'⟩ := exists_cocycle_conj_of_fromExt p π ρ' ρ h' h
  have hA := act_of_fromExt p π ρ h
  have hA' := act_of_fromExt p π ρ' h'
  exact ⟨g1_tr p ρ ρ' k hk hcoc hkc hA hH0, w01_tr p ρ ρ' k hk hcoc hkc hA hH0,
    Set.Subset.antisymm (ZG_subset_ZG_of_sections p ρ ρ' k hk hcoc hkc hA hH0)
      (ZG_subset_ZG_of_sections p ρ' ρ k' hk' hcoc' hkc' hA' hH0)⟩

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences

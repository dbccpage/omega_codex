import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.WeightOneForms.FormInField

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.SectionWeightOneForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem map_mem_nonunits_comap_symm_iff {K L : Type} [Field K] [Field L] (θ : K ≃+* L) (O : ValuationSubring K) (z : K) :
    θ z ∈ (O.comap θ.symm.toRingHom).nonunits ↔ z ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap,
    ← map_inv₀, map_eq_zero]
  show _ ∨ θ.symm (θ z⁻¹) ∉ O ↔ _
  rw [θ.symm_apply_apply]

theorem form_of_form_map_ringEquiv {F K L : Type} [Group F] [TopologicalSpace F] [Field K] [Algebra (Qb p) K] [Field L]
    [Algebra (Qb p) L] {af : F →* RingAut K} {ac : F →* RingAut L} (θ : K ≃+* L)
    (h1 : ∀ s : Qb p, θ (algebraMap (Qb p) K s) = algebraMap (Qb p) L s)
    (h2 : ∀ (f : F) (z : K), θ (af f z) = ac f (θ z)) {t : K} {w : F → ℂ_[p]} {g : K}
    (h : Res ac (θ t) w (θ g)) : Res af t w g := by
  obtain ⟨k0, k1, k2, k3⟩ := h
  have hm : ∀ (O : ValuationSubring K) (z : K), θ z ∈ O.comap θ.symm.toRingHom ↔ z ∈ O := fun O z => by
    show θ.symm (θ z) ∈ O ↔ _
    rw [θ.symm_apply_apply]
  have hc : ∀ O : ValuationSubring K, LocalLinesDensityOne.ContainsConstants p O → LocalLinesDensityOne.ContainsConstants p (O.comap θ.symm.toRingHom) := fun O hO s => by
    rw [← h1, hm]
    exact hO s
  refine ⟨fun e => k0 (by rw [e, map_zero]), fun O a hO ha => ?_, fun O hO ha => ?_, fun ψ φ c hφ a1 a2 a3 a4 => ?_⟩
  · rw [← map_mem_nonunits_comap_symm_iff θ, map_mul, map_sub, h1]
    exact k1 _ a (hc O hO) (by rw [← h1, ← map_sub, map_mem_nonunits_comap_symm_iff]; exact ha)
  · rw [← map_mem_nonunits_comap_symm_iff θ, map_mul]
    exact k2 _ (hc O hO) (by rw [hm]; exact ha)
  · let ψ' : RingAut L := θ.symm.trans ((ψ : K ≃+* K).trans θ)
    have e : ∀ z : K, ψ' (θ z) = θ (ψ z) := fun z => by
      show θ (ψ (θ.symm (θ z))) = _
      rw [θ.symm_apply_apply]
    have := k3 ψ' φ c hφ (fun s => by rw [← h1, e, a1]) (by rw [e, a2]) (fun f => by
      rw [mul_inv_eq_iff_eq_mul]
      refine RingEquiv.ext fun z => ?_
      obtain ⟨z, rfl⟩ := θ.surjective z
      have a5 : ψ * af f = af (φ f) * ψ := mul_inv_eq_iff_eq_mul.1 (a3 f)
      have a6 : ψ (af f z) = af (φ f) (ψ z) := congrArg (fun u : RingAut K => u z) a5
      rw [RingAut.mul_apply, RingAut.mul_apply, ← h2, e, e, ← h2, a6]) a4
    rw [e, ← h1, ← map_mul] at this
    exact θ.injective this

theorem isOpen_map_pr_padicAbsGaloisGroup {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    {pr : D →* padicAbsGaloisGroup p} (hc : Continuous pr) (ho : IsOpen (pr.range : Set (padicAbsGaloisGroup p))) {W : Subgroup D}
    (hW : IsOpen (W : Set D)) : IsOpen ((W.map pr : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
  have hcl : IsClosed ((W.map pr : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_map]
    exact ((W.isClosed_of_isOpen hW).isCompact.image hc).isClosed
  have : Finite (D ⧸ W) := Subgroup.quotient_finite_of_isOpen W hW
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (W ⊔ pr.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  have : Finite (padicAbsGaloisGroup p ⧸ pr.range) := Subgroup.quotient_finite_of_isOpen pr.range ho
  have : pr.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (W.map pr).FiniteIndex := ⟨by
    rw [Subgroup.index_map]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  exact (W.map pr).isOpen_of_isClosed_of_finiteIndex hcl

theorem additive_map_conj_eq {F : Type} [Group F] {w : F → ℂ_[p]} (ha : ∀ v v' : F, w (v * v') = w v + w v') (u v : F) :
    w (u * v * u⁻¹) = w v := by
  have h1 := ha (u * v * u⁻¹) u
  rw [inv_mul_cancel_right, ha u v] at h1
  linear_combination -h1

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.SectionWeightOneForms

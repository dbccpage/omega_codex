import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaClosed

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem isGalois_ratFunc_closure : IsGalois (RatFunc K) Ω := by
  have : CharZero (RatFunc K) := charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  exact isGalois_of_isAlgClosure_charZero₂ _ _

omit [CharZero K] [IsAlgClosure (RatFunc K) Ω] in
theorem mem_geo_of_inertia {O : ValuationSubring Ω} {γ : Ω ≃ₐ[RatFunc K] Ω} (h : Ine K O γ) : γ ∈ Geo K Ω := h.1

theorem mem_closedCyclic_of_inertia {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O)
    (hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤) {u : RatFunc (AA K Ω)} (hu : IsUnif (pl O hK hne) u)
    {ν : Ω ≃ₐ[RatFunc K] Ω} (hν : Ine K O ν) {ζ : ℕ+ → Ω} (hζ : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ))
    (hνr : ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc (AA K Ω)) Ω u → ν r = ζ M * r)
    {γ : Ω ≃ₐ[RatFunc K] Ω} (hγ : Ine K O γ) : γ ∈ ClosedCyclicSubgroup₂ ν := by
  have := ge_gal (K := K) (Ω := Ω)
  have := isGalois_ratFunc_closure (K := K) (Ω := Ω)
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  rw [ClosedCyclicSubgroup₂, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff_nhds]
  intro U hU
  rw [← map_mul_left_nhds_one γ, Filter.mem_map] at hU
  obtain ⟨E, hE, hEn, hEU⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ _).1 hU
  have : IsGalois (RatFunc K) E := isGalois_iff.2 ⟨inferInstance, hEn⟩
  let N := E.fixingSubgroup.comap (iota K Ω)
  have hNn : N.Normal := Subgroup.Normal.comap inferInstance _
  have hNo : IsOpen (N : Set (Ω ≃ₐ[RatFunc (AA K Ω)] Ω)) :=
    (IntermediateField.fixingSubgroup_isOpen E).preimage ge_iota_cont
  have : Finite ((Ω ≃ₐ[RatFunc (AA K Ω)] Ω) ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hn : 0 < N.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc (AA K Ω)) Ω u) hn
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hr
    exact ((_root_.map_ne_zero _).2 hu.1) hr.symm
  obtain ⟨ν₁, ζ₁, -, hζ₁, -, hall⟩ := stabiliser_cyclic_mod_open_subgroup (O := O) (V := pl O hK hne) rfl hu N hNo hn hr
  obtain ⟨i, hi1, hi2⟩ := hall (kap ν (mem_geo_of_inertia hν)) hν.2
  obtain ⟨i', hi1', -⟩ := hall (kap γ (mem_geo_of_inertia hγ)) hγ.2
  have e : algebraMap (AA K Ω) Ω (ζ₁ ^ i) = ζ ⟨N.index, hn⟩ := by
    have h3 := hνr ⟨N.index, hn⟩ r hr
    rw [ge_kap_apply] at hi2
    exact mul_right_cancel₀ hr0 (hi2.symm.trans h3)
  have hprim : IsPrimitiveRoot (ζ₁ ^ i) N.index :=
    (IsPrimitiveRoot.map_iff_of_injective (algebraMap (AA K Ω) Ω).injective).1 (e ▸ hζ ⟨N.index, hn⟩)
  have hcop : i.Coprime N.index := (hζ₁.pow_iff_coprime hn i).1 hprim
  obtain ⟨m, hm⟩ := ge_grp N (Subgroup.pow_index_mem N) hcop hi1 hi1'
  have hm' := Subgroup.mem_comap.1 hm
  rw [map_mul, map_inv, map_zpow, ge_iota_kap, ge_iota_kap] at hm'
  have h4 := hEU hm'
  rw [Set.mem_preimage, mul_inv_cancel_left] at h4
  exact ⟨ν ^ m, h4, Subgroup.zpow_mem_zpowers ν m⟩

theorem inertia_iff_mem_closedCyclic {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O)
    (hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤) {u : RatFunc (AA K Ω)} (hu : IsUnif (pl O hK hne) u)
    {ν : Ω ≃ₐ[RatFunc K] Ω} (hν : Ine K O ν) {ζ : ℕ+ → Ω} (hζ : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ))
    (hνr : ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc (AA K Ω)) Ω u → ν r = ζ M * r)
    (γ : Ω ≃ₐ[RatFunc K] Ω) : Ine K O γ ↔ γ ∈ ClosedCyclicSubgroup₂ ν :=
  ⟨fun h ↦ mem_closedCyclic_of_inertia hK hne hu hν hζ hνr h, inertia_of_mem_cy hν⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia

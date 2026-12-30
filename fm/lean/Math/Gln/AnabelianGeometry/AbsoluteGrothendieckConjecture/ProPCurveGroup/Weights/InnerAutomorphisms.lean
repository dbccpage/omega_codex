import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.InnerAutomorphismsLemmas

namespace AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section

theorem innerAutomorphisms_holds : Inn_Cut := by
  intro G _ _ _ F _ _ _ _ _ _ ρ ρ' U hρ hρ' hin hU
  set K := subgroupPreserving ρ U with hKdef
  have hKo : IsOpen (K : Set G) := subgroupPreserving_open ρ hρ U hU
  let Hs : Subgroup G :=
    { carrier := {σ | σ ∈ K ∧ ∃ u ∈ U, ∀ y, ρ' σ y = u * ρ σ y * u⁻¹}
      mul_mem' := by
        rintro σ τ ⟨hσ, u, hu, hu'⟩ ⟨hτ, v, hv, hv'⟩
        refine ⟨K.mul_mem hσ hτ, u * ρ σ v, U.mul_mem hu (((mem_subgroupPreserving_iff ρ U σ).1 hσ v).1 hv), fun y => ?_⟩
        rw [mulAut_hom_mul_apply, mulAut_hom_mul_apply, hv', hu', map_mul (ρ σ), map_mul (ρ σ), map_inv (ρ σ)]
        group
      one_mem' := ⟨K.one_mem, 1, U.one_mem, fun y => by simp⟩
      inv_mem' := by
        rintro σ ⟨hσ, u, hu, hu'⟩
        refine ⟨K.inv_mem hσ, ρ σ⁻¹ u⁻¹, ((mem_subgroupPreserving_iff ρ U σ⁻¹).1 (K.inv_mem hσ) u⁻¹).1 (U.inv_mem hu),
          fun y => ?_⟩
        rw [mulAut_hom_inv_apply_of_conj ρ ρ' σ u hu' y, map_mul (ρ σ⁻¹), map_mul (ρ σ⁻¹), map_inv (ρ σ⁻¹), inv_inv] }
  have hmem : ∀ σ, σ ∈ Hs ↔ σ ∈ K ∧ ∃ u ∈ U, ∀ y, ρ' σ y = u * ρ σ y * u⁻¹ := fun σ => Iff.rfl
  have hUc : IsClosed (U : Set F) := U.isClosed_of_isOpen hU
  let C : Set (G × F) := {q | q.2 ∈ U} ∩ ⋂ y, {q | ρ' q.1 y = q.2 * ρ q.1 y * q.2⁻¹}
  have hC : IsClosed C := by
    refine (hUc.preimage continuous_snd).inter (isClosed_iInter fun y => ?_)
    exact isClosed_eq (f := fun q : G × F => ρ' q.1 y) (g := fun q : G × F => q.2 * ρ q.1 y * q.2⁻¹)
      (hρ'.comp (continuous_fst.prodMk continuous_const))
      ((continuous_snd.mul (hρ.comp (continuous_fst.prodMk continuous_const))).mul continuous_snd.inv)
  have hHsc : IsClosed (Hs : Set G) := by
    have h1 := isClosedMap_fst_of_compactSpace _ hC
    have h2 := (K.isClosed_of_isOpen hKo).inter h1
    convert h2 using 1
    ext σ
    constructor
    · rintro ⟨hσ, u, hu, hu'⟩
      exact ⟨hσ, ⟨σ, u⟩, ⟨hu, Set.mem_iInter.2 hu'⟩, rfl⟩
    · rintro ⟨hσ, ⟨σ', u⟩, ⟨hu, hu'⟩, rfl⟩
      exact ⟨hσ, u, hu, Set.mem_iInter.1 hu'⟩
  choose uf huf using hin
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  let Hk : Subgroup K := Hs.subgroupOf K
  have key : ∀ σ τ : K, ((uf σ : F) : F ⧸ U) = ((uf τ : F) : F ⧸ U) → σ⁻¹ * τ ∈ Hk := by
    intro σ τ h
    rw [QuotientGroup.eq] at h
    rw [Subgroup.mem_subgroupOf, hmem]
    refine ⟨K.mul_mem (K.inv_mem σ.2) τ.2, ρ (σ : G)⁻¹ ((uf σ)⁻¹ * uf τ),
      ((mem_subgroupPreserving_iff ρ U _).1 (K.inv_mem σ.2) _).1 h, fun y => ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [mulAut_hom_mul_apply ρ', mulAut_hom_inv_apply_of_conj ρ ρ' (σ : G) (uf σ) (huf σ), huf τ, mulAut_hom_mul_apply ρ,
      ← map_inv (ρ (σ : G)⁻¹), ← map_mul (ρ (σ : G)⁻¹), ← map_mul (ρ (σ : G)⁻¹)]
    congr 1
    group
  have hfin : Finite (K ⧸ Hk) := by
    classical
    let g : F ⧸ U → K ⧸ Hk := fun c =>
      if h : ∃ σ : K, ((uf σ : F) : F ⧸ U) = c then ((h.choose : K) : K ⧸ Hk) else ((1 : K) : K ⧸ Hk)
    refine Finite.of_surjective g fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H σ =>
      refine ⟨((uf σ : F) : F ⧸ U), ?_⟩
      have h : ∃ σ' : K, ((uf σ' : F) : F ⧸ U) = ((uf σ : F) : F ⧸ U) := ⟨σ, rfl⟩
      simp only [g, dif_pos h]
      exact QuotientGroup.eq.2 (key _ _ h.choose_spec)
  have : Hk.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hkc : IsClosed (Hk : Set K) := by
    rw [Subgroup.coe_subgroupOf]
    exact hHsc.preimage continuous_subtype_val
  have hko := Hk.isOpen_of_isClosed_of_finiteIndex hkc
  have hHso : IsOpen (Hs : Set G) := by
    have h2 := hKo.isOpenMap_subtype_val _ hko
    convert h2 using 1
    ext σ
    constructor
    · intro h
      exact ⟨⟨σ, h.1⟩, Subgroup.mem_subgroupOf.2 h, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact Subgroup.mem_subgroupOf.1 hτ
  exact ⟨Hs, hHso, fun σ hσ => ((hmem σ).1 hσ).2⟩

end
end AbsoluteGrothendieck.CurveSurfaceGroup

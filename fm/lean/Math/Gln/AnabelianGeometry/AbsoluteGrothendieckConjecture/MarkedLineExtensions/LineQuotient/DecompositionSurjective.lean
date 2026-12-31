import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.CyclotomicConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Main

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {m : ℕ} {y : Fin (m + 2) → K} {ε : ℕ+ → Ω}
  {O : Fin (m + 2) → ValuationSubring Ω} {ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω)} {OI : ValuationSubring Ω}
  {νI : Ω ≃ₐ[RatFunc K] Ω}

def placesWithInfinity (O : Fin (m + 2) → ValuationSubring Ω) (OI : ValuationSubring Ω) : Fin (m + 3) → ValuationSubring Ω :=
  Fin.lastCases OI O

theorem inertia_iff_mem_cy_generator (h : LineCuspData y ε O ν OI νI) (c : Fin (m + 3)) :
    ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K (placesWithInfinity O OI c) γ ↔ γ ∈ ClosedCyclicSubgroup₂ (nv ν νI c) := by
  induction c using Fin.lastCases with
  | last => rw [placesWithInfinity, nv, Fin.lastCases_last, Fin.lastCases_last]; exact h.generatesInertiaAtInfty
  | cast c => rw [placesWithInfinity, nv, Fin.lastCases_castSucc, Fin.lastCases_castSucc]; exact h.inertia_iff_mem_cyclic c

theorem exists_decomposition_eq_on_algebraic (h : LineCuspData y ε O ν OI νI) (c : Fin (m + 3)) (τ : Ω ≃ₐ[RatFunc K] Ω) :
    ∃ δ : Ω ≃ₐ[RatFunc K] Ω, (∀ z : Ω, z ∈ placesWithInfinity O OI c ↔ δ z ∈ placesWithInfinity O OI c) ∧ ∀ z : Ω, IsAlgebraic K z → δ z = τ z := by
  induction c using Fin.lastCases with
  | last => rw [placesWithInfinity, Fin.lastCases_last]; exact exists_decomposition_infty_eq_on_algebraic h.ptI τ
  | cast c => rw [placesWithInfinity, Fin.lastCases_castSucc]; exact AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.ge_dec K Ω (O c) (y c) τ (h.pt c)

omit [CharZero K] in
theorem inertia_conj_of_stabilizes {O' : ValuationSubring Ω} {δ γ : Ω ≃ₐ[RatFunc K] Ω} (hδ : ∀ z, z ∈ O' ↔ δ z ∈ O')
    (hγ : Ine K O' γ) : Ine K O' (δ * γ * δ⁻¹) := by
  refine ⟨conj_mem_geometricGroup₂ hγ.1 δ, fun z => ?_⟩
  have hs : ∀ w, δ⁻¹ w = δ.symm w := fun _ => rfl
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hs, ← hδ (γ (δ.symm z)), ← hγ.2 (δ.symm z), hδ (δ.symm z),
    AlgEquiv.apply_symm_apply]

omit [CharZero K] [IsAlgClosure (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [Algebra K Ω] in
theorem on_inv {O' : ValuationSubring Ω} {δ : Ω ≃ₐ[RatFunc K] Ω} (hδ : ∀ z, z ∈ O' ↔ δ z ∈ O') :
    ∀ z, z ∈ O' ↔ δ⁻¹ z ∈ O' := fun z => by
  rw [hδ (δ⁻¹ z), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

omit [Field K] [CharZero K] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
  [IsAlgClosure (RatFunc K) Ω] in
theorem on_sub {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (π : G →* H) (hπ : Continuous π) (g : G) : π '' (ClosedCyclicSubgroup₂ g : Set G) ⊆ ClosedCyclicSubgroup₂ (π g) := by
  simp only [ClosedCyclicSubgroup₂, Subgroup.topologicalClosure_coe]
  rw [← MonoidHom.map_zpowers, Subgroup.coe_map]
  exact image_closure_subset_closure_image hπ

omit [Field K] [CharZero K] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
  [IsAlgClosure (RatFunc K) Ω] in
theorem closedCyclic_map_eq_image {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (π : G →* H) (hπ : Continuous π) (g : G) :
    (ClosedCyclicSubgroup₂ (π g) : Set H) = π '' (ClosedCyclicSubgroup₂ g : Set G) := by
  refine le_antisymm ?_ (on_sub π hπ g)
  have hc : IsClosed (π '' (ClosedCyclicSubgroup₂ g : Set G)) :=
    ((Subgroup.isClosed_topologicalClosure _).isCompact.image hπ).isClosed
  simp only [ClosedCyclicSubgroup₂, Subgroup.topologicalClosure_coe] at hc ⊢
  refine closure_minimal ?_ hc
  rw [← MonoidHom.map_zpowers, Subgroup.coe_map]
  exact Set.image_mono subset_closure

theorem on_cpt : CompactSpace (Ω ≃ₐ[RatFunc K] Ω) := by
  have : CharZero (RatFunc K) := charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  have := AbsoluteGrothendieck.CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ (RatFunc K) Ω
  infer_instance

omit [CharZero K] in
theorem on_t2 (y : Fin (m + 2) → K) : T2Space (PuncturedLineQuotientGroup (Ω := Ω) y) := by
  have : IsClosed (N0 (Ω := Ω) y : Set (Ω ≃ₐ[RatFunc K] Ω)) := cl_closed y
  infer_instance

theorem on_main (h : LineCuspData y ε O ν OI νI) : ∀ (σ : AbsGaloisGroup₂ K) (c : Fin (m + 3)),
    ∃ e ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (xx y ν νI c) : Set (PuncturedLineQuotientGroup (Ω := Ω) y)), gp y e = σ := by
  intro σ c
  obtain ⟨τ, rfl⟩ := constantsRestriction_surjective (K := K) (Ω := Ω) σ
  obtain ⟨δ, hδO, hδτ⟩ := exists_decomposition_eq_on_algebraic h c τ
  have := on_cpt (K := K) (Ω := Ω)
  have := on_t2 (Ω := Ω) y
  refine ⟨(δ : PuncturedLineQuotientGroup (Ω := Ω) y), ?_, ?_⟩
  · have hx : (ClosedCyclicSubgroup₂ (xx y ν νI c) : Set (PuncturedLineQuotientGroup (Ω := Ω) y)) =
        QuotientGroup.mk' (N0 (Ω := Ω) y) '' (ClosedCyclicSubgroup₂ (nv ν νI c) : Set (Ω ≃ₐ[RatFunc K] Ω)) :=
      closedCyclic_map_eq_image (QuotientGroup.mk' (N0 (Ω := Ω) y)) QuotientGroup.continuous_mk (nv ν νI c)
    show ∀ n, n ∈ (ClosedCyclicSubgroup₂ (xx y ν νI c) : Set (PuncturedLineQuotientGroup (Ω := Ω) y)) ↔
      (δ : PuncturedLineQuotientGroup (Ω := Ω) y) * n * (δ : PuncturedLineQuotientGroup (Ω := Ω) y)⁻¹ ∈ (ClosedCyclicSubgroup₂ (xx y ν νI c) : Set (PuncturedLineQuotientGroup (Ω := Ω) y))
    rw [hx]
    intro n
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective n
    constructor
    · rintro ⟨γ', hγ', e⟩
      refine ⟨δ * γ' * δ⁻¹, (inertia_iff_mem_cy_generator h c _).1 (inertia_conj_of_stabilizes hδO ((inertia_iff_mem_cy_generator h c _).2 hγ')), ?_⟩
      rw [map_mul, map_mul, map_inv, e]; rfl
    · rintro ⟨γ', hγ', e⟩
      refine ⟨δ⁻¹ * γ' * δ⁻¹⁻¹, (inertia_iff_mem_cy_generator h c _).1 (inertia_conj_of_stabilizes (on_inv hδO) ((inertia_iff_mem_cy_generator h c _).2 hγ')), ?_⟩
      rw [map_mul, map_mul, map_inv, map_inv, e]
      show (δ : PuncturedLineQuotientGroup (Ω := Ω) y)⁻¹ * ((δ : PuncturedLineQuotientGroup (Ω := Ω) y) * (γ : PuncturedLineQuotientGroup (Ω := Ω) y) * (δ : PuncturedLineQuotientGroup (Ω := Ω) y)⁻¹) *
        (δ : PuncturedLineQuotientGroup (Ω := Ω) y)⁻¹⁻¹ = γ
      group
  · show rs δ = rs τ
    ext z; apply (rsι (K := K) (Ω := Ω)).injective
    rw [constantsRestriction_spec, constantsRestriction_spec]; exact hδτ _ (isAlgebraic_constantsEmbedding z)

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In

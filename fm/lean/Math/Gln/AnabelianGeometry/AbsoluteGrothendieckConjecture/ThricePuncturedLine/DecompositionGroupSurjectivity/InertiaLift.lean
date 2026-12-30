import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroupSurjectivity.RamifiedPrimes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroups.ResidueSurjectivity

namespace AbsoluteGrothendieck.ThricePuncturedLine
open IsLocalRing
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
noncomputable section

def on_eq {O : ValuationSubring (Kb ℚ)} {σ : AbsGaloisGroup₂ ℚ} (h : σ ∈ Dec O) : O ≃+* O where
  toFun z := ⟨σ z, (h z).1 z.2⟩
  invFun z := ⟨σ⁻¹ z, ((Dec O).inv_mem h z).1 z.2⟩
  left_inv z := Subtype.ext (σ.symm_apply_apply z)
  right_inv z := Subtype.ext (σ.apply_symm_apply z)
  map_mul' a b := Subtype.ext (map_mul σ (a : Kb ℚ) b)
  map_add' a b := Subtype.ext (map_add σ (a : Kb ℚ) b)

theorem on_res {O : ValuationSubring (Kb ℚ)} (a b : O) :
    residue O a = residue O b ↔ (a : Kb ℚ) - b ∈ O.nonunits := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
  rfl

theorem on_lift (L : IntermediateField ℚ (Kb ℚ)) (O : ValuationSubring (Kb ℚ)) (σ : AbsGaloisGroup₂ ℚ)
    (h1 : ∀ z ∈ L, z ∈ O ↔ σ z ∈ O) (h2 : ∀ z ∈ L, z ∈ O → σ z - z ∈ O.nonunits) :
    ∃ τ ∈ Inr O, ∀ z ∈ L, τ z = σ z := by
  obtain ⟨δ, d1, d2⟩ := placesConjugateOfRestrictEq_holds L O (O.comap (σ : Kb ℚ →+* Kb ℚ)) h1
  have hD : σ * δ ∈ Dec O := d2
  have hψ : ∀ z : O, ResidueField.mapEquiv (on_eq hD) (residue O z) = residue O (on_eq hD z) := fun z => rfl
  obtain ⟨ρ, r1, r2, r3⟩ := residueSurjectivity_holds L O (ResidueField.mapEquiv (on_eq hD)) fun z hz => by
    rw [hψ, on_res]
    show σ (δ z) - z ∈ _
    rw [d1 z hz]
    exact h2 z hz z.2
  refine ⟨σ * δ * ρ⁻¹, ⟨(Dec O).mul_mem hD ((Dec O).inv_mem r1), fun z hz => ?_⟩, fun z hz => ?_⟩
  · have h3 := r3 ⟨ρ⁻¹ z, ((Dec O).inv_mem r1 z).1 hz⟩ ⟨z, hz⟩ (ρ.apply_symm_apply z).symm
    rw [hψ] at h3
    exact (on_res _ _).1 h3.symm
  · have h3 : ρ⁻¹ z = z := by
      have h4 : ρ⁻¹ (ρ z) = z := ρ.symm_apply_apply z
      rwa [r2 z hz] at h4
    show σ (δ (ρ⁻¹ z)) = σ z
    rw [h3, d1 z hz]

def on_r (K : IntermediateField ℚ (Kb ℚ)) : (Kb ℚ ≃ₐ[K] Kb ℚ) →* AbsGaloisGroup₂ ℚ where
  toFun φ := AlgEquiv.ofRingEquiv (f := φ.toRingEquiv) (fun c => by simp only [eq_ratCast, map_ratCast])
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

theorem on_r_app (K : IntermediateField ℚ (Kb ℚ)) (φ : Kb ℚ ≃ₐ[K] Kb ℚ) (z : Kb ℚ) : on_r K φ z = φ z := rfl

theorem on_r_mem (K : IntermediateField ℚ (Kb ℚ)) (σ : AbsGaloisGroup₂ ℚ) : σ ∈ (on_r K).range ↔ ∀ z ∈ K, σ z = z :=
  ⟨fun ⟨φ, h⟩ z hz => by rw [← h]; exact φ.commutes ⟨z, hz⟩,
    fun h => ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun c => h c c.2, AlgEquiv.ext fun _ => rfl⟩⟩

theorem on_cont {k : Type} [Field k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (r : G →* AbsGaloisGroup₂ k) (h : ∀ z : Kb k, IsOpen {g : G | r g z = z}) : Continuous r := by
  refine continuous_of_continuousAt_one r ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff k (Kb k) s).1 hs
  let b := Module.finBasis k E
  have h1 : ⋂ i : Fin (Module.finrank k E), {g : G | r g (b i) = b i} ∈ nhds (1 : G) :=
    Filter.iInter_mem.2 fun i => (h _).mem_nhds (by simp)
  refine Filter.mem_map.2 (Filter.mem_of_superset h1 fun g hg => hs ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h2 : (r g).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i => Set.mem_iInter.1 hg i
  exact LinearMap.congr_fun h2 ⟨x, hx⟩

theorem on_r_cont (K : IntermediateField ℚ (Kb ℚ)) : Continuous (on_r K) :=
  have := isGalois_algClosure_rat_intermediateField K
  on_cont _ fun z => stabilizer_isOpen_of_isIntegral (K := K) z

end
end AbsoluteGrothendieck.ThricePuncturedLine

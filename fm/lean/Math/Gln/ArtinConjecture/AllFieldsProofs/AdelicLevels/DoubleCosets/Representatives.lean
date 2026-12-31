import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.DoubleCosetRepresentatives₆

theorem reps_exist {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)
    (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G)) (g : G) : ∃ J : Finset G, DefiniteUnitaryGroup.IsReps K g J := by
  classical
  let H : Subgroup G := K ⊓ K.comap (MulAut.conj g⁻¹).toMonoidHom
  have hmemH : ∀ h, h ∈ H ↔ h ∈ K ∧ g⁻¹ * h * g ∈ K := by
    intro h
    simp [H]
  have hHo : IsOpen (H : Set G) := by
    have hc : Continuous fun h : G => g⁻¹ * h * g := (continuous_const.mul continuous_id).mul continuous_const
    have : (H : Set G) = (K : Set G) ∩ (fun h : G => g⁻¹ * h * g) ⁻¹' (K : Set G) := by
      ext h; simp only [SetLike.mem_coe, hmemH, Set.mem_inter_iff, Set.mem_preimage]
    rw [this]
    exact hKo.inter (hKo.preimage hc)
  obtain ⟨Q, hQK, hQ⟩ := ArtinGaloisProofs.UnitaryCountDimensionReduction.fin_cosets (K := K) (H := H) hKc hHo
  let mk : G → G ⧸ K := fun x => (x : G ⧸ K)
  let C : Finset (G ⧸ K) := (Q.image fun q => q * g).image mk
  refine ⟨C.image Quotient.out, ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_image, C] at hj
    obtain ⟨c, ⟨j0, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ := hj
    have hk : (q * g)⁻¹ * Quotient.out (mk (q * g)) ∈ K := by
      have : mk (Quotient.out (mk (q * g))) = mk (q * g) := Quotient.out_eq _
      exact (QuotientGroup.eq.mp this.symm)
    refine ⟨q, hQK q hq, (q * g)⁻¹ * Quotient.out (mk (q * g)), hk, ?_⟩
    group
  · intro u hu v hv
    obtain ⟨q, hq, hqu⟩ := hQ u hu
    have hqu' := (hmemH _).mp hqu
    set j := Quotient.out (mk (q * g)) with hjdef
    have hk : j⁻¹ * (q * g) ∈ K := by
      have : mk j = mk (q * g) := Quotient.out_eq _
      exact QuotientGroup.eq.mp this
    refine ⟨j, ⟨?_, ?_⟩, ?_⟩
    · simp only [Finset.mem_image, C]
      exact ⟨mk (q * g), ⟨q * g, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    · have e : j⁻¹ * (u * g * v) = (j⁻¹ * (q * g)) * (g⁻¹ * (q⁻¹ * u) * g) * v := by group
      rw [e]
      exact K.mul_mem (K.mul_mem hk hqu'.2) hv
    · rintro j' ⟨hj', hj'K⟩
      simp only [Finset.mem_image, C] at hj'
      obtain ⟨c, ⟨j0, ⟨q', hq', rfl⟩, rfl⟩, rfl⟩ := hj'
      have hjK : j⁻¹ * (u * g * v) ∈ K := by
        have e : j⁻¹ * (u * g * v) = (j⁻¹ * (q * g)) * (g⁻¹ * (q⁻¹ * u) * g) * v := by group
        rw [e]
        exact K.mul_mem (K.mul_mem hk hqu'.2) hv
      have hmk : mk (Quotient.out (mk (q' * g))) = mk j := by
        apply QuotientGroup.eq.mpr
        have e : (Quotient.out (mk (q' * g)))⁻¹ * j =
            ((Quotient.out (mk (q' * g)))⁻¹ * (u * g * v)) * (j⁻¹ * (u * g * v))⁻¹ := by group
        rw [e]
        exact K.mul_mem hj'K (K.inv_mem hjK)
      have h1 : mk (q' * g) = mk (q * g) := by
        rw [← Quotient.out_eq (mk (q' * g)), ← Quotient.out_eq (mk (q * g))]
        exact hmk
      rw [h1]

end ArtinAllFieldsProofs.DoubleCosetRepresentatives₆

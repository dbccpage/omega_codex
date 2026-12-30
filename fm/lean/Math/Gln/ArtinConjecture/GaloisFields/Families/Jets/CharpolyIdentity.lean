import Gln.ArtinConjecture.GaloisFields.Families.Jets.LinkDeformationType

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CompletedRingCrystallineJets
open ArtinGaloisProofs.LinkDeformationType
open ArtinGaloisProofs.TameLinkPieces (F2Props Rigid)

theorem completedRing_crystalline_jets_holds : ArtinGaloisProofs.CompletedRingCrystallineJets.CrystallineJetsReduction := by
  unfold ArtinGaloisProofs.CompletedRingCrystallineJets.CrystallineJetsReduction
  intro hC hJ
  unfold ArtinGaloisProofs.CompletedRingCrystallineJets.HatCore
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hD d11 Q hQ hok hR hB Gm hI ρ hL K0 _ hK0 hSol
    T1 Sr _ _ _ _ sT sO u o t H1 hF2
  obtain ⟨_, hts, ho, he, hH, _, _⟩ := hF2
  choose dB hdB using hL.loc
  have ha : S.𝔞 = RingHom.ker x₀ ⊓ RingHom.ker x₁ := hD.pts.ker
  obtain ⟨Bh, _, ιB, φ, g, hinj, hδ, hg, hx1, hsep⟩ :=
    hJ p S.E S.B x₀ x₁ hD.pts.dom d11.gs dB (fun i => ha ▸ (hdB i).1) Gm Sr sO u he
  have : Nontrivial Bh := hinj.nontrivial
  refine ⟨Bh, inferInstance, ιB, φ.comp t, g, hinj, ?_, ?_, ?_⟩
  · ext s
    have := congrArg (fun k : Sr →+* Gm.O => k s) hts
    simp only [RingHom.comp_apply] at this ⊢
    rw [this, hg]
  · intro s
    rw [ho, RingHom.comp_apply, ← hx1]
    rfl
  · intro P hP hp f₁ f₂ h1 h2 φ' hφ
    obtain ⟨n, M₁, hM1, hM2⟩ := hH P f₁ hP hp h1
    have hch : (H1 P).map (φ.comp t) = (M₁.map φ).charpoly := by
      rw [Matrix.charpoly_map, hM1, Polynomial.map_map]
    refine ⟨hch ▸ Matrix.charpoly_monic _, ?_⟩
    have key : ((M₁.map φ) ^ (f₁ * f₂)).charpoly = ((ρ fun _ => φ'⁻¹).val.map ιB).charpoly := by
      by_contra hne
      obtain ⟨k, hk⟩ : ∃ k, ((M₁.map φ) ^ (f₁ * f₂)).charpoly.coeff k ≠
          ((ρ fun _ => φ'⁻¹).val.map ιB).charpoly.coeff k := by
        by_contra h
        push Not at h
        exact hne (Polynomial.ext h)
      obtain ⟨A, _, _, _, q, hAj, hqb, hqE, hqO, hqr⟩ := hsep _ (sub_ne_zero.2 hk)
      apply hqb
      rw [map_sub, sub_eq_zero, ← Polynomial.coeff_map, ← Polynomial.coeff_map]
      refine congrArg (fun r : Polynomial A => r.coeff k) ?_
      let π : Gm.O →ₐ[S.E] A := { q.comp φ with commutes' := hqE }
      have hπ : ∀ x, π x = q (φ x) := fun _ => rfl
      obtain ⟨ρ', hT', hP'⟩ := charpoly_identity_of_algHom hB hD d11 Q hQ hok Gm hI A hAj π
      have hTB := link_typeD hC hD d11 Q hQ hok hL (fun i => (hdB i).2) A hAj (q.comp ιB) hqO hqr
      have hd : (fun i => π (Gm.δ i)) = fun i => (q.comp ιB) (dB i) := funext fun i => by
        rw [hπ, hδ]; rfl
      rw [hd] at hT'
      have hd1 : ∀ i, (q.comp ιB) (dB i) - 1 ∈ IsLocalRing.maximalIdeal A := by
        intro i
        have h0 : x₀ (dB i) = 1 := by
          have := (ha ▸ (hdB i).1 : dB i - 1 ∈ RingHom.ker x₀ ⊓ RingHom.ker x₁)
          have h' := (Ideal.mem_inf.1 this).1
          rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h'
          exact h'
        have := hqr (dB i)
        rw [h0, map_one, map_one] at this
        exact this
      obtain ⟨X, hX⟩ := hR A hAj _ hd1 _ _ hTB hT'
      have hFK : d9.F ≤ d9.K ⊔ d6.Mt := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
      have hφF : φ'⁻¹ ∈ Gal d9.F :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
          (IntermediateField.mem_fixingSubgroup_iff _ _).1 (inv_mem hφ.1) x (hFK hx)
      have hg1 : (fun _ => φ'⁻¹) ∈ EventuallyGaloisSequences d9.F := Filter.Eventually.of_forall fun _ => hφF
      have hchi : ultralimitQuadraticCharacter S.δ (fun _ => φ'⁻¹) = 1 := by
        unfold ultralimitQuadraticCharacter
        rw [if_pos]
        refine Filter.Eventually.of_forall fun _ => ?_
        have hδK : S.δ ∈ d9.K ⊔ d6.Mt := by
          rw [hD.δ]; exact le_sup_left (b := d6.Mt) (ArtinGaloisProofs.PolarizedExtensionReduction.δ_mem_K d9)
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (inv_mem hφ.1) _ hδK
      have hconj := hX _ hg1
      rw [hchi] at hconj
      simp only [th] at hconj
      obtain ⟨N', Mn, hMn1, hMn2⟩ := hP' P f₂ hP hp h2 φ' hφ
      have e1 : ((M₁ ^ f₁) ^ f₂).map φ = (M₁.map φ) ^ (f₁ * f₂) := by
        rw [pow_mul]
        change RingHom.mapMatrix φ ((M₁ ^ f₁) ^ f₂) = (RingHom.mapMatrix φ M₁ ^ f₁) ^ f₂
        rw [map_pow, map_pow]
      have c1 : ((M₁ ^ f₁).map π.toRingHom).charpoly = Mn.charpoly := by
        rw [Matrix.charpoly_map, hM2, hMn1]
      have c2 := ArtinGaloisProofs.PolarizedExtensionReduction.charpoly_pow_congr (K := S.E) c1 f₂
      have c3 : ((M₁ ^ f₁).map π.toRingHom) ^ f₂ = ((M₁ ^ f₁) ^ f₂).map π.toRingHom := by
        change (RingHom.mapMatrix π.toRingHom (M₁ ^ f₁)) ^ f₂ = RingHom.mapMatrix π.toRingHom ((M₁ ^ f₁) ^ f₂)
        simp only [map_pow]
      have c4 : (ρ' fun _ => φ'⁻¹).val.charpoly = ((ρ fun _ => φ'⁻¹).val.map (q.comp ιB)).charpoly := by
        rw [hconj, if_pos trivial, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
        rfl
      rw [← e1]
      calc (((M₁ ^ f₁) ^ f₂).map φ).charpoly.map q
          = (((M₁ ^ f₁) ^ f₂).map π.toRingHom).charpoly := by rw [← Matrix.charpoly_map, Matrix.map_map]; rfl
        _ = (Mn ^ f₂).charpoly := by rw [← c3]; exact c2
        _ = (ρ' fun _ => φ'⁻¹).val.charpoly := hMn2
        _ = ((ρ fun _ => φ'⁻¹).val.map (q.comp ιB)).charpoly := c4
        _ = ((ρ fun _ => φ'⁻¹).val.map ιB).charpoly.map q := by rw [← Matrix.charpoly_map, Matrix.map_map]; rfl
    generalize hN : ((H1 P).map (φ.comp t)).natDegree = N
    have hNn : N = n := by rw [← hN, hch, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    subst hNn
    exact ⟨M₁.map φ, hch.symm, key⟩

end ArtinGaloisProofs.CompletedRingCrystallineJets

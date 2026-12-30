import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.SemilinearAutomorphisms

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

def IsIsometricSemilinearAut (γ : G.CC ≃+* G.CC) : Prop :=
  ∃ σ : padicAbsGaloisGroup p, (∀ a, ‖γ a‖ = ‖a‖) ∧ (∀ a, γ (G.io a) = G.io (σ • a)) ∧ ∀ k, γ (G.θ k) = G.θ k

variable {G}

theorem isIsometricSemilinearAut_symm {γ : G.CC ≃+* G.CC} (h : IsIsometricSemilinearAut G γ) : IsIsometricSemilinearAut G γ.symm := by
  obtain ⟨σ, h1, h2, h3⟩ := h
  refine ⟨σ⁻¹, fun a => ?_, fun a => ?_, fun k => ?_⟩
  · conv_rhs => rw [← γ.apply_symm_apply a]
    rw [h1]
  · apply γ.injective
    rw [γ.apply_symm_apply, h2]
    congr 1
    exact (smul_inv_smul σ a).symm
  · apply γ.injective
    rw [γ.apply_symm_apply, h3]

theorem isometricSemilinearAut_mem_constants {γ : G.CC ≃+* G.CC} (h : IsIsometricSemilinearAut G γ) (c : G.CC) (hc : c ∈ G.C') : γ c ∈ G.C' := by
  obtain ⟨σ, -, h2, -⟩ := h
  obtain ⟨a, rfl⟩ := (G.memIffMemRangeEmbedding c).1 hc
  exact (G.memIffMemRangeEmbedding _).2 ⟨σ • a, (h2 a).symm⟩

theorem isometricSemilinearAut_mem_constants_iff {γ : G.CC ≃+* G.CC} (h : IsIsometricSemilinearAut G γ) (c : G.CC) : γ c ∈ G.C' ↔ c ∈ G.C' := by
  refine ⟨fun hc => ?_, isometricSemilinearAut_mem_constants h c⟩
  have := isometricSemilinearAut_mem_constants (isIsometricSemilinearAut_symm h) _ hc
  rwa [γ.symm_apply_apply] at this

theorem continuous_of_isIsometricSemilinearAut {γ : G.CC ≃+* G.CC} (h : IsIsometricSemilinearAut G γ) : Continuous γ := by
  obtain ⟨σ, h1, -, -⟩ := h
  exact (AddMonoidHomClass.isometry_of_norm γ h1).continuous

theorem isometricSemilinearAut_mem_FF {γ : G.CC ≃+* G.CC} (h : IsIsometricSemilinearAut G γ) (c : G.CC) (hc : c ∈ G.FF) : γ c ∈ G.FF := by
  have hK : Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ) ≤
      (Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ)).comap γ.toRingHom := by
    rw [Subfield.closure_le]
    rintro s (hs | ⟨k, rfl⟩)
    · exact Subfield.subset_closure (Or.inl (isometricSemilinearAut_mem_constants h s hs))
    · obtain ⟨σ, -, -, h3⟩ := h
      show γ (G.θ k) ∈ Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ)
      rw [h3]
      exact Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
  have hc' : c ∈ (closure ((Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ) : Subfield G.CC) : Set G.CC) : Set G.CC) := by
    rw [← G.FF_eq]; exact hc
  show γ c ∈ (G.FF : Set G.CC)
  rw [G.FF_eq]
  have h1 := image_closure_subset_closure_image (continuous_of_isIsometricSemilinearAut h) ⟨c, hc', rfl⟩
  refine closure_mono ?_ h1
  rintro _ ⟨b, hb, rfl⟩
  exact hK hb

theorem isometricSemilinearAut_mem_FF_iff {γ : G.CC ≃+* G.CC} (h : IsIsometricSemilinearAut G γ) (c : G.CC) : γ c ∈ G.FF ↔ c ∈ G.FF := by
  refine ⟨fun hc => ?_, isometricSemilinearAut_mem_FF h c⟩
  have := isometricSemilinearAut_mem_FF (isIsometricSemilinearAut_symm h) _ hc
  rwa [γ.symm_apply_apply] at this

theorem isAlgebraicOverSubfield_isometricSemilinearAut {γ : G.CC ≃+* G.CC} (h : IsIsometricSemilinearAut G γ) (s : G.CC) (hs : isAlgebraicOverSubfield G.FF s) :
    isAlgebraicOverSubfield G.FF (γ s) := by
  obtain ⟨q, hq0, hq1, hq2⟩ := hs
  refine ⟨q.map γ.toRingHom, (Polynomial.map_ne_zero_iff γ.injective).2 hq0, fun n => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact isometricSemilinearAut_mem_FF h _ (hq1 n)
  · rw [Polynomial.eval_map]
    have := Polynomial.eval₂_at_apply (p := q) γ.toRingHom s
    rw [show γ s = γ.toRingHom s from rfl, this, hq2, map_zero]

theorem gaussField_ev_comp_of_semilinearAut {γ : G.CC ≃+* G.CC} (h : IsIsometricSemilinearAut G γ) (π : G.De → G.De)
    (hπ : ∀ τ a, γ ((π τ).1 a) = τ.1 (γ a)) (Q : G.De → Prop) (hQ : G.HoldsOnOpenGaussSubgroup Q) : G.HoldsOnOpenGaussSubgroup fun τ => Q (π τ) := by
  classical
  obtain ⟨S, hS, hQS⟩ := hQ
  refine ⟨S.image γ, fun s hs => ?_, fun τ hτ => hQS (π τ) fun s hs => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hs
    exact isAlgebraicOverSubfield_isometricSemilinearAut h b (hS b hb)
  · apply γ.injective
    rw [hπ, hτ (γ s) (Finset.mem_image_of_mem _ hs)]

theorem genOver_map_semilinearAut {γ : G.CC ≃+* G.CC} (h : IsIsometricSemilinearAut G γ) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) : GaussFieldAbelConverse.GenOver G.FF (L.map γ.toRingHom) (γ x0) (F.map γ.toRingHom) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hL
  have hn : ∀ a, ‖γ a‖ = ‖a‖ := by obtain ⟨σ, hn, -, -⟩ := h; exact hn
  refine ⟨h1.map _, fun n => ?_, ?_, fun q hq0 hq1 hq2 => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact ⟨isometricSemilinearAut_mem_FF h _ (h2 n).1, by rw [show γ.toRingHom (F.coeff n) = γ (F.coeff n) from rfl, hn]; exact (h2 n).2⟩
  · rw [Polynomial.eval_map]
    have := Polynomial.eval₂_at_apply (p := F) γ.toRingHom x0
    rw [show γ x0 = γ.toRingHom x0 from rfl, this, h3, map_zero]
  · rw [Polynomial.natDegree_map_eq_of_injective γ.injective]
    have hq' : (q.map γ.symm.toRingHom).natDegree = q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective γ.symm.injective q
    rw [← hq']
    refine h4 _ ((Polynomial.map_ne_zero_iff γ.symm.injective).2 hq0) (fun n => ?_) ?_
    · rw [Polynomial.coeff_map]
      exact isometricSemilinearAut_mem_FF (isIsometricSemilinearAut_symm h) _ (hq1 n)
    · rw [Polynomial.eval_map]
      have := Polynomial.eval₂_at_apply (p := q) γ.symm.toRingHom (γ x0)
      rw [show γ.symm.toRingHom (γ x0) = x0 from γ.symm_apply_apply x0] at this
      rw [this, hq2, map_zero]
  · rw [h5, RingHom.map_field_closure, Set.image_union, Set.image_singleton]
    congr 2
    ext c
    refine ⟨?_, fun hc => ⟨γ.symm c, isometricSemilinearAut_mem_FF (isIsometricSemilinearAut_symm h) c hc, γ.apply_symm_apply c⟩⟩
    rintro ⟨b, hb, rfl⟩
    exact isometricSemilinearAut_mem_FF h b hb

end
end AbsoluteGrothendieck.CrossedProductTowers.OM

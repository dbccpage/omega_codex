import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.UnramifiedTwist
set_option autoImplicit false
open LocalCorrespondence
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneUnramifiedTwist
open LocalCorrespondence.LF Matrix
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem toLin'_ext {A B : Matrix (Fin n) (Fin m) ℂ} (h : ∀ a, A *ᵥ a = B *ᵥ a) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext h)

theorem schur (V : WD x n) (hV : V.Irr) (P : LocalCorrespondence.Mat n) (hP : ∀ w, P * V.ρ w = V.ρ w * P) :
    ∃ c : ℂ, P = c • (1 : LocalCorrespondence.Mat n) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hV.1⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue P.mulVecLin
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  have hS := hV.2 (Module.End.eigenspace P.mulVecLin c) (fun w a ha => by
    rw [Module.End.mem_eigenspace_iff] at ha ⊢
    simp only [Matrix.mulVecLin_apply] at ha ⊢
    rw [Matrix.mulVec_mulVec, hP w, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul])
  rcases hS with h | h
  · exact absurd (h ▸ hv.1 : v ∈ (⊥ : Submodule ℂ (Fin n → ℂ))) (by simpa using hv.2)
  · apply toLin'_ext; intro a
    have : a ∈ Module.End.eigenspace P.mulVecLin c := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at this
    rw [this, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem N_eq_zero (V : WD x n) (hV : V.Irr) : V.N = 0 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hV.1⟩⟩
  have hS := hV.2 (LinearMap.ker V.N.mulVecLin) (fun w a ha => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha ⊢
    have hr := V.rel w
    have hne := nrm_ne 1 w
    have : V.N * V.ρ w = (nrm 1 w)⁻¹ • (V.ρ w * V.N) := by
      rw [hr, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [Matrix.mulVec_mulVec, this, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero, smul_zero])
  rcases hS with h | h
  · exfalso
    have hinj : Function.Injective V.N.mulVecLin := by
      rw [← LinearMap.ker_eq_bot]; exact h
    have hu : IsUnit V.N := Matrix.mulVec_injective_iff_isUnit.1 hinj
    obtain ⟨k, hk⟩ := V.nil
    have : IsUnit (V.N ^ k) := hu.pow k
    rw [hk] at this
    exact not_isUnit_zero this
  · apply toLin'_ext; intro a
    have : a ∈ LinearMap.ker V.N.mulVecLin := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    rw [this, Matrix.zero_mulVec]

theorem finite_I (ρ : x.W →* LocalCorrespondence.Mat n) (hρ : IsOpen {w | ρ w = 1}) :
    (ρ '' {w | deg w = 0}).Finite := by
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 hρ
  have h1 : ((1 : x.W) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) ∈ O := by
    have : (1 : x.W) ∈ ((↑) : x.W → _) ⁻¹' O := by rw [hOe]; simp
    simpa using this
  obtain ⟨u, v, hu, hv, hu1, hv1, huv⟩ := isOpen_prod_iff.1 hO 1 1 h1
  obtain ⟨V₁, hV₁o, hV₁1, hV₁⟩ := exists_open_nhds_one_mul_subset (hu.mem_nhds hu1)
  set V₂ := V₁ ∩ V₁⁻¹
  have hV₂o : IsOpen V₂ := hV₁o.inter hV₁o.inv
  have hV₂ : ∀ a b, a ∈ V₂ → b ∈ V₂ → a⁻¹ * b ∈ u := fun a b ha hb =>
    hV₁ (Set.mul_mem_mul (by simpa using ha.2) hb.1)
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates (K := Set.univ) isCompact_univ
    (V := V₂) ⟨1, by rw [hV₂o.interior_eq]; exact ⟨hV₁1, by simpa using hV₁1⟩⟩
  classical
  let h : (x.Kb ≃ₐ[x.K] x.Kb) → LocalCorrespondence.Mat n := fun g =>
    if hg : ∃ w : x.W, deg w = 0 ∧ g * w.1.1 ∈ V₂ then ρ hg.choose else 0
  refine (t.finite_toSet.image h).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  have hwm : w.1.1 ∈ ⋃ g ∈ t, (fun y => g * y) ⁻¹' V₂ := ht (Set.mem_univ _)
  simp only [Set.mem_iUnion, Set.mem_preimage] at hwm
  obtain ⟨g, hgt, hg⟩ := hwm
  refine ⟨g, hgt, ?_⟩
  have hex : ∃ w : x.W, deg w = 0 ∧ g * w.1.1 ∈ V₂ := ⟨w, hw, hg⟩
  simp only [h, dif_pos hex]
  obtain ⟨hd, hm⟩ := hex.choose_spec
  set w' := hex.choose
  have hker : w'⁻¹ * w ∈ ρ.ker := by
    rw [MonoidHom.mem_ker]
    have hmem : (((w'⁻¹ * w : x.W)) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) ∈ O := by
      apply huv
      refine ⟨?_, ?_⟩
      · have := hV₂ _ _ hm hg
        simpa [mul_assoc] using this
      · have e1 : (w' : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).2 = 1 := by
          have := hd; simp only [deg_eq] at this
          exact this
        have e2 : (w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).2 = 1 := by
          have := hw; simp only [Set.mem_setOf_eq, deg_eq] at this
          exact this
        simpa [e1, e2] using hv1
    have : w'⁻¹ * w ∈ ((↑) : x.W → _) ⁻¹' O := hmem
    rw [hOe] at this
    exact this
  rw [MonoidHom.mem_ker] at hker
  rw [show w = w' * (w'⁻¹ * w) by group, map_mul, hker, mul_one]

end ArtinGaloisProofs.WeilDeligneUnramifiedTwist

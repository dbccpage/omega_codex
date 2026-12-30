import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.SemilinearEmbedding

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MvPolynomial

variable {p : ℕ} [Fact p.Prime] {g g' : ℕ} (G : GaussField₂ p g) (G' : GaussField₂ p g')

theorem emb_R (σ : padicAbsGaloisGroup p) (N : Matrix (Fin g') (Fin g) ℂ_[p])
    (N' : Matrix (Fin g) (Fin g') ℂ_[p]) (hN : ∀ l k, ‖N l k‖ ≤ 1) (hN' : ∀ k l, ‖N' k l‖ ≤ 1)
    (h : N' * N = 1) : ∃ φ : G.CC →+* G'.CC, (∀ c, ‖φ c‖ = ‖c‖) ∧
      ∀ P, φ (eval₂ G.io G.θ P) = eval₂ (G'.io.comp (galoisExtendCompletion σ)) (thetaLinearCombination G' N) P := by
  have hE : Function.Injective (eval₂Hom G.io G.θ) := by
    rw [injective_iff_map_eq_zero]; intro P hP
    apply eq_zero_of_gaussNorm_eq_zero; rw [← norm_eval2_theta_eq_coeffSupNormCp G, ← coe_eval₂Hom, hP, norm_zero]
  have hE' : Function.Injective (eval₂Hom (G'.io.comp (galoisExtendCompletion σ)) (thetaLinearCombination G' N)) := by
    rw [injective_iff_map_eq_zero]; intro P hP
    apply eq_zero_of_gaussNorm_eq_zero; rw [← norm_eval2_twist_thetaLinearCombination G G' σ N N' hN hN' h, ← coe_eval₂Hom, hP, norm_zero]
  let R := FractionRing (MvPolynomial (Fin g) ℂ_[p])
  let iR : R →+* G.CC := IsFractionRing.lift hE
  let jR : R →+* G'.CC := IsFractionRing.lift hE'
  have hi : ∀ P, iR (algebraMap _ R P) = eval₂ G.io G.θ P := fun P => IsFractionRing.lift_algebraMap hE P
  have hj : ∀ P, jR (algebraMap _ R P) = eval₂ (G'.io.comp (galoisExtendCompletion σ)) (thetaLinearCombination G' N) P := fun P =>
    IsFractionRing.lift_algebraMap hE' P
  have hn : ∀ r : R, ‖jR r‖ = ‖iR r‖ := fun r => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) ℂ_[p]) r
    rw [map_div₀, map_div₀, hi, hi, hj, hj, norm_div, norm_div, norm_eval2_theta_eq_coeffSupNormCp, norm_eval2_theta_eq_coeffSupNormCp,
      norm_eval2_twist_thetaLinearCombination G G' σ N N' hN hN' h, norm_eval2_twist_thetaLinearCombination G G' σ N N' hN hN' h]
  let T := iR.fieldRange
  let e := iR.rangeRestrictFieldEquiv
  let φT : T →+* G'.CC := jR.comp e.symm.toRingHom
  have hφT : ∀ t : T, ‖φT t‖ = ‖(t : G.CC)‖ := fun t => by
    change ‖jR (e.symm t)‖ = _
    rw [hn]; congr 1; exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply iR t
  have hT : Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ) = T := by
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro _ (hc | ⟨k, rfl⟩)
      · obtain ⟨a, rfl⟩ := (G.memIffMemRangeEmbedding _).1 hc
        exact ⟨algebraMap _ R (C a), by rw [hi, eval₂_C]⟩
      · exact ⟨algebraMap _ R (X k), by rw [hi, eval₂_X]⟩
    · change iR.fieldRange ≤ _
      rw [IsFractionRing.lift_fieldRange, Subfield.closure_le]
      rintro _ ⟨P, rfl⟩
      set S := Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ)
      change eval₂ G.io G.θ P ∈ S
      rw [eval₂_eq']
      exact S.sum_mem fun m _ => S.mul_mem
        (Subfield.subset_closure (Or.inl ((G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)))
        (S.prod_mem fun i _ => S.pow_mem (Subfield.subset_closure (Or.inr ⟨i, rfl⟩)) _)
  have hFF : (G.FF : Set G.CC) = closure (T : Set G.CC) := by rw [G.FF_eq, hT]
  obtain ⟨ψ, hψ, hψT⟩ := exists_isometric_extension_closure T G.FF hFF φT hφT
  have hFFc : IsClosed (G.FF : Set G.CC) := by rw [hFF]; exact isClosed_closure
  obtain ⟨φ, hφ, hφψ⟩ := exists_isometric_extension_algebraic (p := p) G.FF ψ G.norm_p hFFc G.dense hψ
  refine ⟨φ, hφ, fun P => ?_⟩
  have hmT : eval₂ G.io G.θ P ∈ T := ⟨algebraMap _ R P, hi P⟩
  have hmF : eval₂ G.io G.θ P ∈ G.FF := by
    change _ ∈ (G.FF : Set G.CC); rw [hFF]; exact subset_closure hmT
  have h1 : φ (eval₂ G.io G.θ P) = ψ ⟨_, hmF⟩ := hφψ ⟨_, hmF⟩
  have h2 : ψ ⟨_, hmF⟩ = φT ⟨_, hmT⟩ := hψT ⟨_, hmT⟩ hmF
  have he : (⟨_, hmT⟩ : T) = e (algebraMap _ R P) := Subtype.ext (hi P).symm
  rw [h1, h2, he]
  change jR (e.symm (e _)) = _
  rw [RingEquiv.symm_apply_apply, hj]

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings

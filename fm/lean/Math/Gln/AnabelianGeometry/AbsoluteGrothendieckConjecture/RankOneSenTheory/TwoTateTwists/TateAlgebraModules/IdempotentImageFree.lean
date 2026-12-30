import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.TateAlgebraModules.RescaleRadius

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U.TateAlgebraModules

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

theorem free_pid {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {m : ℕ}
    (e : Matrix (Fin m) (Fin m) R) (he : e * e = e) :
    ∃ (k : ℕ) (P : Matrix (Fin m) (Fin k) R) (Q : Matrix (Fin k) (Fin m) R), Q * P = 1 ∧ P * Q = e := by
  classical
  set W := LinearMap.range e.mulVecLin
  set B := Module.finBasis R W
  have hfix : ∀ w ∈ W, e.mulVec w = w := by
    rintro _ ⟨y, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, he]
  have hcol : ∀ i, (fun r => e r i) ∈ W := fun i => ⟨Pi.single i 1, by
    funext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have hlin : ∀ c : Fin m → R, ∑ i, c i • (⟨fun r => e r i, hcol i⟩ : W) = ⟨e.mulVec c, ⟨c, rfl⟩⟩ := by
    intro c
    apply Subtype.ext
    funext r
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨Module.finrank R W, Matrix.of fun i a => (B a : Fin m → R) i,
    Matrix.of fun a i => B.repr ⟨fun r => e r i, hcol i⟩ a, ?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h1 := hlin (B b : Fin m → R)
    have h2 : (⟨e.mulVec (B b : Fin m → R), ⟨_, rfl⟩⟩ : W) = B b := Subtype.ext (hfix _ (B b).2)
    rw [h2] at h1
    have h3 := congrArg (fun v => B.repr v a) h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self] at h3
    rw [Finsupp.single_apply] at h3
    rw [Matrix.one_apply]
    have hs : (if a = b then (1 : R) else 0) = if b = a then 1 else 0 := by
      by_cases h : a = b <;> simp [h, eq_comm]
    rw [hs, ← h3]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · ext i l
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h1 := B.sum_repr ⟨fun r => e r l, hcol l⟩
    have h2 := congrArg (fun v : W => (v : Fin m → R) i) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]

instance isDomain_mvPowerSeries_fin_one : IsDomain (MvPowerSeries (Fin 1) F) := NoZeroDivisors.to_isDomain _

theorem isPrincipalIdealRing_tateAlgebra_of_norm_eq (c : F) {ρ : ℝ} (hc : ‖c‖ = ρ) (hρ : 0 < ρ) :
    IsPrincipalIdealRing (polyradiusTateAlgebra F 1 (fun _ => ρ)) := by
  have := AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.R1_pid F
  exact IsPrincipalIdealRing.of_surjective (tateRescaleEquiv c hc hρ).symm.toRingHom
    (tateRescaleEquiv c hc hρ).symm.surjective

theorem tateAlgebra_idempotent_matrix_image_free (c : F) {ρ : ℝ} (hc : ‖c‖ = ρ) (hρ : 0 < ρ) {m : ℕ}
    (e : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin 1) F))
    (hmem : ∀ i l, e i l ∈ polyradiusTateAlgebra F 1 (fun _ => ρ)) (he : e * e = e) :
    ∃ (k : ℕ) (P : Matrix (Fin m) (Fin k) (MvPowerSeries (Fin 1) F))
      (Q : Matrix (Fin k) (Fin m) (MvPowerSeries (Fin 1) F)),
      (∀ i l, P i l ∈ polyradiusTateAlgebra F 1 (fun _ => ρ)) ∧ (∀ i l, Q i l ∈ polyradiusTateAlgebra F 1 (fun _ => ρ)) ∧
        Q * P = 1 ∧ P * Q = e := by
  have := isPrincipalIdealRing_tateAlgebra_of_norm_eq c hc hρ
  set S := polyradiusTateAlgebra F 1 (fun _ => ρ)
  let eR : Matrix (Fin m) (Fin m) S := Matrix.of fun i l => ⟨e i l, hmem i l⟩
  have hmap : eR.map S.subtype = e := by ext i l; rfl
  have heR : eR * eR = eR := by
    apply Matrix.map_injective (f := S.subtype) Subtype.val_injective
    show (eR * eR).map S.subtype = eR.map S.subtype
    rw [Matrix.map_mul, hmap, he]
  obtain ⟨k, P, Q, hQP, hPQ⟩ := free_pid eR heR
  refine ⟨k, P.map S.subtype, Q.map S.subtype, fun i l => (P i l).2, fun i l => (Q i l).2, ?_, ?_⟩
  · rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, hPQ, hmap]

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U.TateAlgebraModules

import Gln.ArtinConjecture.GaloisFields.Families.PatchedEigenspace.FieldExtensionLemmas
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FieldExtensionEigenCoefficients

section sub
variable {K : Type} [Field K]

theorem sub_pow {m m0 : ℕ} (A : Matrix (Fin m0) (Fin m0) K) (e : Fin m ≃ Fin m0) (s : K) (k : ℕ) :
    (A.submatrix e e - s • (1 : Matrix (Fin m) (Fin m) K)) ^ k = ((A - s • 1) ^ k).submatrix e e := by
  have h : ∀ M : Matrix (Fin m0) (Fin m0) K, Matrix.reindexAlgEquiv K K e.symm M = M.submatrix e e := fun M => by
    simp [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  calc (A.submatrix e e - s • (1 : Matrix (Fin m) (Fin m) K)) ^ k
      = (Matrix.reindexAlgEquiv K K e.symm (A - s • 1)) ^ k := by rw [map_sub, map_smul, map_one, h]
    _ = Matrix.reindexAlgEquiv K K e.symm ((A - s • 1) ^ k) := (map_pow _ _ _).symm
    _ = _ := h _

theorem range_sub {a b a0 b0 : ℕ} (M : Matrix (Fin a0) (Fin b0) K) (e1 : Fin a ≃ Fin a0) (e0 : Fin b ≃ Fin b0)
    (v : Fin a0 → K) : (v ∘ e1) ∈ LinearMap.range (M.submatrix e1 e0).mulVecLin ↔ v ∈ LinearMap.range M.mulVecLin := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z ∘ e0.symm, ?_⟩
    funext j
    have := congrFun hz (e1.symm j)
    simp only [Matrix.mulVecLin_apply, Matrix.submatrix_mulVec_equiv, Function.comp_apply,
      Equiv.apply_symm_apply] at this
    simpa [Matrix.mulVecLin_apply] using this
  · rintro ⟨z, hz⟩
    refine ⟨z ∘ e0, ?_⟩
    funext j
    simp only [Matrix.mulVecLin_apply, Matrix.submatrix_mulVec_equiv, Function.comp_apply]
    rw [← hz]
    simp [Function.comp_def]
end sub

section fam
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {n : ℕ} {L : Type} [Field L]

theorem ev_apply (f : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* L) (t : ArtinGalois.Fam.bT D c) : (f.comp (ArtinGalois.Fam.evN n)) t = f (t n) := rfl

theorem rankAtPoint_comp_evalLevel (f : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* L) (rk : ℕ → ℕ) : ArtinGalois.Fam.rankAtPoint (f.comp (ArtinGalois.Fam.evN n)) rk = rk n := by
  have key : ∀ r, (f.comp (ArtinGalois.Fam.evN n)) (ArtinGalois.Fam.ind {m | rk m = r}) = 1 ↔ rk n = r := by
    intro r
    have e : (f.comp (ArtinGalois.Fam.evN n)) (ArtinGalois.Fam.ind {m | rk m = r}) = f ((ArtinGalois.Fam.ind {m | rk m = r}).at n) := rfl
    rw [e]
    simp only [ArtinGalois.Fam.bT.at, ArtinGalois.Fam.ind]
    split_ifs with h
    · simp only [map_one, true_iff]
      exact h
    · simp only [map_zero, zero_ne_one, false_iff]
      exact h
  unfold ArtinGalois.Fam.rankAtPoint
  have hex : ∃ r, (f.comp (ArtinGalois.Fam.evN n)) (ArtinGalois.Fam.ind {m | rk m = r}) = 1 := ⟨rk n, (key _).2 rfl⟩
  rw [dif_pos hex, Nat.find_eq_iff]
  refine ⟨(key _).2 rfl, fun k hk h => ?_⟩
  have := (key k).1 h
  omega

theorem matrixAtPoint_comp_evalLevel (f : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* L) {rk rk' : ℕ → ℕ}
    (M : ∀ m, Matrix (Fin (rk' m)) (Fin (rk m)) (ArtinGalois.Fam.LevelWeightDiamondAlgebra D c m)) :
    ArtinGalois.Fam.matrixFamilyAtPoint (f.comp (ArtinGalois.Fam.evN n)) M = ((M n).map (f.comp (algebraMap _ (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n)))).submatrix
      (finCongr (rankAtPoint_comp_evalLevel f rk')) (finCongr (rankAtPoint_comp_evalLevel f rk)) := by
  ext a b
  have ha : a.val < rk' n := (rankAtPoint_comp_evalLevel f rk') ▸ a.2
  have hb : b.val < rk n := (rankAtPoint_comp_evalLevel f rk) ▸ b.2
  have e : ArtinGalois.Fam.matrixFamilyAtPoint (f.comp (ArtinGalois.Fam.evN n)) M a b = f (ArtinGalois.Fam.bT.at (show ArtinGalois.Fam.bT D c from fun m =>
      if h : a.val < rk' m ∧ b.val < rk m then algebraMap _ _ (M m ⟨a, h.1⟩ ⟨b, h.2⟩) else 0) n) := rfl
  rw [e]
  simp only [ArtinGalois.Fam.bT.at]
  rw [dif_pos ⟨ha, hb⟩]
  rfl

theorem beta_eq (D : ArtinGalois.Fam.Datum J) : D.β = ArtinGalois.Z.deg D.K D.N := by
  have : IsTotallyComplex D.K := by
    let _ : Algebra J.E D.K := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra
    exact isTotallyComplex_of_algebra J.E D.K
  unfold ArtinGalois.Fam.Datum.β ArtinGalois.Z.deg
  rw [IsTotallyComplex.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
  obtain ⟨t, ht⟩ : 2 ∣ D.N * (D.N - 1) := (Nat.even_mul_pred_self _).two_dvd
  rw [ht, Nat.mul_div_cancel_left _ two_pos,
    show 2 * t * (2 * InfinitePlace.nrComplexPlaces D.K) = 4 * (InfinitePlace.nrComplexPlaces D.K * t) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]
end fam
end ArtinGaloisProofs.FieldExtensionEigenCoefficients

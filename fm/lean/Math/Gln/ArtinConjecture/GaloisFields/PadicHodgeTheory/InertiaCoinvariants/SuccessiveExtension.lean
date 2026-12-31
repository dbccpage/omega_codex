import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.InertiaCoinvariants.Reindexing
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.InertiaCoinvariants.SocleAdaptedBasis
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data Matrix Module IsLocalRing

noncomputable section
namespace ArtinGaloisProofs.ArtinianInertiaCoinvariants
variable {p : ℕ} [Fact p.Prime]

def rl (F : LocalLiftingRing.Cf p) {A : Type} [CommRing A] [Algebra F A] {m ℓ : ℕ} (b : Basis (Fin ℓ) F A) :
    Matrix (Fin m) (Fin m) A →+* Matrix (Fin (m * ℓ)) (Fin (m * ℓ)) (PadicAlgClosure p) :=
  ((algebraMap F (PadicAlgClosure p)).mapMatrix.comp (reindexAlgEquiv F F finProdFinEquiv).toRingEquiv.toRingHom).comp
    (blkHom b)

theorem restrictScalarsMatrix_apply₇ (F : LocalLiftingRing.Cf p) {A : Type} [CommRing A] [Algebra F A] {m ℓ : ℕ} (b : Basis (Fin ℓ) F A)
    (M : Matrix (Fin m) (Fin m) A) (i j : Fin m) (a c : Fin ℓ) :
    rl F b M (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) = ((Algebra.leftMulMatrix b (M i j) a c : F) : PadicAlgClosure p) := by
  simp [rl, blkHom, blk]

theorem real_of {F : LocalLiftingRing.Cf p} {A : Type} [CommRing A] [Algebra F A] {m ℓ : ℕ} (b : Basis (Fin ℓ) F A)
    (H : Subgroup (Γ p)) (W : Γ p → GL (Fin m) A) (σ : LocalGaloisMatrixFunction p (m * ℓ))
    (h : ∀ g ∈ H, ∀ i j a c, (σ g).val (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) =
      ((Algebra.leftMulMatrix b ((W g).val i j) a c : F) : PadicAlgClosure p)) :
    ∀ g ∈ H, (σ g).val = rl F b (W g).val := by
  intro g hg
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [h g hg, restrictScalarsMatrix_apply₇]

theorem exists_rl_eq_conj_of_basis_change (F : LocalLiftingRing.Cf p) {A : Type} [CommRing A] [Algebra F A] {m ℓ : ℕ} (b B : Basis (Fin ℓ) F A) :
    ∃ Y : GL (Fin (m * ℓ)) (PadicAlgClosure p), ∀ M : Matrix (Fin m) (Fin m) A, rl F B M = Y.val * rl F b M * Y⁻¹.val := by
  let K : Matrix (Fin ℓ) (Fin ℓ) F → Matrix (Fin (m * ℓ)) (Fin (m * ℓ)) (PadicAlgClosure p) := fun P =>
    (algebraMap F (PadicAlgClosure p)).mapMatrix (reindex finProdFinEquiv finProdFinEquiv (kr P))
  have hK : ∀ P Q, K P * K Q = K (P * Q) := fun P Q => by
    simp only [K, ← RingHom.map_mul, ← reindexAlgEquiv_apply (R := F) (A := F), ← map_mul, kroneckerOne_mul]
  have h1 : ∀ P Q : Matrix (Fin ℓ) (Fin ℓ) F, P * Q = 1 → K P * K Q = 1 := fun P Q e => by
    rw [hK, e]
    simp only [K, kroneckerOne_one]
    simp only [reindex_apply, submatrix_one_equiv, RingHom.mapMatrix_apply]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨⟨K (B.toMatrix b), K (b.toMatrix B), h1 _ _ (Basis.toMatrix_mul_toMatrix_flip _ _),
    h1 _ _ (Basis.toMatrix_mul_toMatrix_flip _ _)⟩, fun M => ?_⟩
  change rl F B M = K (B.toMatrix b) * rl F b M * K (b.toMatrix B)
  rw [show rl F b M = (algebraMap F (PadicAlgClosure p)).mapMatrix (reindex finProdFinEquiv finProdFinEquiv (blk b M)) from rfl,
    show rl F B M = (algebraMap F (PadicAlgClosure p)).mapMatrix (reindex finProdFinEquiv finProdFinEquiv (blk B M)) from rfl,
    blk_change B b M]
  simp only [K, ← RingHom.map_mul, ← reindexAlgEquiv_apply (R := F) (A := F), ← map_mul]

theorem zero_dim (hWD : ArtinGalois.AutomorphyLiftingGlobalData.PotCrystallineHasWeilDeligne) (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p 0) (hc : IsCrystallineRep H U) :
    Slopes H U 0 ∧ ∀ γ, HasHodgeTateWeightMultiset H U γ 0 := by
  refine ⟨?_, fun γ i => ?_⟩
  · obtain ⟨r, hr⟩ := hWD p 0 H H U hc.1 le_rfl hc
    refine ⟨r, 0, hr, fun γ _ f _ _ => ?_⟩
    simp [Matrix.charpoly]
  · simp only [Multiset.count_zero]
    exact (Module.finrank_zero_of_subsingleton).symm

def eS (m ℓ' : ℕ) : Fin m ⊕ Fin m × Fin ℓ' ≃ Fin m × Fin (ℓ' + 1) where
  toFun := Sum.elim (fun i => (i, Fin.last ℓ')) (fun x => (x.1, x.2.castSucc))
  invFun := fun x => Fin.lastCases (Sum.inl x.1) (fun c => Sum.inr (x.1, c)) x.2
  left_inv := by rintro (i | ⟨i, c⟩) <;> simp
  right_inv := by
    rintro ⟨i, a⟩
    induction a using Fin.lastCases <;> simp

def eB (m ℓ' : ℕ) : Fin (m * (ℓ' + 1)) ≃ Fin (m + m * ℓ') :=
  finProdFinEquiv.symm.trans ((eS m ℓ').symm.trans
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv))

theorem eB_symm_inl_eq_last (m ℓ' : ℕ) (i : Fin m) :
    (eB m ℓ').symm (finSumFinEquiv (Sum.inl i)) = finProdFinEquiv (i, Fin.last ℓ') := by
  simp [eB, eS]

theorem eB_symm_inr_eq_castSucc (m ℓ' : ℕ) (i : Fin m) (c : Fin ℓ') :
    (eB m ℓ').symm (finSumFinEquiv (Sum.inr (finProdFinEquiv (i, c)))) = finProdFinEquiv (i, c.castSucc) := by
  simp [eB, eS]

end ArtinGaloisProofs.ArtinianInertiaCoinvariants

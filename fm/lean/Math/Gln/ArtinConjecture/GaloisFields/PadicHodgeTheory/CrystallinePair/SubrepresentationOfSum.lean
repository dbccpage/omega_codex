import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.CrystallineScalarChange

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc
noncomputable section
namespace ArtinGaloisProofs.PairCrystallineBlockSum
variable {p : ℕ} [Fact p.Prime]

def generalLinearBlockSum {R : Type} [CommRing R] {a b : ℕ} (X : GL (Fin a) R) (Y : GL (Fin b) R) : GL (Fin (a + b)) R where
  val := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X.val 0 0 Y.val)
  inv := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X⁻¹.val 0 0 Y⁻¹.val)
  val_inv := by
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  inv_val := by
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

theorem blockSum_mul₆ {R : Type} [CommRing R] {a b : ℕ} (X X' : GL (Fin a) R) (Y Y' : GL (Fin b) R) :
    generalLinearBlockSum (X * X') (Y * Y') = generalLinearBlockSum X Y * generalLinearBlockSum X' Y' := by
  ext : 1
  simp [generalLinearBlockSum, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]


theorem crys_of_eq_bsum {a b : ℕ} {H : Subgroup (PadicHodge.Γ p)} {σ₁ : PadicHodge.LRep p a} {σ₂ : PadicHodge.LRep p b}
    {τ : PadicHodge.LRep p (a + b)} (e : ∀ g ∈ H, τ g = generalLinearBlockSum (σ₁ g) (σ₂ g)) (h₁ : PadicHodge.Crys H σ₁)
    (h₂ : PadicHodge.Crys H σ₂) : PadicHodge.Crys H τ := by
  obtain ⟨⟨o, m₁, c₁⟩, W₁, hW₁⟩ := h₁
  obtain ⟨⟨-, m₂, c₂⟩, W₂, hW₂⟩ := h₂
  refine ⟨⟨o, fun x hx y hy => ?_, ?_⟩, generalLinearBlockSum W₁ W₂, fun g hg => ?_⟩
  · rw [e _ (H.mul_mem hx hy), e x hx, e y hy, m₁ x hx y hy, m₂ x hx y hy, blockSum_mul₆]
  · have hc : Continuous (fun M : Matrix (Fin a) (Fin a) (PadicHodge.Qp p) × Matrix (Fin b) (Fin b) (PadicHodge.Qp p) =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M.1 0 0 M.2)) :=
      (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).matrix_reindex _ _
    exact (hc.comp_continuousOn (c₁.prodMk c₂)).congr fun g hg => by
      show (τ g).val = _
      rw [e g hg]; rfl
  · have e1 := hW₁ g hg
    have e2 := hW₂ g hg
    simp only [PadicHodge.act] at e1 e2 ⊢
    rw [e g hg]
    show (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (σ₁ g).val 0 0 (σ₂ g).val)).map _ *
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks W₁.val 0 0 W₂.val)).map _ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks W₁.val 0 0 W₂.val)
    rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, ← Matrix.submatrix_map,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_map, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    simp [e1, e2]

section
variable {E : Cf p} {B C₁ C₂ : Type} [CommRing B] [Algebra E B] [CommRing C₁] [Algebra E C₁]
  [CommRing C₂] [Algebra E C₂]

theorem restrictScalars_matrix_eq {C : Type} [CommRing C] [Algebra E C] {n m : ℕ} (b : Module.Basis (Fin m) E C)
    (σ : Matrix (Fin (n * m)) (Fin (n * m)) (Ql p)) (X : Matrix (Fin n) (Fin n) C)
    (h : ∀ i j a c, σ (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) =
      ((Algebra.leftMulMatrix b (X i j) a c : E) : Ql p)) :
    σ = (LinearMap.toMatrix (ArtinGaloisProofs.KisinCrystallineQuotient.piTensorBasis n b) (ArtinGaloisProofs.KisinCrystallineQuotient.piTensorBasis n b)
      ((Matrix.toLin' X).restrictScalars E)).map (algebraMap E (Ql p)) := by
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [h, Matrix.map_apply, ← ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrix, ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrix_apply]; rfl

theorem crystalline_of_embedding_prod {n : ℕ} [FiniteDimensional E B] {H : Subgroup (DworkFamily.St.Γ p)}
    {ρ₁ : DworkFamily.St.Γ p → GL (Fin n) C₁} {ρ₂ : DworkFamily.St.Γ p → GL (Fin n) C₂} {ρ : DworkFamily.St.Γ p → GL (Fin n) B}
    (f₁ : B →ₐ[E] C₁) (f₂ : B →ₐ[E] C₂) (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y)
    (e₁ : ∀ g ∈ H, (ρ₁ g).val = (ρ g).val.map f₁) (e₂ : ∀ g ∈ H, (ρ₂ g).val = (ρ g).val.map f₂)
    (h₁ : IsCrystallineOverFiniteAlgebra E C₁ H ρ₁) (h₂ : IsCrystallineOverFiniteAlgebra E C₂ H ρ₂) : IsCrystallineOverFiniteAlgebra E B H ρ := by
  obtain ⟨m₁, b₁, σ₁, hσ₁, hf₁⟩ := h₁
  obtain ⟨m₂, b₂, σ₂, hσ₂, hf₂⟩ := h₂
  let bB := Module.finBasis E B
  let Φ : Matrix (Fin n) (Fin n) B →* Matrix (Fin (n * Module.finrank E B)) (Fin (n * Module.finrank E B)) (Ql p) :=
    (RingHom.mapMatrix (algebraMap E (Ql p))).toMonoidHom.comp (ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrixHom₃ bB)
  let σ : DworkFamily.St.LocalGaloisMatrixFunction p (n * Module.finrank E B) := fun g => Units.map Φ (ρ g)
  have hσ : ∀ g i j a c, (σ g).val (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) =
      ((Algebra.leftMulMatrix bB ((ρ g).val i j) a c : E) : Ql p) := fun g i j a c => by
    show (algebraMap E (Ql p)) (ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrix bB (ρ g).val _ _) = _
    rw [ArtinGaloisProofs.KisinCrystallineQuotient.restrictScalarsMatrix_apply]; rfl
  refine ⟨_, bB, σ, ?_, fun g _ i j a c => hσ g i j a c⟩
  let τ : DworkFamily.St.LocalGaloisMatrixFunction p (n * m₁ + n * m₂) := fun g => generalLinearBlockSum (σ₁ g) (σ₂ g)
  have cτ : PadicHodge.Crys H τ := crys_of_eq_bsum (fun _ _ => rfl) hσ₁ hσ₂
  let bb₁ := ArtinGaloisProofs.KisinCrystallineQuotient.piTensorBasis n b₁
  let bb₂ := ArtinGaloisProofs.KisinCrystallineQuotient.piTensorBasis n b₂
  let bbB := ArtinGaloisProofs.KisinCrystallineQuotient.piTensorBasis n bB
  let bV := bb₁.prod bb₂
  let Fl : (Fin n → B) →ₗ[E] (Fin n → C₁) × (Fin n → C₂) :=
    (f₁.toLinearMap.compLeft (Fin n)).prod (f₂.toLinearMap.compLeft (Fin n))
  have inj : LinearMap.ker Fl = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun v v' h => funext fun i => hf _ _ ?_ ?_
    · exact congrFun (congrArg (fun x : (Fin n → C₁) × (Fin n → C₂) => x.1) h) i
    · exact congrFun (congrArg (fun x : (Fin n → C₁) × (Fin n → C₂) => x.2) h) i
  obtain ⟨Gl, hG⟩ := LinearMap.exists_leftInverse_of_injective Fl inj
  let ι : Matrix (Fin (n * m₁ + n * m₂)) (Fin (n * Module.finrank E B)) (Ql p) :=
    ((LinearMap.toMatrix bbB bV Fl).map (algebraMap E (Ql p))).submatrix finSumFinEquiv.symm id
  let l : Matrix (Fin (n * Module.finrank E B)) (Fin (n * m₁ + n * m₂)) (Ql p) :=
    ((LinearMap.toMatrix bV bbB Gl).map (algebraMap E (Ql p))).submatrix id finSumFinEquiv.symm
  have hl : l * ι = 1 := by
    rw [Matrix.submatrix_mul_equiv _ _ id finSumFinEquiv.symm id, ← Matrix.map_mul, ← LinearMap.toMatrix_comp, hG,
      LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)]
    rfl
  refine (PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (ι := ι) (l := l) hl (fun g hg => ?_) (S := Set.univ) ⟨cτ, fun _ _ _ => trivial⟩).1
  have lin : ((Matrix.toLin' (ρ₁ g).val).restrictScalars E).prodMap ((Matrix.toLin' (ρ₂ g).val).restrictScalars E) ∘ₗ Fl =
      Fl ∘ₗ (Matrix.toLin' (ρ g).val).restrictScalars E := by
    refine LinearMap.ext fun v => ?_
    apply Prod.ext
    · funext i
      show ((ρ₁ g).val *ᵥ fun j => f₁ (v j)) i = f₁ (((ρ g).val *ᵥ v) i)
      rw [e₁ g hg]; exact (RingHom.map_mulVec f₁.toRingHom _ _ _).symm
    · funext i
      show ((ρ₂ g).val *ᵥ fun j => f₂ (v j)) i = f₂ (((ρ g).val *ᵥ v) i)
      rw [e₂ g hg]; exact (RingHom.map_mulVec f₂.toRingHom _ _ _).symm
  have eq := congrArg (fun M => M.map (algebraMap E (Ql p))) (congrArg (LinearMap.toMatrix bbB bV) lin)
  rw [LinearMap.toMatrix_comp bbB bV bV, LinearMap.toMatrix_comp bbB bbB bV,
    show LinearMap.toMatrix bV bV _ = _ from LinearMap.toMatrix_prodMap bb₁ bb₂ _ _] at eq
  simp only [Matrix.map_mul] at eq
  have t : (τ g).val = Matrix.submatrix ((Matrix.fromBlocks
      (LinearMap.toMatrix bb₁ bb₁ ((Matrix.toLin' (ρ₁ g).val).restrictScalars E)) 0 0
      (LinearMap.toMatrix bb₂ bb₂ ((Matrix.toLin' (ρ₂ g).val).restrictScalars E))).map (algebraMap E (Ql p)))
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    show Matrix.reindex _ _ (Matrix.fromBlocks (σ₁ g).val 0 0 (σ₂ g).val) = _
    rw [restrictScalars_matrix_eq b₁ _ _ (hf₁ g hg), restrictScalars_matrix_eq b₂ _ _ (hf₂ g hg), Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
    rfl
  have s : (σ g).val = (LinearMap.toMatrix bbB bbB ((Matrix.toLin' (ρ g).val).restrictScalars E)).map (algebraMap E (Ql p)) :=
    restrictScalars_matrix_eq bB _ _ (hσ g)
  rw [t, s, Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm id, eq]
  rfl
end

end ArtinGaloisProofs.PairCrystallineBlockSum

import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.UnramifiedTwist
set_option autoImplicit false
open LocalCorrespondence
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneUnramifiedTwist
open LocalCorrespondence.LF Matrix
variable {x : LocalCorrespondence.LF} {n m l : ℕ}

def BilinearMatrixLift (t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ) : Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] (Fin l → ℂ) where
  toFun Z := ∑ i, ∑ k, Z i k • t (Pi.single i 1) (Pi.single k 1)
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul]

theorem Th_apply (t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ) (Z : Matrix (Fin n) (Fin m) ℂ) :
    BilinearMatrixLift t Z = ∑ i, ∑ k, Z i k • t (Pi.single i 1) (Pi.single k 1) := rfl

theorem t_eq_Th (t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ) (a : Fin n → ℂ) (b : Fin m → ℂ) :
    t a b = BilinearMatrixLift t (Matrix.vecMulVec a b) := by
  have ha : a = ∑ i, a i • (Pi.single i 1 : Fin n → ℂ) := by
    ext j; simp [Pi.single_apply]
  have hb : b = ∑ k, b k • (Pi.single k 1 : Fin m → ℂ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [ha, hb]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Th_apply, Matrix.vecMulVec_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (b k)]

theorem Th_equiv (T : WD x l) (V : WD x n) (U' : WD x m)
    (t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ)
    (ht : ∀ a b w, T.ρ w *ᵥ t a b = t (V.ρ w *ᵥ a) (U'.ρ w *ᵥ b)) (w : x.W) (Z : Matrix (Fin n) (Fin m) ℂ) :
    T.ρ w *ᵥ BilinearMatrixLift t Z = BilinearMatrixLift t (V.ρ w * Z * (U'.ρ w)ᵀ) := by
  have e1 : ∀ Y : Matrix (Fin n) (Fin m) ℂ, T.ρ w *ᵥ BilinearMatrixLift t Y =
      ∑ i, ∑ k, Y i k • BilinearMatrixLift t (Matrix.vecMulVec (V.ρ w *ᵥ Pi.single i 1) (U'.ρ w *ᵥ Pi.single k 1)) := by
    intro Y
    rw [Th_apply, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, ht, t_eq_Th t]
  rw [e1]
  simp only [← map_smul, ← map_sum]
  congr 1
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mulVec_single, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, mul_one]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] 
  simp [mul_assoc]
  ring

theorem part3 (V : WD x n) (U U' : WD x m) (T : WD x l) (hd : U.IsDual U') (hten : V.IsTensorProductWD U' T) :
    ArtinGalois.Par.mult T 1 = ArtinGalois.EL.hom V U := by
  obtain ⟨hl, t, hsp, hT⟩ := hten
  subst hl
  set Θ := BilinearMatrixLift t
  have hsurj : Function.Surjective Θ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact ⟨_, (t_eq_Th t a b).symm⟩
  have hdim : Module.finrank ℂ (Matrix (Fin n) (Fin m) ℂ) = Module.finrank ℂ (Fin (n * m) → ℂ) := by
    simp [Module.finrank_matrix]
  have hinj : Function.Injective Θ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
  obtain ⟨B, -, hB⟩ := hd
  set Bt := B.valᵀ
  set C := (B⁻¹).valᵀ
  have hBC : Bt * C = 1 := by
    simp only [Bt, C]; rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have hCB : C * Bt = 1 := by
    simp only [Bt, C]; rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hK : ∀ w, (U'.ρ w)ᵀ * Bt = Bt * U.ρ w⁻¹ := by
    intro w
    have h1 := congrArg Matrix.transpose (hB w)
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at h1
    have h2 := congrArg (· * U.ρ w⁻¹) h1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one] at h2
    exact h2
  let R : Matrix (Fin n) (Fin m) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin m) ℂ :=
    { toFun := fun M => M * C, invFun := fun Z => Z * Bt
      map_add' := fun a b => Matrix.add_mul _ _ _
      map_smul' := fun c a => Matrix.smul_mul _ _ _
      left_inv := fun M => by simp only; rw [Matrix.mul_assoc, hCB, Matrix.mul_one]
      right_inv := fun Z => by simp only; rw [Matrix.mul_assoc, hBC, Matrix.mul_one] }
  let Ψ := R.trans (LinearEquiv.ofBijective Θ ⟨hinj, hsurj⟩)
  unfold ArtinGalois.EL.hom ArtinGalois.Par.mult
  rw [← LinearEquiv.finrank_map_eq Ψ]
  suffices hh : Submodule.map (Ψ : Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] (Fin (n * m) → ℂ)) (ArtinGalois.EL.Hom V U) =
      ⨅ w, LinearMap.ker (T.ρ w - ((1 : x.W →* ℂˣ) w : ℂ) • (1 : LocalCorrespondence.Mat (n * m))).mulVecLin by rw [← hh]
  ext a
  obtain ⟨Z, rfl⟩ := hsurj a
  rw [Submodule.mem_map_equiv, Submodule.mem_iInf]
  have hsymm : Ψ.symm (Θ Z) = Z * Bt := by
    apply Ψ.injective
    rw [LinearEquiv.apply_symm_apply]
    show Θ Z = Θ (Z * Bt * C)
    rw [Matrix.mul_assoc, hBC, Matrix.mul_one]
  rw [hsymm]
  show (∀ w, V.ρ w * (Z * Bt) = Z * Bt * U.ρ w) ↔ _
  have hi : ∀ w, (Θ Z ∈ LinearMap.ker (T.ρ w - ((1 : x.W →* ℂˣ) w : ℂ) • (1 : LocalCorrespondence.Mat (n * m))).mulVecLin ↔
      V.ρ w * Z * (U'.ρ w)ᵀ = Z) := by
    intro w
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero, MonoidHom.one_apply,
      Units.val_one, one_smul, Matrix.one_mulVec, Th_equiv T V U' t (fun a b w => (hT a b).2 w) w Z]
    exact hinj.eq_iff
  simp only [hi]
  refine forall_congr' fun w => ?_
  constructor
  · intro h
    calc V.ρ w * Z * (U'.ρ w)ᵀ = V.ρ w * Z * ((U'.ρ w)ᵀ * Bt * C) := by rw [Matrix.mul_assoc _ Bt, hBC, Matrix.mul_one]
      _ = V.ρ w * (Z * Bt) * U.ρ w⁻¹ * C := by rw [hK w]; simp only [Matrix.mul_assoc]
      _ = Z * Bt * (U.ρ w * U.ρ w⁻¹) * C := by rw [h]; simp only [Matrix.mul_assoc]
      _ = Z := by rw [← map_mul, mul_inv_cancel, map_one, Matrix.mul_one, Matrix.mul_assoc, hBC, Matrix.mul_one]
  · intro h
    have hK' : (U'.ρ w)ᵀ * Bt * U.ρ w = Bt := by
      rw [hK w, Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
    calc V.ρ w * (Z * Bt) = V.ρ w * Z * (U'.ρ w)ᵀ * Bt * U.ρ w := by
          rw [Matrix.mul_assoc (V.ρ w * Z * (U'.ρ w)ᵀ), Matrix.mul_assoc (V.ρ w * Z), ← Matrix.mul_assoc (U'.ρ w)ᵀ, hK']
          simp only [Matrix.mul_assoc]
      _ = Z * Bt * U.ρ w := by rw [h]

end ArtinGaloisProofs.WeilDeligneUnramifiedTwist

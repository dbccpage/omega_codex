import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleDual.DualWeightVector
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.ZetaOperator
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HighestWeightTensorLattice

variable {K : Type} [Field K] [CharZero K] {n : ℕ} {a : Fin n → ℤ} (W : WeylData K n a)
  {C : Type} [Field C] (c : K →+* C)

theorem inverseTranspose_inv_val {R : Type} [CommRing R] (g : GL (Fin n) R) : ((inverseTransposeHom₄ g)⁻¹ : GL (Fin n) R).val = g.valᵀ := rfl

theorem inverseTranspose_inverseTranspose₅ {R : Type} [CommRing R] (g : GL (Fin n) R) : inverseTransposeHom₄ (inverseTransposeHom₄ g) = g := by
  ext i j
  show (((inverseTransposeHom₄ g)⁻¹ : GL (Fin n) R).val)ᵀ i j = g.val i j
  rw [inverseTranspose_inv_val]; rfl

def ξθ : GL (Fin n) C →* Matrix (Fin (dW W)) (Fin (dW W)) C := (ξC W c).comp inverseTransposeHom₄

theorem ξθ_spec (h : GL (Fin n) K) :
    ξθ W c (Matrix.GeneralLinearGroup.map c h)⁻¹ = ((WeylModuleMatrix W (inverseTransposeHom₄ h)).map c)ᵀ := by
  have e : inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map c h)⁻¹ = (Matrix.GeneralLinearGroup.map c (inverseTransposeHom₄ h))⁻¹ := by
    rw [map_inv]
    congr 1
  simp only [ξθ, MonoidHom.comp_apply, e, ξC_spec]

theorem ξθ_poly : ∃ (m : ℕ) (P : Fin (dW W) → Fin (dW W) → MvPolynomial (Fin n × Fin n) C), ∀ g i j,
    ξθ W c g i j * g.val.det ^ m = MvPolynomial.eval (fun x => g.val x.1 x.2) (P i j) := by
  let Cm : C →+* MvPolynomial (Fin n × Fin n) C := MvPolynomial.C
  let X := Matrix.mvPolynomialX (Fin n) (Fin n) C
  refine ⟨W.k, fun i j => ((MappedWeylLeftInverse W c).map Cm * Tm n W.m Xᵀ * (MappedWeylEmbedding W c).map Cm) j i, fun g i j => ?_⟩
  let φ := MvPolynomial.eval (fun x : Fin n × Fin n => g.val x.1 x.2)
  have hX : X.map φ = g.val := by ext a b; simp [φ, X, Matrix.mvPolynomialX]
  have hC : ∀ {p q : Type} [Fintype p] [Fintype q] (M : Matrix p q C), (M.map Cm).map φ = M := fun M => by
    ext; simp [φ, Cm]
  change _ = ((((MappedWeylLeftInverse W c).map Cm * Tm n W.m Xᵀ * (MappedWeylEmbedding W c).map Cm)).map φ) j i
  rw [Matrix.map_mul, Matrix.map_mul, hC, hC, tensorPowerMatrix_map, Matrix.transpose_map, hX]
  have hdk : dk W.k (inverseTransposeHom₄ g)⁻¹ = (g.val.det ^ W.k)⁻¹ := by rw [invDetPow_eq, inverseTranspose_inv_val, Matrix.det_transpose]
  have hdet : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
  change (MappedWeylModuleMatrix W c (inverseTransposeHom₄ g)⁻¹)ᵀ i j * _ = _
  rw [Matrix.transpose_apply, MappedWeylModuleMatrix, hdk, inverseTranspose_inv_val, Matrix.smul_apply, smul_eq_mul]
  field_simp

theorem ξθ_irr [IsAlgClosed K] (U : Submodule C (Fin (dW W) → C))
    (hU : ∀ g, ∀ v ∈ U, ξθ W c g *ᵥ v ∈ U) : U = ⊥ ∨ U = ⊤ :=
  ξC_irr W c U fun g v hv => by
    have := hU (inverseTransposeHom₄ g) v hv
    simpa [ξθ, inverseTranspose_inverseTranspose₅] using this

theorem outerTwist_exists_highestWeightVector (ha : ∀ i, a (Fin.rev i) = -a i) : ∃ v ≠ 0, ∀ b : GL (Fin n) C, b.val.BlockTriangular id →
    ξθ W c b *ᵥ v = (∏ i, b.val i i ^ (-a i)) • v := by
  let w0 : Matrix (Fin n) (Fin n) C := (Fin.revPerm : Equiv.Perm (Fin n)).toPEquiv.toMatrix
  have hww : w0 * w0 = 1 := by
    ext i j
    simp [w0, PEquiv.toMatrix_toPEquiv_mul, PEquiv.toMatrix_toPEquiv_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm]
  have hwbw : ∀ b : Matrix (Fin n) (Fin n) C, w0 * b * w0 = Matrix.of fun i j => b (Fin.rev i) (Fin.rev j) := by
    intro b
    ext i j
    simp [w0, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  have hTT : Tm n W.m w0 * Tm n W.m w0 = 1 := by rw [← tensorPowerMatrix_mul, hww, tensorPowerMatrix_one]
  have h1 := Ec_mul_Fc_mulVec_yv W c
  have h2 := tensorPower_mul_mappedEmbedding_eq_projection_mul W c w0
  have hyE : yv W c = MappedWeylEmbedding W c *ᵥ (MappedWeylLeftInverse W c *ᵥ yv W c) := by rw [Matrix.mulVec_mulVec, h1]
  have hy' : Tm n W.m w0 *ᵥ yv W c = (MappedWeylEmbedding W c * MappedWeylLeftInverse W c * Tm n W.m w0 * MappedWeylEmbedding W c) *ᵥ (MappedWeylLeftInverse W c *ᵥ yv W c) := by
    conv_lhs => rw [hyE]
    rw [Matrix.mulVec_mulVec, h2]
  have hy'EF : (MappedWeylEmbedding W c * MappedWeylLeftInverse W c) *ᵥ (Tm n W.m w0 *ᵥ yv W c) = Tm n W.m w0 *ᵥ yv W c := by
    rw [hy', Matrix.mulVec_mulVec]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (MappedWeylEmbedding W c) (MappedWeylLeftInverse W c) (MappedWeylEmbedding W c), FEc, Matrix.mul_one]
  have hy'0 : Tm n W.m w0 *ᵥ yv W c ≠ 0 := by
    intro h
    apply dualWeightVector_ne_zero W c
    have : Tm n W.m w0 *ᵥ (Tm n W.m w0 *ᵥ yv W c) = yv W c := by
      rw [Matrix.mulVec_mulVec, hTT, Matrix.one_mulVec]
    rw [← this, h, Matrix.mulVec_zero]
  refine ⟨(MappedWeylEmbedding W c)ᵀ *ᵥ (Tm n W.m w0 *ᵥ yv W c), transpose_Ec_mulVec_ne_zero W c _ hy'EF hy'0, fun b hb => ?_⟩
  have hbu : ∀ i j, j < i → b.val i j = 0 := fun i j h => hb h
  have hdet : b.val.det = ∏ i, b.val i i := Matrix.det_of_isUpperTriangular hb
  have hd0 : b.val.det ≠ 0 := (Matrix.isUnits_det_units b).ne_zero
  have hii : ∀ i, b.val i i ≠ 0 := fun i => by
    rw [hdet] at hd0; exact Finset.prod_ne_zero_iff.1 hd0 i (Finset.mem_univ _)
  have hlow : ∀ i j, i < j → (Matrix.of fun i j => b.val (Fin.rev i) (Fin.rev j)) i j = 0 := fun i j h => by
    simp only [Matrix.of_apply]; exact hbu _ _ (Fin.rev_lt_rev.2 h)
  have hdg : ∀ i, (Matrix.of fun i j => b.val (Fin.rev i) (Fin.rev j)) i i ≠ 0 := fun i => by
    simp only [Matrix.of_apply]; exact hii _
  have hTb : Tm n W.m b.val *ᵥ (Tm n W.m w0 *ᵥ yv W c) =
      (∏ i, b.val i i ^ (-a i + W.k : ℤ)) • (Tm n W.m w0 *ᵥ yv W c) := by
    have e1 : Tm n W.m b.val * Tm n W.m w0 = Tm n W.m w0 * Tm n W.m (w0 * b.val * w0) := by
      rw [tensorPowerMatrix_mul, tensorPowerMatrix_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTT, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, e1, ← Matrix.mulVec_mulVec, hwbw, lwC W c _ hlow hdg, Matrix.mulVec_smul]
    congr 1
    rw [← Equiv.prod_comp Fin.revPerm (fun i => b.val i i ^ (-a i + W.k : ℤ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, Matrix.of_apply]
    rw [ha, neg_neg]
  change (MappedWeylModuleMatrix W c (inverseTransposeHom₄ b)⁻¹)ᵀ *ᵥ _ = _
  rw [RC_T W c _ _ hy'EF, inverseTranspose_inv_val, Matrix.transpose_transpose, hTb, Matrix.mulVec_smul, smul_smul]
  congr 1
  rw [invDetPow_eq, inverseTranspose_inv_val, Matrix.det_transpose, hdet, ← Finset.prod_pow, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_add₀ (hii i), zpow_natCast, mul_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hii i)), mul_one]

theorem isHW_neg_xiC [IsAlgClosed K] (w : Fin n → ℤ) (hw : ∀ i, w i = -a i) : ArtinGalois.Z.IsHighestWeightRep₂ w (ξC W c) := by
  obtain ⟨v, hv, hb⟩ := dualWeyl_exists_highestWeightVector W c
  refine ⟨ξC_poly W c, ξC_irr W c, v, hv, fun b h => ?_⟩
  rw [hb b h]
  simp only [hw]

theorem isHW_neg_xiTheta_of_rev [IsAlgClosed K] (w : Fin n → ℤ) (hw : ∀ i, w i = -a i) (ha : ∀ i, a (Fin.rev i) = -a i) :
    ArtinGalois.Z.IsHighestWeightRep₂ w (ξθ W c) := by
  obtain ⟨v, hv, hb⟩ := outerTwist_exists_highestWeightVector W c ha
  refine ⟨ξθ_poly W c, ξθ_irr W c, v, hv, fun b h => ?_⟩
  rw [hb b h]
  simp only [hw]

end ArtinGaloisProofs.HighestWeightTensorLattice

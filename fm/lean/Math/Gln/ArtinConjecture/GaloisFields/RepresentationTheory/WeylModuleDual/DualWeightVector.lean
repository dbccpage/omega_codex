import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleDual.AbsolutelyIrreducible
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HighestWeightTensorLattice

variable {K : Type} [Field K] [CharZero K] {n : ℕ} {a : Fin n → ℤ} (W : WeylData K n a)
  {C : Type} [Field C] (c : K →+* C)

abbrev MappedWeylEmbedding : Matrix (Idx n W.m) (Fin (dW W)) C := (WeylModuleEmbeddingMatrix W).map c
abbrev MappedWeylLeftInverse : Matrix (Fin (dW W)) (Idx n W.m) C := (WeylModuleLeftInverse W).map c

def MappedWeylModuleMatrix (g : GL (Fin n) C) : Matrix (Fin (dW W)) (Fin (dW W)) C :=
  dk W.k g • (MappedWeylLeftInverse W c * Tm n W.m g.val * MappedWeylEmbedding W c)

theorem FEc : MappedWeylLeftInverse W c * MappedWeylEmbedding W c = 1 := by
  rw [MappedWeylLeftInverse, MappedWeylEmbedding, ← Matrix.map_mul, weylModuleLeftInverse_mul_embedding, Matrix.map_one _ c.map_zero c.map_one]

theorem mappedWeylEmbedding_mul_leftInverse_transpose : (MappedWeylEmbedding W c * MappedWeylLeftInverse W c)ᵀ = MappedWeylEmbedding W c * MappedWeylLeftInverse W c := by
  rw [MappedWeylEmbedding, MappedWeylLeftInverse, ← Matrix.map_mul, ← Matrix.transpose_map, weylEmbedding_mul_leftInverse_transpose]

theorem tensorPower_mul_mappedEmbedding_eq_projection_mul (g : Matrix (Fin n) (Fin n) C) :
    Tm n W.m g * MappedWeylEmbedding W c = MappedWeylEmbedding W c * MappedWeylLeftInverse W c * Tm n W.m g * MappedWeylEmbedding W c := by
  have : Infinite K := CharZero.infinite K
  have h := stab_transfer c (1 - WeylModuleEmbeddingMatrix W * WeylModuleLeftInverse W) (WeylModuleEmbeddingMatrix W) (one_sub_weylProjection_mul_tensorPower_mul_embedding W) g
  rw [Matrix.map_sub (hf := map_sub c), Matrix.map_one _ c.map_zero c.map_one, Matrix.map_mul, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.one_mul, sub_eq_zero] at h
  exact h

theorem RC_map (h : GL (Fin n) K) : MappedWeylModuleMatrix W c (Matrix.GeneralLinearGroup.map c h) = (WeylModuleMatrix W h).map c := by
  have hv : (Matrix.GeneralLinearGroup.map c h).val = h.val.map c := rfl
  rw [MappedWeylModuleMatrix, WeylModuleMatrix, hv, ← tensorPowerMatrix_map, invDetPow_map, show MappedWeylLeftInverse W c * (Tm n W.m h.val).map c * MappedWeylEmbedding W c =
    (WeylModuleLeftInverse W * Tm n W.m h.val * WeylModuleEmbeddingMatrix W).map c by rw [Matrix.map_mul, Matrix.map_mul]]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]

theorem RC_mul (g h : GL (Fin n) C) : MappedWeylModuleMatrix W c (g * h) = MappedWeylModuleMatrix W c g * MappedWeylModuleMatrix W c h := by
  have e : MappedWeylLeftInverse W c * (Tm n W.m g.val * Tm n W.m h.val) * MappedWeylEmbedding W c =
      (MappedWeylLeftInverse W c * Tm n W.m g.val * MappedWeylEmbedding W c) * (MappedWeylLeftInverse W c * Tm n W.m h.val * MappedWeylEmbedding W c) := by
    rw [Matrix.mul_assoc (MappedWeylLeftInverse W c), Matrix.mul_assoc (Tm n W.m g.val), tensorPower_mul_mappedEmbedding_eq_projection_mul]
    simp only [Matrix.mul_assoc]
  rw [MappedWeylModuleMatrix, MappedWeylModuleMatrix, MappedWeylModuleMatrix, Units.val_mul, tensorPowerMatrix_mul, e, invDetPow_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem RC_one : MappedWeylModuleMatrix W c 1 = 1 := by
  rw [MappedWeylModuleMatrix, Units.val_one, tensorPowerMatrix_one, Matrix.mul_one, FEc]
  simp [invDetPow_eq]

def ξC : GL (Fin n) C →* Matrix (Fin (dW W)) (Fin (dW W)) C where
  toFun g := (MappedWeylModuleMatrix W c g⁻¹)ᵀ
  map_one' := by simp [RC_one]
  map_mul' g h := by rw [_root_.mul_inv_rev, RC_mul, Matrix.transpose_mul]

theorem ξC_spec (h : GL (Fin n) K) :
    ξC W c (Matrix.GeneralLinearGroup.map c h)⁻¹ = ((WeylModuleMatrix W h).map c)ᵀ := by
  simp [ξC, RC_map]

theorem ξC_poly : ∃ (m : ℕ) (P : Fin (dW W) → Fin (dW W) → MvPolynomial (Fin n × Fin n) C), ∀ g i j,
    ξC W c g i j * g.val.det ^ m = MvPolynomial.eval (fun x => g.val x.1 x.2) (P i j) := by
  let Cm : C →+* MvPolynomial (Fin n × Fin n) C := MvPolynomial.C
  let X := Matrix.mvPolynomialX (Fin n) (Fin n) C
  refine ⟨W.m, fun i j => (X.det ^ W.k • ((MappedWeylLeftInverse W c).map Cm * Tm n W.m X.adjugate * (MappedWeylEmbedding W c).map Cm)ᵀ) i j,
    fun g i j => ?_⟩
  let φ := MvPolynomial.eval (fun x : Fin n × Fin n => g.val x.1 x.2)
  have hX : X.map φ = g.val := by ext a b; simp [φ, X, Matrix.mvPolynomialX]
  have hC : ∀ {p q : Type} [Fintype p] [Fintype q] (M : Matrix p q C), (M.map Cm).map φ = M := fun M => by
    ext; simp [φ, Cm]
  have hM : ((MappedWeylLeftInverse W c).map Cm * Tm n W.m X.adjugate * (MappedWeylEmbedding W c).map Cm).map φ =
      MappedWeylLeftInverse W c * Tm n W.m g.val.adjugate * MappedWeylEmbedding W c := by
    rw [Matrix.map_mul, Matrix.map_mul, hC, hC, tensorPowerMatrix_map]
    have := RingHom.map_adjugate φ X
    simp only [RingHom.mapMatrix_apply] at this
    rw [this, hX]
  have hd : φ X.det = g.val.det := by
    rw [RingHom.map_det]; simp only [RingHom.mapMatrix_apply]; rw [hX]
  change _ = φ ((X.det ^ W.k • ((MappedWeylLeftInverse W c).map Cm * Tm n W.m X.adjugate * (MappedWeylEmbedding W c).map Cm)ᵀ) i j)
  rw [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, map_mul, map_pow, hd]
  rw [show φ (((MappedWeylLeftInverse W c).map Cm * Tm n W.m X.adjugate * (MappedWeylEmbedding W c).map Cm) j i) =
    (((MappedWeylLeftInverse W c).map Cm * Tm n W.m X.adjugate * (MappedWeylEmbedding W c).map Cm).map φ) j i from rfl, hM]
  have hdet : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
  have hinv : (g⁻¹ : GL (Fin n) C).val = (g.val.det)⁻¹ • g.val.adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  have hdk : dk W.k g⁻¹ = g.val.det ^ W.k := by
    rw [invDetPow_eq, Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_pow, inv_inv]
  have hL : ξC W c g i j = g.val.det ^ W.k * ((g.val.det)⁻¹ ^ W.m * (MappedWeylLeftInverse W c * Tm n W.m g.val.adjugate * MappedWeylEmbedding W c) j i) := by
    change (MappedWeylModuleMatrix W c g⁻¹)ᵀ i j = _
    rw [Matrix.transpose_apply, MappedWeylModuleMatrix, hdk, hinv, tensorPowerMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hL, inv_pow]
  field_simp

theorem ξC_irr [IsAlgClosed K] (U : Submodule C (Fin (dW W) → C))
    (hU : ∀ g, ∀ v ∈ U, ξC W c g *ᵥ v ∈ U) : U = ⊥ ∨ U = ⊤ :=
  absIrr W c U fun h v hv => by
    have := hU (Matrix.GeneralLinearGroup.map c h)⁻¹ v hv
    rwa [ξC_spec] at this

theorem RC_T (g : GL (Fin n) C) (z : Idx n W.m → C) (hz : (MappedWeylEmbedding W c * MappedWeylLeftInverse W c) *ᵥ z = z) :
    (MappedWeylModuleMatrix W c g)ᵀ *ᵥ ((MappedWeylEmbedding W c)ᵀ *ᵥ z) = dk W.k g • ((MappedWeylEmbedding W c)ᵀ *ᵥ (Tm n W.m g.valᵀ *ᵥ z)) := by
  have e1 : (MappedWeylLeftInverse W c * Tm n W.m g.val * MappedWeylEmbedding W c)ᵀ *ᵥ ((MappedWeylEmbedding W c)ᵀ *ᵥ z) =
      (MappedWeylEmbedding W c)ᵀ *ᵥ ((Tm n W.m g.val)ᵀ *ᵥ ((MappedWeylEmbedding W c * MappedWeylLeftInverse W c) *ᵥ z)) := by
    rw [← mappedWeylEmbedding_mul_leftInverse_transpose W c]
    simp only [Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [MappedWeylModuleMatrix, Matrix.transpose_smul, Matrix.smul_mulVec, e1, hz, ← Tm_transpose_eq_transpose]

theorem cast_eW_eq_add_Msh (i : Fin n) : (eW W i : ℤ) = a i + W.k + Msh a := by
  have hM : (a i).natAbs ≤ Msh a :=
    Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h4 := Int.le_natAbs (a := -a i)
  rw [Int.natAbs_neg] at h4
  have hnn : 0 ≤ a i + W.k + Msh a := by omega
  rw [eW, Int.toNat_of_nonneg hnn]

def yv : Idx n W.m → C := c ∘ ⇑((TensorPowerBasis K n W.m).repr W.v)

theorem lwC (b : Matrix (Fin n) (Fin n) C) (hb : ∀ i j, i < j → b i j = 0) (hd : ∀ i, b i i ≠ 0) :
    Tm n W.m b *ᵥ yv W c = (∏ i, b i i ^ (a i + W.k : ℤ)) • yv W c := by
  have : Infinite K := CharZero.infinite K
  funext J
  have h := tensorPower_lowestWeight_transfer c (⇑((TensorPowerBasis K n W.m).repr W.v)) (Msh a) (eW W) (lwK W) b hb J
  have hP : (∏ i, b i i) ^ Msh a ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => hd i)
  have he : ∏ i, b i i ^ eW W i = (∏ i, b i i ^ (a i + W.k : ℤ)) * (∏ i, b i i) ^ Msh a := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast (b i i) (eW W i), cast_eW_eq_add_Msh, ← zpow_natCast (b i i) (Msh a), ← zpow_add₀ (hd i)]
  rw [he] at h
  simp only [yv, Pi.smul_apply, smul_eq_mul]
  exact mul_right_cancel₀ hP (h.trans (by simp only [Function.comp_apply]; ring))

theorem Ec_mul_Fc_mulVec_yv : (MappedWeylEmbedding W c * MappedWeylLeftInverse W c) *ᵥ yv W c = yv W c := by
  have h1 : ⇑((TensorPowerBasis K n W.m).repr W.v) = WeylModuleEmbeddingMatrix W *ᵥ ⇑((βW W).repr ⟨W.v, W.vS⟩) := repr_S W ⟨W.v, W.vS⟩
  have h2 : (WeylModuleEmbeddingMatrix W * WeylModuleLeftInverse W) *ᵥ ⇑((TensorPowerBasis K n W.m).repr W.v) = ⇑((TensorPowerBasis K n W.m).repr W.v) := by
    rw [h1, Matrix.mulVec_mulVec, Matrix.mul_assoc, weylModuleLeftInverse_mul_embedding, Matrix.mul_one]
  funext J
  rw [show MappedWeylEmbedding W c * MappedWeylLeftInverse W c = (WeylModuleEmbeddingMatrix W * WeylModuleLeftInverse W).map c by rw [Matrix.map_mul], yv, ← RingHom.map_mulVec, h2]
  rfl

theorem dualWeightVector_ne_zero : yv W c ≠ 0 := by
  intro h
  apply W.ne
  have : (TensorPowerBasis K n W.m).repr W.v = 0 := by
    ext J
    have := congrFun h J
    simp only [yv, Function.comp_apply, Pi.zero_apply] at this
    simpa using this
  simpa using this

theorem transpose_Ec_mulVec_ne_zero (z : Idx n W.m → C) (hz : (MappedWeylEmbedding W c * MappedWeylLeftInverse W c) *ᵥ z = z) (h0 : z ≠ 0) : (MappedWeylEmbedding W c)ᵀ *ᵥ z ≠ 0 := by
  intro h
  apply h0
  have hF : MappedWeylLeftInverse W c *ᵥ z = 0 := by
    have : MappedWeylLeftInverse W c = ((WeylModuleGramMatrix W)⁻¹).map c * (MappedWeylEmbedding W c)ᵀ := by rw [MappedWeylLeftInverse, WeylModuleLeftInverse, Matrix.map_mul, Matrix.transpose_map]
    rw [this, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [← hz, ← Matrix.mulVec_mulVec, hF, Matrix.mulVec_zero]

theorem dualWeyl_exists_highestWeightVector : ∃ v ≠ 0, ∀ b : GL (Fin n) C, b.val.BlockTriangular id →
    ξC W c b *ᵥ v = (∏ i, b.val i i ^ (-a i)) • v := by
  refine ⟨(MappedWeylEmbedding W c)ᵀ *ᵥ yv W c, transpose_Ec_mulVec_ne_zero W c _ (Ec_mul_Fc_mulVec_yv W c) (dualWeightVector_ne_zero W c), fun b hb => ?_⟩
  have hbu : ∀ i j, j < i → b.val i j = 0 := fun i j h => hb h
  have hdet : b.val.det = ∏ i, b.val i i := Matrix.det_of_isUpperTriangular hb
  have hd0 : b.val.det ≠ 0 := (Matrix.isUnits_det_units b).ne_zero
  have hii : ∀ i, b.val i i ≠ 0 := fun i => by
    rw [hdet] at hd0; exact Finset.prod_ne_zero_iff.1 hd0 i (Finset.mem_univ _)
  have hχ0 : (∏ i, b.val i i ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hii i)
  have key : (MappedWeylModuleMatrix W c b)ᵀ *ᵥ ((MappedWeylEmbedding W c)ᵀ *ᵥ yv W c) = (∏ i, b.val i i ^ a i) • ((MappedWeylEmbedding W c)ᵀ *ᵥ yv W c) := by
    rw [RC_T W c b _ (Ec_mul_Fc_mulVec_yv W c), lwC W c b.valᵀ (fun i j h => hbu j i h) (fun i => hii i), Matrix.mulVec_smul,
      smul_smul]
    congr 1
    rw [invDetPow_eq, hdet, ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.transpose_apply]
    rw [zpow_add₀ (hii i), zpow_natCast, mul_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hii i)), mul_one]
  have hinvb : ξC W c b⁻¹ = (MappedWeylModuleMatrix W c b)ᵀ := by simp [ξC]
  have h2 : ξC W c b *ᵥ (ξC W c b⁻¹ *ᵥ ((MappedWeylEmbedding W c)ᵀ *ᵥ yv W c)) = (MappedWeylEmbedding W c)ᵀ *ᵥ yv W c := by
    rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  rw [hinvb, key, Matrix.mulVec_smul] at h2
  have e : ∏ i, b.val i i ^ (-a i) = (∏ i, b.val i i ^ a i)⁻¹ := by
    rw [← Finset.prod_inv_distrib]; simp [_root_.zpow_neg]
  rw [e]
  conv_rhs => rw [← h2]
  rw [smul_smul, inv_mul_cancel₀ hχ0, one_smul]

end ArtinGaloisProofs.HighestWeightTensorLattice

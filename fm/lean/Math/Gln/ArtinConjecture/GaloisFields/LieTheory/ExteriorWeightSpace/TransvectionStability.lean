import Gln.ArtinConjecture.GaloisFields.LieTheory.ExteriorWeightSpace.DiagonalAdjointAction
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ExteriorPowerWeights
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam exteriorPower

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (e : Fin D.β ≃ PositiveRootIndex₂ D j) (t : T0 D)

def positiveRootWeight (δ : (D.K →+* ℂ) → Fin D.N → ℂ) (q : PositiveRootIndex₂ D j) : ℂ := δ q.1.1 q.1.2.1 * (δ q.1.1 q.1.2.2)⁻¹

def loweringWeight (δ : (D.K →+* ℂ) → Fin D.N → ℂ) (q : LoweringIndex D j) : ℂ := δ q.1.1 q.1.2.1 * (δ q.1.1 q.1.2.2)⁻¹

theorem exteriorPairMap_highestVector_of_diagonal (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (δ : (D.K →+* ℂ) → Fin D.N → ℂ) (hk : IsConjInvariantDiagonal D k δ) :
    ExteriorPairMap D.β (adL D k) (w0 D j e t) = (∏ m, positiveRootWeight D j δ (e m)) • w0 D j e t := by
  rw [exteriorPairMap_apply]
  simp only [w0]
  rw [map_eig _ _ (nv D j e) (fun m => positiveRootWeight D j δ (e m)) (fun m => adjointAction_rootVector_of_diagonal D j k δ hk (e m)),
    map_eig _ _ _ (Fin.append (fun m => positiveRootWeight D j δ (e m)) (fun _ : Fin 1 => (1 : ℂ)))]
  · rw [Fin.prod_univ_add]
    simp [Prod.smul_mk]
  · intro i
    refine Fin.addCases (fun m => ?_) (fun k' => ?_) i
    · rw [wedgeFamily_castAdd, Fin.append_left]; exact adjointAction_rootVector_of_diagonal D j k δ hk (e m)
    · rw [wedgeFamily_natAdd, Fin.append_right, one_smul]; exact adjointAction_diagonal_of_diagonal D k δ hk t

set_option maxHeartbeats 800000 in
theorem W_DT_mono (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (δ : (D.K →+* ℂ) → Fin D.N → ℂ) (hk : IsConjInvariantDiagonal D k δ)
    (L : List (LoweringIndex D j)) :
    ExteriorPairMap D.β (adL D k) (mono D j e t L) =
      ((L.map (loweringWeight D j δ)).prod * ∏ m, positiveRootWeight D j δ (e m)) • mono D j e t L := by
  induction L with
  | nil => rw [mono_nil, exteriorPairMap_highestVector_of_diagonal D j e t k δ hk, List.map_nil, List.prod_nil, one_mul]
  | cons q L ih =>
    rw [mono_cons, exteriorPairMap_Wop D.β (adL D k) (adX D (gE D q.1.1 q.1.2.1 q.1.2.2))
      (adX D (adL D k (gE D q.1.1 q.1.2.1 q.1.2.2))) (adjointAction_comp_adLie D k _), ih, adjointAction_elementary_of_diagonal D k δ hk, adLie_smul, Wop_smul,
      LinearMap.smul_apply, LinearMap.map_smul, smul_smul, List.map_cons, List.prod_cons]
    congr 1
    unfold loweringWeight
    ring

theorem exteriorPairMap_mem_of_diagonal (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (δ : (D.K →+* ℂ) → Fin D.N → ℂ) (hk : IsConjInvariantDiagonal D k δ)
    (x : WW D) (hx : x ∈ S D j e t) : ExteriorPairMap D.β (adL D k) x ∈ S D j e t := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, rfl⟩ := hy
    rw [W_DT_mono D j e t k δ hk]; exact Submodule.smul_mem _ _ (mono_mem D j e t L)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

def tvU (a b : Fin D.N) (hab : a ≠ b) (c : ℂ) : GL (Fin D.N) ℂ where
  val := Matrix.transvection a b c
  inv := Matrix.transvection a b (-c)
  val_inv := by rw [Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel, Matrix.transvection_zero]
  inv_val := by rw [Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel, Matrix.transvection_zero]

def loc (ι0 : D.K →+* ℂ) (g : GL (Fin D.N) ℂ) : (D.K →+* ℂ) → GL (Fin D.N) ℂ :=
  fun ι => if ι = ι0 ∨ ι = cj D ι0 then g else 1

theorem loc_mul (ι0 : D.K →+* ℂ) (g g' : GL (Fin D.N) ℂ) : loc D ι0 (g * g') = loc D ι0 g * loc D ι0 g' := by
  funext ι; simp only [loc, Pi.mul_apply]; split_ifs <;> simp

theorem loc_one (ι0 : D.K →+* ℂ) : loc D ι0 1 = 1 := by
  funext ι; simp only [loc, Pi.one_apply]; split_ifs <;> rfl

theorem gE_sq (ι0 : D.K →+* ℂ) (a b : Fin D.N) (hab : a ≠ b) : gE D ι0 a b * gE D ι0 a b = 0 := by
  unfold gE
  rw [P_mul_P, single_mul_single', if_neg (Ne.symm hab), P_zero]

theorem adLie_adLie_of_mul_self_eq_zero (X : ComplexLieAlgebraCoordinates D) (hX : X * X = 0) (Y : ComplexLieAlgebraCoordinates D) : adX D X (adX D X Y) = -(2 : ℂ) • (X * Y * X) := by
  simp only [adLie_apply]
  have h1 : X * (X * Y) = 0 := by rw [← mul_assoc, hX, zero_mul]
  have h2 : Y * X * X = 0 := by rw [mul_assoc, hX, mul_zero]
  rw [mul_sub, sub_mul, h1, h2, neg_smul, two_smul]
  noncomm_ring

theorem adLie_pow_three_eq_zero (X : ComplexLieAlgebraCoordinates D) (hX : X * X = 0) : adX D X ^ 3 = 0 := by
  refine LinearMap.ext fun Y => ?_
  rw [pow_succ, Module.End.mul_apply, pow_two, Module.End.mul_apply, adLie_adLie_of_mul_self_eq_zero D X hX, adLie_apply,
    LinearMap.zero_apply]
  have h1 : ∀ Z : ComplexLieAlgebraCoordinates D, X * (X * Z) = 0 := fun Z => by rw [← mul_assoc, hX, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, h1, hX, mul_zero, zero_mul, sub_zero, smul_zero]

theorem adjointAction_transvection_eq_exp (ι0 : D.K →+* ℂ) (a b : Fin D.N) (hab : a ≠ b) (c : ℂ) :
    adL D (loc D ι0 (tvU D a b hab c)) = expo (adX D (c • gE D ι0 a b)) 3 := by
  set X : ComplexLieAlgebraCoordinates D := c • gE D ι0 a b with hXdef
  have hXX : X * X = 0 := by rw [hXdef, smul_mul_smul_comm, gE_sq D ι0 a b hab, smul_zero]
  have hXι : ∀ ι, X ι = if ι = ι0 ∨ ι = cj D ι0 then c • Matrix.single a b (1 : ℂ) else 0 := by
    intro ι
    by_cases h1 : ι = ι0
    · rw [h1, if_pos (Or.inl rfl), hXdef, Pi.smul_apply, gE, P_self]
    · by_cases h2 : ι = cj D ι0
      · rw [h2, if_pos (Or.inr rfl), hXdef, Pi.smul_apply, gE, pairMatrix_conjEmbedding]
      · rw [if_neg (by tauto), hXdef, Pi.smul_apply, gE, P_ne D ι0 ι _ _ h1 h2, smul_zero]
  refine LinearMap.ext fun Y => ?_
  have hL : adL D (loc D ι0 (tvU D a b hab c)) Y = (1 + X) * Y * (1 - X) := by
    funext ι
    rw [adjointAction_apply_embedding]
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply, hXι, loc]
    split_ifs with h
    · simp only [tvU, Units.inv_mk, Matrix.transvection, Matrix.smul_single, smul_eq_mul, mul_one]
      rw [show Matrix.single a b (-c) = -Matrix.single a b c from by
        ext i k; simp only [Matrix.single_apply, Matrix.neg_apply]; split_ifs <;> simp, ← sub_eq_add_neg]
    · simp
  rw [hL]
  unfold expo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial, pow_zero, pow_one,
    pow_two, Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply, LinearMap.smul_apply, adLie_adLie_of_mul_self_eq_zero D X hXX]
  rw [adLie_apply, smul_smul]
  norm_num
  noncomm_ring

theorem exteriorPairMap_transvection_mem (ι0 : D.K →+* ℂ) (h0 : Phi D j ι0) (a b : Fin D.N) (hab : a ≠ b) (c : ℂ) (x : WW D)
    (hx : x ∈ S D j e t) : ExteriorPairMap D.β (adL D (loc D ι0 (tvU D a b hab c))) x ∈ S D j e t := by
  rw [adjointAction_transvection_eq_exp D ι0 a b hab c]
  refine exteriorPairMap_expo_mem D.β (S D j e t) _ 3 (adLie_pow_three_eq_zero D _ ?_) (fun y hy => ?_) x hx
  · rw [smul_mul_smul_comm, gE_sq D ι0 a b hab, smul_zero]
  · rw [adLie_smul, Wop_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (S_gen D j e t ι0 h0 a b y hy)

end ArtinGaloisProofs.ExteriorPowerWeights

import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.PowerOfFamily.BlockMatrices

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Periods
open Matrix MumfordTateTateForms.LG
open MumfordTateTateForms (StandardAlternatingMatrix₂ slotwiseTensorAction)

variable {k I J I' J' : Type} [CommRing k] {δ t g : ℕ}

def tensor (X : Fin t → Fin δ → Matrix I J k) (u : Fin δ → I × J) : k :=
  ∑ b, ∏ a, X b a (u a).1 (u a).2

section sandwich
variable [Fintype I] [Fintype J] (L : Fin δ → Matrix I' I k) (R : Fin δ → Matrix J J' k)

def sandwich : ((Fin δ → I × J) → k) →ₗ[k] (Fin δ → I' × J') → k :=
  mulVecLin (of fun v u => ∏ a, L a (v a).1 (u a).1 * R a (u a).2 (v a).2)

theorem sandwich_tensor (X : Fin t → Fin δ → Matrix I J k) :
    sandwich L R (tensor X) = tensor fun b a => L a * X b a * R a := by
  ext v
  have h (b a) : (L a * X b a * R a) (v a).1 (v a).2 =
      ∑ u : I × J, L a (v a).1 u.1 * R a u.2 (v a).2 * X b a u.1 u.2 := by
    simp only [mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_right_comm]
  simp only [tensor, h, Fintype.prod_sum, sandwich, mulVecLin_apply, mulVec, dotProduct, of_apply,
    Finset.mul_sum, Finset.prod_mul_distrib]
  exact Finset.sum_comm

theorem tensor_mem (hL : ∀ a i j, L a i j ∈ (⊥ : Subring k)) (hR : ∀ a i j, R a i j ∈ (⊥ : Subring k))
    {X : Fin t → Fin δ → Matrix I J k} (V : AddSubgroup k) (h : ∀ u, tensor X u ∈ V) (v) :
    tensor (fun b a => L a * X b a * R a) v ∈ V := by
  rw [← sandwich_tensor, sandwich, mulVecLin_apply, mulVec, dotProduct]
  refine sum_mem fun u _ => ?_
  obtain ⟨m, hm⟩ := Subring.mem_bot.1 (prod_mem (t := .univ) fun a _ =>
    mul_mem (hL a (v a).1 (u a).1) (hR a (u a).2 (v a).2))
  rw [of_apply, ← hm, ← zsmul_eq_mul]
  exact zsmul_mem (h u) m

end sandwich

theorem one_apply_mem_bot [DecidableEq I] (i j : I) : (1 : Matrix I I k) i j ∈ (⊥ : Subring k) := by
  rw [one_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]

def slots : (Fin (2 * δ) → I) ≃ (Fin δ → I × I) where
  toFun s a := (s (LevelRing.O.projectionDatum δ (a, true)), s (LevelRing.O.projectionDatum δ (a, false)))
  invFun u := (fun x : Fin δ × Bool => cond x.2 (u x.1).1 (u x.1).2) ∘ (LevelRing.O.projectionDatum δ).symm
  left_inv s := funext fun x => by
    obtain ⟨⟨a, _ | _⟩, rfl⟩ := (LevelRing.O.projectionDatum δ).surjective x <;> simp
  right_inv u := by simp

theorem tensorAction_tensor (F : Mx g k) (X : Fin t → Fin δ → Mx g k) :
    slotwiseTensorAction (fun _ => F) (tensor X ∘ slots) = tensor (fun b a => F * X b a * Fᵀ) ∘ slots := by
  ext s
  simp only [slotwiseTensorAction, Function.comp, tensor, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ =>
    (congrFun (LevelRing.Z.tensorPower_prod_pairs F (fun a => (X b a)ᵀ) (LevelRing.O.projectionDatum δ)) s).trans
      (Finset.prod_congr rfl fun a _ => ?_)
  rw [← transpose_apply (F * X b a * Fᵀ), transpose_mul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]
  rfl

def raise (X : Fin t → Fin δ → Mx g k) : TensorCoordinates₂ g δ k := tensor (fun b a => X b a * StandardAlternatingMatrix₂ k g) ∘ slots

variable (k g δ) in
def lower : TensorCoordinates₂ g δ k →ₗ[k] (Fin δ → Fin (g + g) × Fin (g + g)) → k :=
  sandwich (fun _ => (1 : Mx g k)) (fun _ => -StandardAlternatingMatrix₂ k g) ∘ₗ LinearMap.funLeft k k slots.symm

theorem lower_raise (X : Fin t → Fin δ → Mx g k) : lower k δ g (raise X) = tensor X := by
  have : LinearMap.funLeft k k slots.symm (raise X) = tensor fun b a => X b a * StandardAlternatingMatrix₂ k g := by
    ext; simp [raise]
  rw [lower, LinearMap.comp_apply, this, sandwich_tensor]
  simp [Matrix.mul_assoc, MumfordTateTateForms.symplecticForm_mul_self_eq_neg_one]

theorem raise_mem {X : Fin t → Fin δ → Mx g k} (V : AddSubgroup k) (h : ∀ u, tensor X u ∈ V) (s) :
    raise X s ∈ V := by
  simpa [raise] using tensor_mem (fun _ => (1 : Mx g k)) (fun _ => StandardAlternatingMatrix₂ k g) (fun _ => one_apply_mem_bot)
    (fun _ i j => Subring.mem_bot.2 ⟨_, (LevelRing.Z.standardSymplectic_apply_eq_intCast i j).symm⟩) V h (slots s)

theorem isUnit_det_of_similitude {F : Mx g k} {χ : k} (hχ : IsUnit χ)
    (h : Fᵀ * StandardAlternatingMatrix₂ k g * F = χ • StandardAlternatingMatrix₂ k g) : IsUnit F.det := by
  have d := congrArg det h
  rw [det_mul, det_smul] at d
  exact isUnit_of_mul_isUnit_right (d ▸ (hχ.pow _).mul
    (isUnit_det_of_right_inverse (B := -StandardAlternatingMatrix₂ k g) (by simp [MumfordTateTateForms.symplecticForm_mul_self_eq_neg_one])))

theorem tensorAction_raise_of_similitude {F : Mx g k} {χ : k} (hχ : IsUnit χ) (h : Fᵀ * StandardAlternatingMatrix₂ k g * F = χ • StandardAlternatingMatrix₂ k g)
    (ψ : Fin t → Fin δ → Mx g ℤ) : slotwiseTensorAction (fun _ => F) (fun s => ((raise ψ s : ℤ) : k)) =
      χ ^ δ • raise fun b a => F * (ψ b a).map (Int.cast : ℤ → k) * F⁻¹ := by
  have cast : (fun s => ((raise ψ s : ℤ) : k)) = raise fun b a => (ψ b a).map (Int.cast : ℤ → k) := by
    ext s
    simp [raise, tensor, mul_apply, ← LevelRing.Z.standardSymplectic_apply_eq_intCast]
  have adjoint : StandardAlternatingMatrix₂ k g * Fᵀ = χ • (F⁻¹ * StandardAlternatingMatrix₂ k g) := by
    have e := congrArg (fun X => StandardAlternatingMatrix₂ k g * (X * F⁻¹) * StandardAlternatingMatrix₂ k g) h
    simp only [mul_nonsing_inv_cancel_right _ _ (isUnit_det_of_similitude hχ h)] at e
    rw [Matrix.mul_assoc, Matrix.mul_assoc] at e
    simpa [← Matrix.mul_assoc (StandardAlternatingMatrix₂ k g) (StandardAlternatingMatrix₂ k g), MumfordTateTateForms.symplecticForm_mul_self_eq_neg_one] using e
  rw [cast, raise, tensorAction_tensor]
  ext s
  simp [raise, tensor, Matrix.mul_assoc, adjoint, Finset.prod_mul_distrib, Finset.mul_sum]

theorem isLefschetzClass_raise {K₀ : IntermediateField ℚ ℂ} {n : ℕ} {Φ : Raw K₀ n g} {z} {ψ : Fin t → Fin δ → Mx g ℤ}
    (h : ∀ b a, LevelRing.Hom Φ z z (ψ b a)) : LevelRing.Lef Φ z (raise ψ) := by
  simp only [LevelRing.Lef, raise, tensor, Function.comp, Int.cast_sum, Int.cast_prod]
  rw [← Finset.sum_fn]
  exact sum_mem fun b _ => Submodule.subset_span ⟨LevelRing.O.projectionDatum δ, ψ b, h b, rfl⟩

variable {r N : ℕ} (ix : Fin r × Fin (g + g) ≃ Fin (N + N))

variable (k) in
def inclusion (a : Fin r) : Matrix (Fin (N + N)) (Fin (g + g)) k :=
  (1 : Mx N k).submatrix id fun j => ix (a, j)

theorem transpose_inclusion_mul (a : Fin r) : (inclusion k ix a)ᵀ * inclusion k ix a = 1 := by
  ext i j
  simp [inclusion, mul_apply, one_apply, eq_comm]

theorem cl_single (a a' : Fin r) (X : Mx g k) :
    LevelRing.O.cl ix a' (Pi.single a X) = inclusion k ix a * X * (inclusion k ix a')ᵀ :=
  LevelRing.O.blockMatrix_ext ix fun ⟨b, i⟩ ⟨b', j⟩ => by
    rw [LevelRing.O.columnBlocks_apply]
    by_cases h : b = a <;> by_cases h' : a' = b' <;>
      simp [inclusion, mul_apply, one_apply, h, h', eq_comm (a := b')]

theorem conj_cl_single {F : Fin r → Mx g k} (h : ∀ a, IsUnit (F a).det) (a a' : Fin r) (φ : Mx g ℤ) :
    LevelRing.O.dg ix F * (LevelRing.O.cl ix a' (Pi.single a φ)).map (Int.cast : ℤ → k) * (LevelRing.O.dg ix F)⁻¹ =
      inclusion k ix a * (F a * φ.map (Int.cast : ℤ → k) * (F a')⁻¹) * (inclusion k ix a')ᵀ := by
  rw [LevelRing.O.diagonalBlocks_inv ix h, LevelRing.O.cl_map _ _ _ Int.cast_zero, LevelRing.O.diagonalBlocks_mul_columnBlocks, LevelRing.O.blockColumn_mul_blockDiagonal, ← cl_single]
  congr 1
  funext b
  by_cases e : b = a <;> simp [e]

theorem conj_of_intertwines {c X Y : Mx g k} (hc : IsUnit c.det) (h : c * X = Y * c) (F F' : Mx g k) :
    F * c * X * (F' * c)⁻¹ = F * Y * F'⁻¹ := by
  rw [Matrix.mul_assoc F, h, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hc]

end MainClauses.AnabelianReciprocity.ProP.Count.Periods

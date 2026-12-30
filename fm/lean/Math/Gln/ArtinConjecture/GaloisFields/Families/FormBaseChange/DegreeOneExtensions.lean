import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Matrix LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8f_blk
variable {x y : LocalCorrespondence.LF} {n : ℕ}

theorem localNorm_embedding_of_deg_one (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) (z : x.K) : e.nm (e.f z) = z := by
  letI := e.f.toAlgebra
  have h : Module.finrank x.K y.K = 1 := hd
  show Algebra.norm x.K (algebraMap x.K y.K z) = z
  rw [Algebra.norm_algebraMap, h, pow_one]

theorem f_surj (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) : Function.Surjective e.f := fun z => by
  letI := e.f.toAlgebra
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : y.K) one_ne_zero).1 hd z
  exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]; rfl⟩

theorem embedding_localNorm_of_deg_one (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) (z : y.K) : e.f (e.nm z) = z := by
  obtain ⟨c, rfl⟩ := f_surj e hd z
  rw [localNorm_embedding_of_deg_one e hd]

def dn (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) (u : y.Kˣ) : x.Kˣ :=
  Units.mk0 (e.nm u) fun h => u.ne_zero (by rw [← embedding_localNorm_of_deg_one e hd (u : y.K), h, map_zero])

theorem f_dn (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) (u : y.Kˣ) : e.f (dn e hd u : x.K) = u := embedding_localNorm_of_deg_one e hd _

theorem res_val {e : LocalCorrespondence.Ext x y} {U : LocalCorrespondence.WD x 1} {U' : LocalCorrespondence.WD y 1} (h : LocalCorrespondence.WD.IsRes e U U') {g' g} (hg : e.Im g' g) :
    U'.ρ g' 0 0 = U.ρ g 0 0 := by
  obtain ⟨X, -, hX⟩ := h
  have h0 := congrFun (congrFun (hX g' g hg) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one] at h0
  have hne : X.val 0 0 ≠ 0 := by
    intro hz
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit
    rw [Matrix.det_fin_one, hz] at hu
    exact not_isUnit_zero hu
  rw [mul_comm (X.val 0 0)] at h0
  exact mul_right_cancel₀ hne h0

theorem res_iso {e : LocalCorrespondence.Ext x y} {V : LocalCorrespondence.WD x n} {R V' : LocalCorrespondence.WD y n} (h : LocalCorrespondence.WD.IsRes e V R) (hi : R.Iso V') :
    LocalCorrespondence.WD.IsRes e V V' := by
  obtain ⟨X, hN, hρ⟩ := h
  obtain ⟨Y, hN', hρ'⟩ := hi
  refine ⟨Y * X, ?_, fun w' w hw => ?_⟩
  · rw [Units.val_mul, ← mul_assoc, hN', mul_assoc, hN, mul_assoc]
  · rw [Units.val_mul, ← mul_assoc, hρ', mul_assoc, hρ w' w hw, mul_assoc]

theorem dual_N {V V' : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsDual V V') (hN : V.N = 0) : V'.N = 0 := by
  obtain ⟨B, hB, -⟩ := h
  rw [hN, Matrix.transpose_zero, zero_mul] at hB
  exact B.isUnit.mul_right_eq_zero.1 (neg_eq_zero.1 hB.symm)

theorem res_dual {e : LocalCorrespondence.Ext x y} {V A : LocalCorrespondence.WD x n} {V' A' : LocalCorrespondence.WD y n} (hN : V.N = 0)
    (h : LocalCorrespondence.WD.IsRes e V V') (hA : LocalCorrespondence.WD.IsDual V A) (hA' : LocalCorrespondence.WD.IsDual V' A') : LocalCorrespondence.WD.IsRes e A A' := by
  have hAN := dual_N hA hN
  obtain ⟨X, hXN, hX⟩ := h
  have hN' : V'.N = 0 := by
    rw [hN, mul_zero] at hXN
    exact X.isUnit.mul_left_eq_zero.1 hXN
  have hAN' := dual_N hA' hN'
  obtain ⟨C, -, hC⟩ := hA
  obtain ⟨C', -, hC'⟩ := hA'
  have hXt : IsUnit X.valᵀ := (Matrix.isUnit_transpose _).2 X.isUnit
  obtain ⟨T, hT⟩ := hXt
  refine ⟨(T * C')⁻¹ * C, by rw [hAN, hAN', mul_zero, zero_mul], fun w' w hw => ?_⟩
  have h1 := congrArg Matrix.transpose (hX w' w hw)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, ← hT] at h1
  have h2 : (V.ρ w)ᵀ * (T * C' : GL (Fin n) ℂ).val * A'.ρ w' = (T * C' : GL (Fin n) ℂ).val := by
    rw [Units.val_mul, ← mul_assoc, ← h1]
    simp only [mul_assoc]
    rw [← mul_assoc (V'.ρ w')ᵀ, hC' w']
  have h3 := hC w
  generalize (T * C' : GL (Fin n) ℂ) = S at h2 ⊢
  have hu : IsUnit ((V.ρ w)ᵀ) := (Matrix.isUnit_transpose _).2
    (IsUnit.of_mul_eq_one (V.ρ w⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]))
  obtain ⟨M, hM⟩ := hu
  rw [← hM] at h2 h3
  have h4 : A'.ρ w' = (M * S)⁻¹.val * S.val := by
    conv_rhs => rw [← h2]
    rw [← Units.val_mul, Units.inv_mul_cancel_left]
  have h5 : A.ρ w = (M * C)⁻¹.val * C.val := by
    conv_rhs => rw [← h3]
    rw [← Units.val_mul, Units.inv_mul_cancel_left]
  rw [h4, h5, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  exact congrArg Units.val (by group)

end ArtinGaloisProofs.F8f_blk

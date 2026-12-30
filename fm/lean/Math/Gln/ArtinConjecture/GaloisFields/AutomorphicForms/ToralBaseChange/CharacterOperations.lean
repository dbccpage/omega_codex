import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.CharacterSumParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.PrimeDegreeTower
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open LocalCorrespondence (WD LF Ext)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement

section
variable {x : LF} {n : ℕ}

theorem one_mat (A : Matrix (Fin 1) (Fin 1) ℂ) : A = A 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine Matrix.ext fun a b => ?_
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp

theorem character_entry_mul (U : WD x 1) (g h : x.W) : U.ρ (g * h) 0 0 = U.ρ g 0 0 * U.ρ h 0 0 := by
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_one]

theorem charValue_one (U : WD x 1) : U.ρ 1 0 0 = 1 := by simp

theorem character_entry_ne_zero (U : WD x 1) (g : x.W) : U.ρ g 0 0 ≠ 0 := by
  intro h
  have := character_entry_mul U g g⁻¹
  rw [mul_inv_cancel, charValue_one, h, zero_mul] at this
  exact one_ne_zero this

theorem monodromy_eq_zero_of_dim_one (U : WD x 1) : U.N = 0 := by
  obtain ⟨k, hk⟩ := U.nil
  rw [one_mat U.N, smul_pow, one_pow] at hk
  have h0 : U.N 0 0 ^ k = 0 := by simpa using congrFun (congrFun hk 0) 0
  rw [one_mat U.N, eq_zero_of_pow_eq_zero h0, zero_smul]

def weilDeligneCharInv (U : WD x 1) : WD x 1 where
  ρ := { toFun := fun g => (U.ρ g 0 0)⁻¹ • 1
         map_one' := by simp
         map_mul' := fun g h => by rw [character_entry_mul, mul_inv, smul_mul_assoc, one_mul, smul_smul] }
  N := 0
  smooth := by
    convert U.smooth using 1
    ext g
    simp only [Set.mem_setOf_eq, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro h
      have := congrFun (congrFun h 0) 0
      rw [one_mat (U.ρ g)]
      simp at this
      simp [this]
    · intro h
      simp [h]
  nil := IsNilpotent.zero
  rel g := by simp
  ss g := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    have h1 : U.ρ g⁻¹ 0 0 = (U.ρ g 0 0)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← character_entry_mul, inv_mul_cancel, charValue_one])
    have h2 := U.ss g⁻¹
    rw [one_mat (U.ρ g⁻¹), h1] at h2
    exact h2

theorem weilDeligneCharInv_apply (U : WD x 1) (g : x.W) : (weilDeligneCharInv U).ρ g 0 0 = (U.ρ g 0 0)⁻¹ := by simp [weilDeligneCharInv]

theorem weilDeligneCharInv_unr {U : WD x 1} (h : U.Unr) : (weilDeligneCharInv U).Unr := by
  refine ⟨rfl, ?_⟩
  rw [eq_top_iff]
  intro v _
  have hv : v ∈ U.inv := h.2 ▸ trivial
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
  intro g hg
  have hU := hv g hg
  by_cases h0 : v 0 = 0
  · have : v = 0 := funext fun a => Subsingleton.elim a 0 ▸ h0
    simp [this]
  · have h1 : U.ρ g 0 0 = 1 := by
      have := congrFun hU 0
      rw [one_mat (U.ρ g)] at this
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at this
      exact mul_right_cancel₀ h0 (by rw [this, one_mul])
    simp [weilDeligneCharInv, h1]

theorem sum_of_mat {V : WD x n} {U : Fin n → WD x 1} (J : GL (Fin n) ℂ) (hN : V.N = 0)
    (h : ∀ w, V.ρ w * J.val = J.val * Matrix.diagonal fun k => (U k).ρ w 0 0) : WD.IsSum U 0 V := by
  refine ⟨by simp, fun k => Matrix.of fun a _ => J.val a k, ?_, fun k => ⟨by simp [hN, monodromy_eq_zero_of_dim_one], fun w => ?_⟩⟩
  · rw [eq_top_iff]
    intro v _
    have e : v = ∑ k, (Matrix.of fun a (_ : Fin 1) => J.val a k) *ᵥ (fun _ => (J⁻¹.val *ᵥ v) k) := by
      conv_lhs => rw [show v = J.val *ᵥ (J⁻¹.val *ᵥ v) by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]]
      funext a
      simp [Matrix.mulVec, dotProduct]
    rw [e]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k
      (LinearMap.mem_range_self (Matrix.of fun a (_ : Fin 1) => J.val a k).mulVecLin (fun _ => (J⁻¹.val *ᵥ v) k))
  · refine Matrix.ext fun a b => ?_
    rw [Subsingleton.elim b 0, Pi.zero_apply, ArtinGaloisProofs.f42.nrm_zero, one_smul]
    have := congrFun (congrFun (h w) a) k
    rw [Matrix.mul_apply, Matrix.mul_apply] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one]
    rw [this]
    simp [Matrix.diagonal_apply]

theorem sum_dual {V V' : WD x n} (hd : WD.IsDual V V') {W : Fin n → WD x 1} (hW : WD.IsSum W 0 V') :
    WD.IsSum (fun k => weilDeligneCharInv (W k)) 0 V := by
  obtain ⟨B, hBN, hB⟩ := hd
  obtain ⟨J, hJ, hJw, hJN⟩ := ArtinGaloisProofs.f42.sum_mat hW
  obtain ⟨J, rfl⟩ := hJ
  let Y : GL (Fin n) ℂ := B * J
  have hN' : V'.N = 0 := ArtinGaloisProofs.f42.sum_N_zero hW fun k => monodromy_eq_zero_of_dim_one (W k)
  have hN : V.N = 0 := by
    rw [hN', mul_zero, neg_zero] at hBN
    have := congrArg (· * B⁻¹.val) hBN
    simp only [zero_mul, mul_assoc, Units.mul_inv, mul_one] at this
    simpa using congrArg Matrix.transpose this
  have hYdet : IsUnit (Y.valᵀ) := (Matrix.isUnit_transpose (A := Y.val)).2 Y.isUnit
  obtain ⟨u, hu⟩ := hYdet
  refine sum_of_mat u⁻¹ hN fun w => ?_
  have h1 : (V.ρ w)ᵀ * Y.val * Matrix.diagonal (fun k => (W k).ρ w 0 0) = Y.val := by
    show (V.ρ w)ᵀ * (B.val * J.val) * _ = B.val * J.val
    calc (V.ρ w)ᵀ * (B.val * J.val) * Matrix.diagonal (fun k => (W k).ρ w 0 0)
        = (V.ρ w)ᵀ * B.val * (J.val * Matrix.diagonal (fun k => (W k).ρ w 0 0)) := by noncomm_ring
      _ = (V.ρ w)ᵀ * B.val * (V'.ρ w * J.val) := by rw [hJw]
      _ = ((V.ρ w)ᵀ * B.val * V'.ρ w) * J.val := by noncomm_ring
      _ = B.val * J.val := by rw [hB]
  have h2 : Matrix.diagonal (fun k => (W k).ρ w 0 0) * Y.valᵀ * V.ρ w = Y.valᵀ := by
    conv_rhs => rw [← h1]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, mul_assoc]
  have h3 : Y.valᵀ * V.ρ w = Matrix.diagonal (fun k => (weilDeligneCharInv (W k)).ρ w 0 0) * Y.valᵀ := by
    conv_rhs => rw [← h2]
    rw [← mul_assoc, ← mul_assoc, Matrix.diagonal_mul_diagonal]
    simp [weilDeligneCharInv_apply, character_entry_ne_zero]
  rw [← hu] at h3
  calc V.ρ w * u⁻¹.val
      = u⁻¹.val * (u.val * V.ρ w) * u⁻¹.val := by rw [← mul_assoc u⁻¹.val, Units.inv_mul, one_mul]
    _ = _ := by rw [h3, mul_assoc (u⁻¹.val), mul_assoc, Units.mul_inv, mul_one]

theorem isSemisimple_transpose_mulVecLin₃ {M : Matrix (Fin n) (Fin n) ℂ} (h : Module.End.IsSemisimple M.mulVecLin) :
    Module.End.IsSemisimple Mᵀ.mulVecLin := by
  have key : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (p : Polynomial ℂ),
      Polynomial.aeval A.mulVecLin p = (Polynomial.aeval A p).mulVecLin := fun A p =>
    Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' : _ ≃ₐ[ℂ] _) A p
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree ?_
  have h0 : Polynomial.aeval M (minpoly ℂ M.mulVecLin) = 0 := by
    refine Matrix.toLinAlgEquiv'.injective ?_
    rw [map_zero]
    exact (key M _).symm.trans (minpoly.aeval _ _)
  have ht : ∀ p : Polynomial ℂ, Polynomial.aeval Mᵀ p = (Polynomial.aeval M p)ᵀ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial k c => simp [Polynomial.aeval_monomial, Matrix.transpose_pow, Algebra.algebraMap_eq_smul_one]
  rw [key, ht, h0, Matrix.transpose_zero]
  exact map_zero Matrix.toLinAlgEquiv'

theorem dual_ex {V : WD x n} {U : Fin n → WD x 1} (h : WD.IsSum U 0 V) : ∃ V', WD.IsDual V V' := by
  obtain ⟨J, hJ, hJw, -⟩ := ArtinGaloisProofs.f42.sum_mat h
  obtain ⟨J, rfl⟩ := hJ
  have hN : V.N = 0 := ArtinGaloisProofs.f42.sum_N_zero h fun k => monodromy_eq_zero_of_dim_one (U k)
  have inv' : ∀ w, V.ρ w⁻¹ * V.ρ w = 1 := fun w => by rw [← map_mul, inv_mul_cancel, map_one]
  refine ⟨⟨⟨⟨fun w => (V.ρ w⁻¹)ᵀ, by simp⟩, fun g h => by simp [_root_.mul_inv_rev, Matrix.transpose_mul]⟩, 0, ?_,
    IsNilpotent.zero, fun w => by simp, fun w => ?_⟩, 1, by simp [hN], fun w => ?_⟩
  · convert V.smooth using 1
    ext w
    show (V.ρ w⁻¹)ᵀ = 1 ↔ V.ρ w = 1
    constructor
    · intro hw
      have := inv' w
      rw [show V.ρ w⁻¹ = 1 by simpa using congrArg Matrix.transpose hw, one_mul] at this
      exact this
    · intro hw
      have := inv' w
      rw [hw, mul_one] at this
      simp [this]
  · show Module.End.IsSemisimple ((V.ρ w⁻¹)ᵀ).mulVecLin
    exact isSemisimple_transpose_mulVecLin₃ (V.ss w⁻¹)
  · show (V.ρ w)ᵀ * (1 : GL (Fin n) ℂ).val * (V.ρ w⁻¹)ᵀ = (1 : GL (Fin n) ℂ).val
    rw [Units.val_one, mul_one, ← Matrix.transpose_mul, inv', Matrix.transpose_one]

end

theorem character_entry_eq_of_isRes {x y : LF} {e : Ext x y} {V : WD x 1} {U : WD y 1} (h : WD.IsRes e V U) {g' : y.W} {g : x.W}
    (hi : e.Im g' g) : U.ρ g' 0 0 = V.ρ g 0 0 := by
  obtain ⟨X, -, hX⟩ := h
  have := congrFun (congrFun (hX g' g hi) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one] at this
  have hne : X.val 0 0 ≠ 0 := by
    have := X.isUnit
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one] at this
    exact this.ne_zero
  exact mul_right_cancel₀ hne (this.trans (mul_comm _ _))

def extComp {x y z : LF} (e : Ext x y) (e' : Ext y z) : Ext x z where
  f := e'.f.comp e.f
  cont := e'.cont.comp e.cont
  b := e.b.trans e'.b
  comm a := by simp [e.comm, e'.comm]

theorem im_comp {x y z : LF} {e : Ext x y} {e' : Ext y z} {g'' : z.W} {g' : y.W} {g : x.W} (h : e.Im g' g)
    (h' : e'.Im g'' g') : (extComp e e').Im g'' g := fun t => by
  show e'.b (e.b (g.1.1 t)) = g''.1.1 (e'.b (e.b t))
  rw [h t, h']

theorem extensionNorm_congr {x y : LF} {e e' : Ext x y} (h : e.f = e'.f) (a : y.K) : e.nm a = e'.nm a := by
  unfold Ext.nm
  rw [h]

end ArtinGaloisProofs.CyclicTowerPrimeRefinement

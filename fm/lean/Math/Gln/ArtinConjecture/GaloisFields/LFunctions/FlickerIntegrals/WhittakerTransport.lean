import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfAdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerType
set_option autoImplicit false
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.a5_l5s
variable {x y : LF} {n r : ℕ}

theorem residueCard_place_eq_q (x : LF) : SymplecticTransfer.qv x.v = (x.q : ℝ) := rfl

theorem one_lt_q (x : LF) : 1 < (x.q : ℝ) := by rw [← residueCard_place_eq_q]; exact SymplecticTransfer.one_lt_residueCard₇ x.v

theorem surj (e : Ext y x) (he : e.deg = 1) : Function.Surjective e.f := by
  let _ := e.f.toAlgebra
  have h : Module.finrank y.K x.K = 1 := he
  obtain ⟨u, -, hu⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨c, hc⟩ := hu 1
  have hc' : e.f c * u = 1 := hc
  have c0 : e.f c ≠ 0 := fun h0 => by rw [h0, zero_mul] at hc'; exact one_ne_zero hc'.symm
  intro b
  obtain ⟨d, hd⟩ := hu b
  have hd' : e.f d * u = b := hd
  refine ⟨d / c, ?_⟩
  rw [map_div₀, ← hd', div_eq_iff c0, mul_assoc, mul_comm u, hc', mul_one]

def eqv (e : Ext y x) (he : e.deg = 1) : y.K ≃+* x.K :=
  RingEquiv.ofBijective e.f ⟨e.f.injective, surj e he⟩

theorem q_eq (e : Ext y x) (he : e.deg = 1) : y.q = x.q :=
  ExtensionUniformizerNorm.absNorm_eq_of_continuous_ringEquiv (eqv e he) e.cont

theorem norm_f (e : Ext y x) (he : e.deg = 1) (a : y.K) : ‖e.f a‖ = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hq : SymplecticTransfer.qv y.v = SymplecticTransfer.qv x.v := by rw [residueCard_place_eq_q, residueCard_place_eq_q, q_eq e he]
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow ha
  have hu : ‖e.f (SymplecticTransfer.unif y.v).val‖ = (SymplecticTransfer.qv x.v)⁻¹ := ExtensionUniformizerNorm.unif_map (eqv e he) e.cont hq
  have q0 : (0 : ℝ) < SymplecticTransfer.qv y.v := lt_trans one_pos (SymplecticTransfer.one_lt_residueCard₇ y.v)
  have h1 : ‖a * (SymplecticTransfer.unif y.v).val ^ k‖ = 1 := by
    rw [norm_mul, norm_zpow, SymplecticTransfer.norm_unif, hk, ← mul_zpow, mul_inv_cancel₀ q0.ne', _root_.one_zpow]
  have h2 := ExtensionUniformizerNorm.nrm_one e.f e.cont h1
  rw [map_mul, map_zpow₀, norm_mul, norm_zpow, hu, ← hq, _root_.inv_zpow] at h2
  rw [hk]
  exact eq_of_mul_inv_eq_one h2

def upE (e : Ext y x) : y.G n →* x.G n := Matrix.GeneralLinearGroup.map e.f

theorem extensionMap_apply (e : Ext y x) (g : y.G n) (i j : Fin n) : (upE e g).val i j = e.f (g.val i j) := rfl

theorem continuous_extensionMap (e : Ext y x) : Continuous (upE (n := n) e) :=
  Continuous.units_map (e.f.mapMatrix : Matrix (Fin n) (Fin n) y.K →+* _).toMonoidHom
    (continuous_id.matrix_map e.cont)

theorem extensionMap_surjective_of_deg_eq_one (e : Ext y x) (he : e.deg = 1) : Function.Surjective (upE (n := n) e) := fun g => by
  refine ⟨Matrix.GeneralLinearGroup.map ((eqv e he).symm : x.K →+* y.K) g, Units.ext (Matrix.ext fun i j => ?_)⟩
  exact (eqv e he).apply_symm_apply (g.val i j)

def pullbackIrreducible (e : Ext y x) (he : e.deg = 1) (σ : Irr x n) : Irr y n :=
  @Irr.mk y n σ.V σ.addCommGroup₂ σ.mod (σ.π.comp (upE e))
    (fun a => (σ.smooth a).preimage (continuous_extensionMap e))
    ((OrderIso.isSimpleOrder_iff (α := Subrepresentation (σ.π.comp (upE e))) (β := Subrepresentation σ.π)
      { toFun := fun p => ⟨p.toSubmodule, fun g v hv => by
          obtain ⟨g', rfl⟩ := extensionMap_surjective_of_deg_eq_one e he g
          exact p.apply_mem_toSubmodule g' hv⟩
        invFun := fun p => ⟨p.toSubmodule, fun g v hv => p.apply_mem_toSubmodule (upE e g) hv⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }).2 σ.irr)

def diagonalUnit (t : Fin n → y.Kˣ) : y.G n := SymplecticTransfer.dg t

theorem diagonalUnit_val (t : Fin n → y.Kˣ) : (diagonalUnit t).val = diagonal fun i => (t i).val := rfl

def tA (c : y.Kˣ) (i : Fin (r + 1)) : y.Kˣ := c ^ (r - i.val)

theorem tA_last_eq_one (c : y.Kˣ) : tA c (Fin.last r) = 1 := by simp [tA]

theorem tA_eq_mul_tA_succ (c : y.Kˣ) {i j : Fin (r + 1)} (h : i.val + 1 = j.val) : tA c i = c * tA c j := by
  have : r - i.val = (r - j.val) + 1 := by have := j.isLt; omega
  rw [tA, tA, this, pow_succ']

theorem tA_rev_mul_tA_eq_pow (c : y.Kˣ) (i : Fin (r + 1)) : tA c (Fin.rev i) * tA c i = c ^ r := by
  rw [tA, tA, ← pow_add, Fin.val_rev]
  congr 1
  have := i.isLt
  omega

def mv (e : Ext y x) (c : y.Kˣ) (W : x.G (r + 1) → ℂ) (g : y.G (r + 1)) : ℂ := W (upE e (diagonalUnit (tA c) * g))

theorem transport_mem_whittakerModel_pullback (e : Ext y x) (he : e.deg = 1) (c : y.Kˣ) (σ : Irr x (r + 1)) (ψ : AddChar x.K Circle)
    (χ : AddChar y.K Circle) (h : ∀ a, χ a = ψ (e.f (c.val * a))) {W} (hW : W ∈ σ.Wh ψ) :
    mv e c W ∈ (pullbackIrreducible e he σ).Wh χ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  refine ⟨Λ.comp (σ.π (upE e (diagonalUnit (tA c)))), a, fun u hu h1 (b : σ.V) => ?_, ?_⟩
  · set A : y.G (r + 1) := diagonalUnit (tA c)
    have hv : (A * u * A⁻¹).val = Matrix.of fun i j => (tA c i).val * u.val i j * ((tA c j)⁻¹ : y.Kˣ).val := by
      have : A⁻¹ = diagonalUnit fun j => (tA c j)⁻¹ := inv_eq_of_mul_eq_one_right (Units.ext (by
        simp [A, diagonalUnit_val, Matrix.diagonal_mul_diagonal]))
      rw [this]
      ext i j
      simp [A, diagonalUnit_val, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have e1 : upE e A * upE e u = upE e (A * u * A⁻¹) * upE e A := by
      rw [← map_mul, ← map_mul, inv_mul_cancel_right]
    show Λ (σ.π (upE e A) (σ.π (upE e u) b)) = _ * Λ (σ.π (upE e A) b)
    rw [← Module.End.mul_apply, ← map_mul, e1, map_mul, Module.End.mul_apply, hΛ]
    · congr 2
      rw [h, Finset.mul_sum, map_sum e.f]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum e.f]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rw [extensionMap_apply, hv, of_apply, tA_eq_mul_tA_succ c hij]
        congr 1
        have := (tA c j).ne_zero
        push_cast
        field_simp
      · simp
    · intro i j hij
      rw [extensionMap_apply, hv, of_apply, hu hij]
      simp
    · intro i
      rw [extensionMap_apply, hv, of_apply, h1 i]
      simp
  · funext g
    show Λ (σ.π (upE e (diagonalUnit (tA c) * g)) a) = Λ (σ.π (upE e (diagonalUnit (tA c))) (σ.π (upE e g) a))
    rw [map_mul, map_mul, Module.End.mul_apply]

theorem pull_gen (e : Ext y x) (he : e.deg = 1) (c : y.Kˣ) (σ : Irr x (r + 1)) (g : σ.Generic)
    (ψ : AddChar x.K Circle) (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    (χ : AddChar y.K Circle) (hχ : Continuous χ) (hχ1 : χ ≠ 1) (h : ∀ a, χ a = ψ (e.f (c.val * a))) :
    (pullbackIrreducible e he σ).Generic := by
  obtain ⟨W, hW, W0⟩ := g ψ hψ hψ1
  refine (LocalCorrespondence.generic_induced_data_holds.gen y _ _ χ hχ hχ1).2 ⟨mv e c W, ?_, fun h0 => W0 (funext fun g' => ?_)⟩
  · rw [← LocalCorrespondence.generic_induced_data_holds.wh]; exact transport_mem_whittakerModel_pullback e he c σ ψ χ h hW
  · obtain ⟨g, rfl⟩ := extensionMap_surjective_of_deg_eq_one e he g'
    have := congrFun h0 ((diagonalUnit (tA c))⁻¹ * g)
    simpa [mv] using this

def tg (g : y.G n) : y.G n :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((g⁻¹).valᵀ.submatrix Fin.rev id) (by
    show ((g⁻¹).valᵀ.submatrix (Fin.revPerm : Equiv.Perm (Fin n)) id).det ≠ 0
    rw [Matrix.det_permute, Matrix.det_transpose]
    exact mul_ne_zero (by exact_mod_cast Units.ne_zero _) ((g⁻¹).val.isUnit_iff_isUnit_det.1 (Units.isUnit _)).ne_zero)

theorem revInvTranspose_val (g : y.G n) : (tg g).val = (g⁻¹).valᵀ.submatrix Fin.rev id := rfl

theorem tilde_eq_apply_revInvTranspose (W : y.G n → ℂ) (g : y.G n) : tilde W g = W (tg g) := by
  rw [← LocalFunctionalEquation.ev_val W (tg g)]; rfl

theorem tilde_up (e : Ext y x) (W : x.G n → ℂ) (g : y.G n) : tilde W (upE e g) = W (upE e (tg g)) := by
  rw [← LocalFunctionalEquation.ev_val W (upE e (tg g))]
  show ev W _ = _
  congr 1

theorem mv_tilde (e : Ext y x) (c : y.Kˣ) (σ : Irr x (r + 1)) (ω : x.Kˣ →* ℂˣ) (hω : σ.IsCentralCharacter ω)
    (ψ : AddChar x.K Circle) {W} (hW : W ∈ σ.Wh ψ) (g : y.G (r + 1)) :
    tilde (mv e c W) g =
      (ω (Units.map (e.f : y.K →* x.K) (c ^ r)) : ℂ) * tilde W (upE e (diagonalUnit (tA c) * g)) := by
  obtain ⟨Λ, a, -, rfl⟩ := hW
  rw [tilde_eq_apply_revInvTranspose, tilde_up]
  have hm : diagonalUnit (tA c) * tg g = RamanujanSelberg.blockScalarDiagonal (r + 1) (c ^ r) * tg (diagonalUnit (tA c) * g) := by
    refine Units.ext ?_
    have hi : (diagonalUnit (tA (r := r) c))⁻¹ = diagonalUnit fun j => (tA c j)⁻¹ := inv_eq_of_mul_eq_one_right (Units.ext (by
      simp [diagonalUnit_val, Matrix.diagonal_mul_diagonal]))
    rw [Units.val_mul, Units.val_mul, revInvTranspose_val, revInvTranspose_val, _root_.mul_inv_rev, hi, Units.val_mul]
    ext i j
    simp only [RamanujanSelberg.blockScalarDiagonal, diagonalUnit_val, Matrix.diagonal_mul, submatrix_apply, id, transpose_apply, Matrix.mul_diagonal,
      i.isLt, if_true]
    rw [← tA_rev_mul_tA_eq_pow c i]
    push_cast
    field_simp [Units.ne_zero]
  show Λ (σ.π (upE e (diagonalUnit (tA c) * tg g)) a) = _ * Λ (σ.π (upE e (tg (diagonalUnit (tA c) * g))) a)
  have hd : upE e (RamanujanSelberg.blockScalarDiagonal (n := r + 1) (r + 1) (c ^ r)) = RamanujanSelberg.blockScalarDiagonal (r + 1) (Units.map (e.f : y.K →* x.K) (c ^ r)) := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [extensionMap_apply]
    simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, apply_ite e.f]
  rw [hm, map_mul, map_mul, Module.End.mul_apply, hd, hω, map_smul, smul_eq_mul]

theorem integral_diagonalUnit_left_translate (D : Ms y) (t : Fin n → y.Kˣ) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ (k : ℂ) (f : y.G n → ℂ), iwasawaIntegral₂ D (fun h => k * f (diagonalUnit t * h)) = k * C * iwasawaIntegral₂ D f := by
  obtain ⟨c, -, hc⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property y D n
  refine ⟨(((SymplecticTransfer.δnh y.v fun i => LocalLanglandsCorrespondence.psi.unitValuation (t i)) ^ 2 : ℝ) : ℂ), ?_, fun k f => ?_⟩
  · have h0 : 0 < SymplecticTransfer.δnh y.v fun i => LocalLanglandsCorrespondence.psi.unitValuation (t i) :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_trans one_pos (SymplecticTransfer.one_lt_residueCard₇ y.v)) _
    exact_mod_cast pow_ne_zero 2 h0.ne'
  · rw [hc, hc, RankinSelbergTheory.intN_const_mul₃ k fun h => f (diagonalUnit t * h)]
    show c * (k * AutomorphicRepresentationsGL.intN fun h => f (SymplecticTransfer.dg t * h)) = _
    rw [LocalLanglandsCorrespondence.psi.intN_dg_mul]
    ring

theorem norm_det (t : Fin n → y.Kˣ) :
    ∃ j : ℤ, ∀ s : ℂ, (‖(diagonalUnit t).val.det‖ : ℂ) ^ s = ((y.q : ℂ) ^ (-s)) ^ j := by
  have hd : (diagonalUnit t).val.det ≠ 0 := ((diagonalUnit t).val.isUnit_iff_isUnit_det.1 (Units.isUnit _)).ne_zero
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow hd
  refine ⟨-k, fun s => ?_⟩
  rw [hk, residueCard_place_eq_q, Complex.ofReal_zpow, Complex.ofReal_natCast, ← Complex.cpow_int_mul, ← Complex.cpow_intCast,
    ← Complex.cpow_mul _ (by simp [Complex.log_im, Complex.natCast_arg, Real.pi_pos])
      (by simp [Complex.log_im, Complex.natCast_arg, Real.pi_pos.le])]
  congr 1
  push_cast
  ring

end ArtinGaloisProofs.a5_l5s

import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5y_dual
open ArtinGaloisProofs.a5_l5s (tg revInvTranspose_val diagonalUnit diagonalUnit_val upE tilde_up)
variable {x : LF} {m : ℕ}

def th (g : x.G m) : x.G m :=
  ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩

theorem th_val (g : x.G m) : (th g).val = (g⁻¹).valᵀ := rfl
theorem th_inv_val (g : x.G m) : ((th g)⁻¹).val = g.valᵀ := rfl

theorem th_mul (g h : x.G m) : th (g * h) = th g * th h :=
  Units.ext (by rw [Units.val_mul, th_val, th_val, th_val, _root_.mul_inv_rev, Units.val_mul, transpose_mul])

theorem th_th (g : x.G m) : th (th g) = g :=
  Units.ext (by rw [th_val, th_inv_val, transpose_transpose])

theorem th_cont : Continuous (th (x := x) (m := m)) :=
  Units.continuous_iff.2 ⟨(Units.continuous_val.comp continuous_inv).matrix_transpose,
    Units.continuous_val.matrix_transpose⟩

theorem tg_eq_tg_one_mul_th (g : x.G m) : tg g = tg 1 * th g := by
  refine Units.ext ?_
  ext i j
  rw [Units.val_mul, revInvTranspose_val, revInvTranspose_val, th_val]
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem th_mem {g : x.G m} (hg : g ∈ RamanujanSelberg.KO x.v m) : th g ∈ RamanujanSelberg.KO x.v m := by
  rw [LocalFunctionalEquation.KO_eq_integralGL, SymplecticTransfer.mem_integralGLSubgroup] at hg ⊢
  exact ⟨fun i j => hg.2 j i, fun i j => hg.1 j i⟩

theorem tg_one_mem_KO : tg (1 : x.G m) ∈ RamanujanSelberg.KO x.v m := by
  have h1 : ∀ i j, ‖(tg (1 : x.G m)).val i j‖ ≤ 1 := fun i j => by
    rw [revInvTranspose_val]; simp only [inv_one, Units.val_one, transpose_one, submatrix_apply, one_apply]
    split_ifs <;> simp
  have h2 : (tg (1 : x.G m))⁻¹ = tg 1 := by
    refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, revInvTranspose_val]
    ext i j
    simp only [Units.val_one, inv_one, transpose_one, submatrix_apply, Matrix.mul_apply, one_apply, id_eq]
    rw [Fintype.sum_eq_single i.rev (fun l hl => by rw [if_neg (Ne.symm hl), zero_mul])]
    simp
  rw [LocalFunctionalEquation.KO_eq_integralGL, SymplecticTransfer.mem_integralGLSubgroup, h2]
  exact ⟨h1, h1⟩

def thK : RamanujanSelberg.KO x.v m ≃ₜ* RamanujanSelberg.KO x.v m where
  toFun k := ⟨th k.1, th_mem k.2⟩
  invFun k := ⟨th k.1, th_mem k.2⟩
  left_inv k := Subtype.ext (th_th k.1)
  right_inv k := Subtype.ext (th_th k.1)
  map_mul' a b := Subtype.ext (th_mul a.1 b.1)
  continuous_toFun := (th_cont.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (th_cont.comp continuous_subtype_val).subtype_mk _

theorem integral_comp_tg (D : Ms x) (f : x.G m → ℂ) : (∫ k, f (tg k.1) ∂D.dk m) = ∫ k, f k.1 ∂D.dk m := by
  have := D.haarK m
  have : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩
  have : CompactSpace (RamanujanSelberg.KO x.v m) := (LocalFunctionalEquation.integralGLContinuousMulEquiv x m).symm.toHomeomorph.compactSpace
  have := LocalFunctionalEquation.sc2 x.v m
  have : SecondCountableTopology (RamanujanSelberg.KO x.v m) := (LocalFunctionalEquation.integralGLContinuousMulEquiv x m).toHomeomorph.secondCountableTopology
  have := (thK (x := x) (m := m)).isHaarMeasure_map (D.dk m)
  have e : (D.dk m).map (thK (x := x) (m := m)) = D.dk m := by
    obtain ⟨c, -, h⟩ := SymplecticTransfer.haar_eq_smul ((D.dk m).map (thK (x := x) (m := m))) (D.dk m)
    have hu := congrArg (fun μ : Measure (RamanujanSelberg.KO x.v m) => μ Set.univ) h
    simp only [Measure.smul_apply] at hu
    rw [Measure.map_apply (map_continuous _).measurable MeasurableSet.univ, Set.preimage_univ, ENNReal.smul_def,
      smul_eq_mul] at hu
    have hc : (c : ENNReal) = 1 := by
      by_contra hne
      exact hne ((ENNReal.mul_eq_right (Measure.measure_univ_ne_zero.2 (NeZero.ne _)) (measure_ne_top _ _)).1 hu.symm)
    rw [h, show c = 1 by exact_mod_cast hc, one_smul]
  have a1 : (∫ k, f (tg k.1) ∂D.dk m) =
      ∫ k, f ((⟨tg 1, tg_one_mem_KO⟩ : RamanujanSelberg.KO x.v m) * thK k).1 ∂D.dk m := by
    refine integral_congr_ae (.of_forall fun k => ?_)
    exact congrArg f (tg_eq_tg_one_mul_th k.1)
  rw [a1]
  have a2 := integral_map_equiv (μ := D.dk m) (thK (x := x) (m := m)).toHomeomorph.toMeasurableEquiv
    (fun k => f ((⟨tg 1, tg_one_mem_KO⟩ : RamanujanSelberg.KO x.v m) * k).1)
  rw [show (D.dk m).map (thK (x := x) (m := m)).toHomeomorph.toMeasurableEquiv = D.dk m from e] at a2
  exact a2.symm.trans (integral_mul_left_eq_self (μ := D.dk m) (fun k : RamanujanSelberg.KO x.v m => f k.1) _)

theorem ev_diagonal_mul (f : x.G m → ℂ) (t : Fin m → x.Kˣ) (g : x.G m) :
    ev f (diagonal (fun i => (t i).val) * g.val) = f (diagonalUnit t * g) := by
  rw [← diagonalUnit_val, ← Units.val_mul, LocalFunctionalEquation.ev_val]

theorem tg_dgY_mul (t : Fin m → x.Kˣ) (g : x.G m) : tg (diagonalUnit t * g) = diagonalUnit (fun i => (t i.rev)⁻¹) * tg g := by
  have hi : (diagonalUnit t)⁻¹ = diagonalUnit fun i => (t i)⁻¹ := inv_eq_of_mul_eq_one_right (Units.ext (by
    simp [diagonalUnit_val, Matrix.diagonal_mul_diagonal]))
  refine Units.ext ?_
  ext i j
  rw [revInvTranspose_val, Units.val_mul, revInvTranspose_val, _root_.mul_inv_rev, hi, Units.val_mul, diagonalUnit_val, diagonalUnit_val]
  simp [Matrix.diagonal_mul]

theorem intN_comp_tg (D : Ms x) (f : x.G m → ℂ) : iwasawaIntegral₂ D (fun h => f (tg h)) = iwasawaIntegral₂ D f := by
  let E : (Fin m → ℤ) ≃ (Fin m → ℤ) :=
    { toFun := fun a i => -a i.rev
      invFun := fun a i => -a i.rev
      left_inv := fun a => by funext i; simp
      right_inv := fun a => by funext i; simp }
  unfold iwasawaIntegral₂
  conv_rhs => rw [← E.tsum_eq]
  refine tsum_congr fun a => ?_
  congr 1
  · refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
    show _ = (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * ((i.rev).val : ℤ)) * -a i.rev.rev)
    rw [Fin.rev_rev, Fin.val_rev]
    congr 1
    have := i.isLt
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · simp only [ev_diagonal_mul, tg_dgY_mul]
    rw [integral_comp_tg D (fun g => f (diagonalUnit (fun i => (D.ϖ ^ a i.rev)⁻¹) * g))]
    refine integral_congr_ae (.of_forall fun k => ?_)
    refine congrArg f ?_
    refine congrArg (fun t => diagonalUnit t * k.1) ?_
    funext i
    rw [← _root_.zpow_neg]
    rfl

theorem hat_trans (D : Ms x) (Fs : (Fin m → x.K) → ℂ) (a : x.G m) (b : Fin m → x.K) :
    hat D (fun v => Fs (v ᵥ* a.val)) b = ((‖a.val.det‖ : ℝ) : ℂ)⁻¹ * hat D Fs ((a⁻¹).val *ᵥ b) := by
  have e := ArtinGaloisProofs.WhittakerUnipotentIntegral₂.subst_vecMul D a Fs (fun w => (D.ψ (w ⬝ᵥ b) : ℂ))
  have d : ((‖a.val.det‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero a)
  unfold hat
  simp only [dotProduct_mulVec]
  rw [e, inv_mul_cancel_left₀ d]

theorem norm_det_dualInvolution (g : x.G m) : ‖(tg g).val.det‖ = ‖g.val.det‖⁻¹ := by
  have h : (tg g).val.det = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : x.K) * ((g⁻¹).val).det := by
    rw [revInvTranspose_val, ← det_transpose (g⁻¹).val]
    exact Matrix.det_permute Fin.revPerm _
  have e : (g⁻¹).val.det = (g.val.det)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← det_mul, Units.inv_mul, det_one]
  rw [h, norm_mul, e, norm_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m))) with hs | hs <;> simp [hs]

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

open ArtinGalois.EllipticWhittakerLocal in
theorem main {G : Glob F k} (r' : ℕ) (Q : QL G) (Fs : (Fin (r' + 1) → Q.y.K) → ℂ)
    (W'' : Q.x.G (r' + 1) → ℂ) (s : ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ Q.Dy (fun h : Q.y.G (r' + 1) => LocalCorrespondence.hat Q.Dy (fun xr => Fs (xr ᵥ* h.val)) (Q.eFirst (r' + 1)) *
      W'' (upG Q h) * ((‖Q.e.f h.val.det‖ : ℝ) : ℂ) ^ s) = Q.dualFlickerIntegral W'' Fs (1 - 2 * s) := by
  rw [← intN_comp_tg]
  unfold QL.dualFlickerIntegral QL.flickerIntegral
  refine congrArg (LocalCorrespondence.iwasawaIntegral₂ Q.Dy) (funext fun h => ?_)
  have hup : LocalCorrespondence.ev (tilde W'') (Q.up h.val) = W'' (upG Q (tg h)) := by
    rw [show Q.up h.val = (upE Q.e h).val from rfl, LocalFunctionalEquation.ev_val, tilde_up]
    rfl
  have hrow : ((tg h)⁻¹).val *ᵥ Q.eFirst (r' + 1) = h.val (Fin.last r') := by
    have hi : ((tg h)⁻¹).val = h.valᵀ.submatrix id Fin.rev := by
      refine inv_eq_left_inv ?_ |> fun e => (Matrix.coe_units_inv _).trans e
      rw [revInvTranspose_val]
      ext i j
      rw [Matrix.mul_apply, ← Equiv.sum_comp Fin.revPerm]
      simp only [Fin.revPerm_apply, submatrix_apply, id_eq, Fin.rev_rev]
      rw [← Matrix.mul_apply, ← transpose_mul, Units.inv_mul, transpose_one]
    have he : Q.eFirst (r' + 1) = Pi.single 0 1 := by
      funext i
      simp only [QL.eFirst, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
    rw [he, Matrix.mulVec_single_one, hi]
    funext i
    simp
  have hd : 0 < ‖h.val.det‖ := norm_pos_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero h)
  rw [hat_trans, hrow, hup, norm_det_dualInvolution]
  simp only [ArtinGaloisProofs.InertUnramifiedVector.norm_e, norm_det_dualInvolution]
  generalize ‖h.val.det‖ = d at hd ⊢
  have key : ((d⁻¹ : ℝ) : ℂ)⁻¹ * (((d⁻¹ ^ 2 : ℝ) : ℂ) ^ s) = ((d ^ 2 : ℝ) : ℂ) ^ ((1 - 2 * s) / 2) := by
    have hne : ((d ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hd 2).ne'
    have h2 : ((d ^ 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = (d : ℂ) := by
      rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ)) : ℂ) by simp, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hd.le]
    rw [inv_pow, Complex.ofReal_inv, Complex.ofReal_inv, inv_inv, Complex.inv_cpow _ _ ?_,
      show (1 - 2 * s) / 2 = 1 / 2 - s by ring, Complex.cpow_sub _ _ hne, h2, div_eq_mul_inv]
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  rw [← key]
  ring

end ArtinGaloisProofs.a5y_dual

theorem ArtinGalois.EllipticWhittakerLocal.yDual_holds : ArtinGalois.EllipticWhittakerLocal.InertDualStepAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertDualStepAllFields
  intro F k _ _ _ _ _ G r' Q _ Fs _ _ W'' _ _ s _
  exact ArtinGaloisProofs.a5y_dual.main r' Q Fs W'' s

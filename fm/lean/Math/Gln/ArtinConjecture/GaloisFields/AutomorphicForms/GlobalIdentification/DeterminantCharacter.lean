import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GlobalIdentification.SatakeEquality
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalParameterIdentity
open LocalCorrespondence (lf)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem localComponent_inverseTranspose_of_dual {G : RamanujanSelberg.G F n → ℂ} (hs : ArtinGalois.Aut.Sph (ArtinGaloisProofs.F8B_tw.du G)) (h0 : G ≠ 0) {v : RamanujanSelberg.Pl F}
    {σ : LocalCorrespondence.Irr (lf v) n} (h : ArtinGalois.Aut.Loc v (ArtinGaloisProofs.F8B_tw.du G) σ) : ArtinGalois.Aut.Loc v G (ArtinGaloisProofs.InverseTransposeDual.thTw σ) := by
  have hG : ArtinGaloisProofs.F8B_tw.mv ArtinGaloisProofs.F8B_tw.th 1 (ArtinGaloisProofs.F8B_tw.du G) = G := funext fun g => by
    simp [ArtinGaloisProofs.F8B_tw.mv_apply, ArtinGaloisProofs.F8B_tw.th_th]
  let R := ArtinGaloisProofs.GelfandKazhdanDual₂.reversalMatrix₄ n (v.adicCompletion F)
  let e : σ.V ≃ₗ[ℂ] σ.V := LinearEquiv.ofLinear (σ.π R) (σ.π R⁻¹)
    (by ext y; simp [← Module.End.mul_apply, ← map_mul]) (by ext y; simp [← Module.End.mul_apply, ← map_mul])
  have := ArtinGaloisProofs.F8B_tw.Good.loc ArtinGaloisProofs.F8B_tw.good_dualForm hs (ArtinGaloisProofs.F8B_tw.good_dualForm.sat _) (by rwa [hG])
    (ι := ArtinGaloisProofs.F8B_tw.th) (fun g => ArtinGaloisProofs.F8B_tw.th_jFin g) (π' := ArtinGaloisProofs.InverseTransposeDual.thTw σ) e (fun g y => ?_) h
  · rwa [hG] at this
  · rw [MonoidHom.one_apply, one_smul, ArtinGaloisProofs.F8B_tw.th_apply, ArtinGaloisProofs.GelfandKazhdanDual₂.star_eq]
    show σ.π R (σ.π (ArtinGalois.Fam.inverseTransposeHom₄ g) y) = σ.π (R * ArtinGalois.Fam.inverseTransposeHom₄ g * R⁻¹) (σ.π R y)
    have hy : ∀ y : σ.V, σ.π R⁻¹ (σ.π R y) = y := fun y => by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact congrArg _ (congrArg _ (hy y).symm)

def cT {χ : RamanujanSelberg.G F 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ) : RamanujanSelberg.G F n →* ℂ :=
  (ArtinGaloisProofs.e_tw.chr hχ).comp Matrix.GeneralLinearGroup.det

theorem good_tw {χ : RamanujanSelberg.G F 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ) (c : RamanujanSelberg.Pl F → ℂ) (hz : ∀ w, RamanujanSelberg.Sat w χ {c w}) :
    ArtinGaloisProofs.F8B_tw.Good (MonoidHom.id (RamanujanSelberg.G F n)) (cT hχ) (Equiv.refl _) (fun w a => a.map fun x => c w * x) where
  cusp ψ hψ := ArtinGaloisProofs.e_tw.cusp_twist hχ hψ
  sat ψ := Eventually.of_forall fun w a ha => ArtinGaloisProofs.e_tw.sat_twist hχ ha (hz w)
  surj g := ⟨g, rfl⟩
  ne g h := by
    have := ArtinGaloisProofs.e_tw.chr_norm hχ (Matrix.GeneralLinearGroup.det g)
    rw [show (ArtinGaloisProofs.e_tw.chr hχ) (Matrix.GeneralLinearGroup.det g) = 0 from h] at this
    simp at this


theorem conj_rpow (r : ℝ) (hr : 0 ≤ r) (m : ℂ) : star ((r : ℂ) ^ m) = (r : ℂ) ^ (star m) := by
  have h := Complex.cpow_conj (r : ℂ) m (by rw [Complex.arg_ofReal_of_nonneg hr]; exact Real.pi_ne_zero.symm)
  rw [Complex.conj_ofReal] at h
  exact h.symm

def normCpowCharacter₂ (v : RamanujanSelberg.Pl F) (s : ℂ) : (lf v).Kˣ →* ℂˣ where
  toFun y := Units.mk0 (((‖(y : (lf v).K)‖ : ℝ) : ℂ) ^ s) (by
    intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 y.ne_zero)) h.1)
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by
    simp only [Units.val_mul, norm_mul, Units.val_mk0]
    rw [Complex.ofReal_mul, ← Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)])

theorem isOpen_normCpowCharacter_det_eq_one (v : RamanujanSelberg.Pl F) (s : ℂ) :
    IsOpen {g : (lf v).G n | normCpowCharacter₂ v s (Matrix.GeneralLinearGroup.det g) = 1} := by
  let H : Subgroup ((lf v).G n) := ((normCpowCharacter₂ v s).comp Matrix.GeneralLinearGroup.det).ker
  have hKO : IsOpen (RamanujanSelberg.KO v n : Set ((lf v).G n)) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open
  have hle : RamanujanSelberg.KO v n ≤ H := fun k hk => by
    have h1 := ArtinGaloisProofs.UnramifiedTwistZeta.norm_det_of_mem_maximalCompact₆ (x := lf v) hk
    show normCpowCharacter₂ v s (Matrix.GeneralLinearGroup.det k) = 1
    refine Units.ext ?_
    show (((‖((Matrix.GeneralLinearGroup.det k : (lf v).Kˣ) : (lf v).K)‖ : ℝ) : ℂ) ^ s) = 1
    rw [Matrix.GeneralLinearGroup.val_det_apply, h1]; simp
  exact Subgroup.isOpen_mono hle hKO

theorem loc_tw_back {χ : RamanujanSelberg.G F 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ) (t : ℝ)
    (hq : ∀ w, RamanujanSelberg.Sat w χ {(RamanujanSelberg.q w : ℂ) ^ ((t : ℂ) * I)}) {v : RamanujanSelberg.Pl F}
    (hl : ∀ y : (lf v).Kˣ, χ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 y)) / χ 1 = ((‖(y : (lf v).K)‖ : ℝ) : ℂ) ^ (-((t : ℂ) * I)))
    {φ : RamanujanSelberg.G F n → ℂ} (hs : ArtinGalois.Aut.Sph (ArtinGaloisProofs.e_tw.twist hχ φ)) (h0 : φ ≠ 0) {τ : LocalCorrespondence.Irr (lf v) n}
    (h : ArtinGalois.Aut.Loc v (ArtinGaloisProofs.e_tw.twist hχ φ) τ) :
    ∃ τ' : LocalCorrespondence.Irr (lf v) n, ArtinGalois.Aut.Loc v φ τ' ∧ ∃ e : τ'.V ≃ₗ[ℂ] τ.V,
      ∀ g y, e (τ'.π g y) = (((‖(g : Matrix (Fin n) (Fin n) (lf v).K).det‖ : ℝ) : ℂ) ^ ((t : ℂ) * I)) • τ.π g (e y) := by
  have hz : ∀ w, RamanujanSelberg.Sat w (star χ) {star ((RamanujanSelberg.q w : ℂ) ^ ((t : ℂ) * I))} := fun w => by
    simpa using ArtinGaloisProofs.e_tw.sat_star (hq w)
  have Gd := good_tw (n := n) (ArtinGaloisProofs.e_tw.cusp_star hχ) _ hz
  have hback : ArtinGaloisProofs.F8B_tw.mv (MonoidHom.id _) (cT (ArtinGaloisProofs.e_tw.cusp_star hχ)) (ArtinGaloisProofs.e_tw.twist hχ φ) = φ :=
    ArtinGaloisProofs.InducedDatumPositivePairing.twist_back hχ φ
  refine ⟨ArtinGaloisProofs.F8B_tw.twIrr τ (normCpowCharacter₂ v ((t : ℂ) * I)) (isOpen_normCpowCharacter_det_eq_one v _), ?_, LinearEquiv.refl ℂ τ.V, fun g y => ?_⟩
  · have := ArtinGaloisProofs.F8B_tw.Good.loc Gd hs (Gd.sat _) (by rwa [hback]) (ι := MonoidHom.id _) (fun g => rfl)
      (π' := ArtinGaloisProofs.F8B_tw.twIrr τ (normCpowCharacter₂ v ((t : ℂ) * I)) (isOpen_normCpowCharacter_det_eq_one v _)) (LinearEquiv.refl ℂ τ.V) (fun g y => ?_) h
    · rwa [hback] at this
    · show ((normCpowCharacter₂ v ((t : ℂ) * I) (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) • τ.π g y = _
      congr 1
      show (((‖((Matrix.GeneralLinearGroup.det g : (lf v).Kˣ) : (lf v).K)‖ : ℝ) : ℂ) ^ ((t : ℂ) * I)) =
        ArtinGaloisProofs.e_tw.chr (ArtinGaloisProofs.e_tw.cusp_star hχ) (Matrix.GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v g))
      rw [ArtinGaloisProofs.InducedDatumPositivePairing.chr_star hχ, ArtinGaloisProofs.e_tw.chr_jFin_eq hχ, hl, conj_rpow _ (norm_nonneg _)]
      congr 1
      simp
  · show ((normCpowCharacter₂ v ((t : ℂ) * I) (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) • τ.π g y = _
    congr 1

end ArtinGaloisProofs.GlobalParameterIdentity

import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.BigCellIntegral
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.SmoothVectors
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

section loc
variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ}

theorem q_eq : (x.q : ℝ) = SymplecticTransfer.qv x.v := by simp [SymplecticTransfer.qv, LocalCorrespondence.LF.q]

theorem qv1 : (1 : ℝ) < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ x.v

theorem ϖ_norm (a : ℤ) : ‖(D.ϖ ^ a).val‖ = (SymplecticTransfer.qv x.v : ℝ) ^ (-a) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, LocalCorrespondence.LocalFunctionalEquation.norm_pi, _root_.inv_zpow']

def uniformizerPowerDiagonalUnit (μ : Fin r → ℤ) : x.G r :=
  ⟨diagonal fun i => (D.ϖ ^ μ i).val, diagonal fun i => ((D.ϖ ^ μ i)⁻¹).val,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; funext i; exact Units.mul_inv _,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; funext i; exact Units.inv_mul _⟩

theorem maximalCompact_norm_entries_le_one (k : RamanujanSelberg.KO x.v r) :
    (∀ i j, ‖k.1.val i j‖ ≤ 1) ∧ ∀ i j, ‖(k.1⁻¹).val i j‖ ≤ 1 :=
  (SymplecticTransfer.mem_integralGLSubgroup).1 (LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL x r ▸ k.2)

theorem maximalCompact_norm_det (k : RamanujanSelberg.KO x.v r) : ‖k.1.val.det‖ = 1 := by
  obtain ⟨h1, h2⟩ := maximalCompact_norm_entries_le_one k
  have a := (HasEntriesNormLe.det (A := k.1.val) (a := (1 : ℝ)) h1 zero_le_one)
  have b := (HasEntriesNormLe.det (A := (k.1⁻¹).val) (a := (1 : ℝ)) h2 zero_le_one)
  rw [one_pow] at a b
  have e : ‖k.1.val.det‖ * ‖(k.1⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, k.1.mul_inv, Matrix.det_one, norm_one]
  nlinarith [norm_nonneg k.1.val.det]

def pt (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) : x.G r := uniformizerPowerDiagonalUnit D μ * k.1

theorem pt_val (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) :
    (pt D μ k).val = diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val := rfl

theorem pt_det (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) : ‖(pt D μ k).val.det‖ = (SymplecticTransfer.qv x.v : ℝ) ^ (-∑ i, μ i) := by
  rw [pt_val, Matrix.det_mul, Matrix.det_diagonal, norm_mul, maximalCompact_norm_det, mul_one, norm_prod]
  simp only [ϖ_norm]
  rw [← Finset.sum_neg_distrib]
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ (SymplecticTransfer.residueCard_pos₃ _).ne', ih]

theorem cont_pt (μ : Fin r → ℤ) : Continuous (pt D μ) := continuous_const.mul continuous_subtype_val

theorem ev_pt (f : x.G r → ℂ) (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) :
    LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val) = f (pt D μ k) := LocalCorrespondence.LocalFunctionalEquation.ev_val f (pt D μ k)

theorem continuous_of_mem_Wh {σ : LocalCorrespondence.Irr x r} {ψ : AddChar x.K Circle} {W : x.G r → ℂ} (h : W ∈ σ.Wh ψ) : Continuous W := by
  obtain ⟨Λ, a, -, rfl⟩ := h
  exact ((ArtinGaloisProofs.SplitInversionFormula.lc_act σ a).comp Λ).continuous

theorem integral_dk_mul_left (g : x.G r) (hg : g ∈ RamanujanSelberg.KO x.v r) (f : x.G r → ℂ) :
    ∫ k, f (g * k.1) ∂D.dk r = ∫ k, f k.1 ∂D.dk r := by
  obtain ⟨c, -, hc⟩ := LocalCorrespondence.LocalFunctionalEquation.integral_dk_eq_mul_haarN D r
  rw [hc (fun h => f (g * h)), hc f]
  congr 1
  exact LocalCorrespondence.LocalFunctionalEquation.int_left x.v r (by rwa [← LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL]) f

end loc

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r M : ℕ}

def OrbitSideWhittakerWeight (n : ℕ) (W' : Q.x.G r → ℂ) (s : ℂ) (a : Q.x.G r) : ℂ := W' a * Q.absDetPow a (s - ((n : ℂ) - r - 1) / 2)

def fH (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (s : ℂ) (a : Q.x.G r) : ℂ :=
  Q.InertSliceIntegral n r Φ a * W' a * Q.absDetPow a s

def UnipotentIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (s : ℂ)
    (X : Matrix (Fin r) (Fin r) Q.x.K) : ℂ :=
  ∫ u : Tri r → Q.x.K, LocalCorrespondence.ev (fH Q n r Φ W' s) (Q.uK u * X) ∂mu Q.Dx (Tri r)

def IwasawaComparisonConstant (n r : ℕ) (ωP : Q.x.Kˣ →* ℂˣ) (s : ℂ) (l : Q.x.Kˣ) : ℂ :=
  ((‖(l : Q.x.K)‖ ^ r : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2 + s) * (ωP l : ℂ)

theorem Cl_ne (ωP : Q.x.Kˣ →* ℂˣ) (s : ℂ) (l : Q.x.Kˣ) : IwasawaComparisonConstant Q n r ωP s l ≠ 0 := by
  refine mul_ne_zero ?_ (ωP l).ne_zero
  rw [Ne, Complex.cpow_eq_zero_iff]
  rintro ⟨h, -⟩
  exact pow_ne_zero r (norm_ne_zero_iff.2 l.ne_zero) (Complex.ofReal_eq_zero.1 h)

theorem key (h : n = r + (M + r)) (hM : 0 < M) (hr : 0 < r) {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    {σ' : LocalCorrespondence.Irr Q.x r} {ωP : Q.x.Kˣ →* ℂˣ} (hcc : σ'.IsCentralCharacter ωP) {W' : Q.x.G r → ℂ} (hW : W' ∈ σ'.Wh Q.Dx.ψ⁻¹)
    (s : ℂ) (l : Q.x.Kˣ) (hl : (l : Q.x.K) = -(2 * Q.δv)) (a : Q.x.G r)
    (hint : Integrable (OrbitIntegrand Q hr Φ a.val) (mR Q n r)) :
    UnipotentIntegral Q n r Φ W' s ((l : Q.x.K) • a.val) =
      IwasawaComparisonConstant Q n r ωP s l * (OrbitSideWhittakerWeight Q n W' s a * ∫ p, OrbitIntegrand Q hr Φ a.val p ∂mR Q n r) := by
  obtain ⟨Λ, v, hΛ, rfl⟩ := hW
  have hda : a.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero a
  have hu : ∀ u : Tri r → Q.x.K, (Q.uK u).det ≠ 0 := fun u => by rw [det_uK_eq_one]; exact one_ne_zero
  have e : ∀ u : Tri r → Q.x.K, LocalCorrespondence.ev (fH Q n r Φ (fun g => Λ (σ'.π g v)) s) (Q.uK u * ((l : Q.x.K) • a.val)) =
      IwasawaComparisonConstant Q n r ωP s l * (((‖a.val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2 + s) * Λ (σ'.π a v)) *
        (conj (Q.inertSuperdiagonalCharacter (Q.uK u)) * J0 Q n r Φ (-(2 * Q.δv) • (Q.uK u * a.val))) := by
    intro u
    set U : Q.x.G r := GeneralLinearGroup.mkOfDetNeZero (Q.uK u) (hu u) with hU
    have hUv : U.val = Q.uK u := rfl
    have hv : (RamanujanSelberg.blockScalarDiagonal r l * (U * a) : Q.x.G r).val = Q.uK u * ((l : Q.x.K) • a.val) := by
      rw [Units.val_mul, Units.val_mul, hUv, Matrix.mul_smul]
      show diagonal _ * _ = _
      simp only [Fin.is_lt, if_true]
      rw [← Matrix.smul_eq_diagonal_mul]
    rw [← hv, LocalCorrespondence.LocalFunctionalEquation.ev_val, fH]
    have hW1 : Λ (σ'.π (RamanujanSelberg.blockScalarDiagonal r l * (U * a)) v) = (ωP l : ℂ) * (conj (Q.inertSuperdiagonalCharacter (Q.uK u)) * Λ (σ'.π a v)) := by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hcc, map_smul, smul_eq_mul, hΛ U ?_ ?_]
      · rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, hUv]
        rfl
      · intro i j hij
        simp only [id_eq] at hij
        rw [hUv, uK_apply_eq_ite, if_neg hij.ne', dif_neg (not_lt.2 hij.le)]
      · intro i
        rw [hUv, uK_apply_eq_ite, if_pos rfl]
    have hdet : ‖(RamanujanSelberg.blockScalarDiagonal r l * (U * a) : Q.x.G r).val.det‖ = ‖(l : Q.x.K)‖ ^ r * ‖a.val.det‖ := by
      rw [hv, Matrix.det_mul, det_uK_eq_one, one_mul, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow]
    have hJ : Q.InertSliceIntegral n r Φ (RamanujanSelberg.blockScalarDiagonal r l * (U * a)) = Q.absDetPow (RamanujanSelberg.blockScalarDiagonal r l * (U * a)) (((n : ℂ) - r - 1) / 2) *
        J0 Q n r Φ (-(2 * Q.δv) • (Q.uK u * a.val)) := by
      rw [← hl, ← Matrix.mul_smul, ← hv]
      rfl
    rw [hJ, hW1, QL.absDetPow, QL.absDetPow, hdet, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (norm_nonneg _),
      Complex.mul_cpow_ofReal_nonneg (by positivity) (norm_nonneg _), IwasawaComparisonConstant]
    have h1 : ((‖(l : Q.x.K)‖ ^ r : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_ne_zero r (norm_ne_zero_iff.2 l.ne_zero))
    have h2 : ((‖a.val.det‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hda)
    rw [Complex.cpow_add _ _ h1, Complex.cpow_add _ _ h2]
    ring
  rw [UnipotentIntegral, integral_congr_ae (Eventually.of_forall e), integral_const_mul, orbit Q h hM hr Φ a hint, OrbitSideWhittakerWeight, QL.absDetPow]
  have h2 : ((‖a.val.det‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hda)
  have hp : ((‖a.val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2 + s) =
      ((‖a.val.det‖ : ℝ) : ℂ) ^ (s - ((n : ℂ) - r - 1) / 2) * ((‖a.val.det‖ : ℝ) : ℂ) ^ (n - r - 1) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ h2]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [hp]
  ring

end ArtinGaloisProofs.InertUnfolding₂

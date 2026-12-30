import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.CentralElement
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CasselmanShalikaHeckeSums
open SymplecticTransfer LocalHarmonicAnalysis.Sph UnitarySimilitudeShimura.HeckePolynomialTransfer ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm

variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem exists_diagonal_eq_torus_mul_integralGL {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (l : Fin N → ℤ) :
    ∃ k ∈ IntegralGLSubgroup x.v (Fin N), uniformizerPowerDiagonal x ϖ l = tμ N x.v l * k := by
  have nϖ : ‖(ϖ : AdelicSymplecticBasics.Fv x.F x.v)‖ = qv x.v ^ (-1 : ℤ) := SymplecticTransfer.norm_of_val x.v hϖ
  have q0 := (residueCard_pos₃ x.v).ne'
  refine ⟨dg fun i => (unif x.v ^ l i)⁻¹ * ϖ ^ l i, diagonal_mem_integralGL_iff.2 fun i => ?_, Units.ext ?_⟩
  · rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_unif_zpow, Units.val_zpow_eq_zpow_val,
      norm_zpow, nϖ, ← _root_.zpow_mul, neg_one_mul, inv_mul_cancel₀ (zpow_ne_zero _ q0)]
  · show Matrix.diagonal _ = _
    rw [Units.val_mul, tμ, diagonalGL_val, diagonalGL_val, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Units.val_mul, mul_inv_cancel_left]

theorem delta_eq {m : ℕ} (l : Fin (m + 1) → ℤ) :
    ((δnh x.v l : ℝ) : ℂ) = (Real.sqrt x.q : ℂ) ^ (-(∑ i : Fin (m + 1), ((m : ℤ) - 2 * (i : ℤ)) * l i)) := by
  have q0 : (0 : ℝ) < qv x.v := residueCard_pos₃ x.v
  rw [← Complex.ofReal_zpow]; congr 1
  show _ = Real.sqrt (qv x.v) ^ _
  rw [δnh, ← Real.rpow_sum_of_pos q0, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul q0.le]
  congr 1
  push_cast
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem lastEntry_apply_fin_last {m : ℕ} (l : Fin (m + 1) → ℤ) : SymplecticTransfer.lastZ l = l (Fin.last m) := by
  simp only [SymplecticTransfer.lastZ, SymplecticTransfer.eA, dotProduct]
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ m := fun h => hb (Fin.ext (by simp [h]))
    simp [this]
  · simp

theorem schur_eq {m : ℕ} (l : Fin (m + 1) → ℤ) (y : Fin (m + 1) → ℂ) : schurIntWeight l y = SymplecticTransfer.schur l y := by
  unfold schurIntWeight SymplecticTransfer.schur; rw [lastEntry_apply_fin_last]; rfl

theorem sup_eq' (u : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv x.F x.v)) :
    SymplecticTransfer.supA u = ∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0 := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
  rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]

theorem ind_top : ind (Lj N N) = fun _ => (1 : ℤ) := funext fun i => by
  simp only [ind, Lj, Finset.mem_filter, Finset.mem_univ, true_and]; rw [if_pos (by omega)]

theorem zero_case {W : x.G N → ℂ} {α : Fin N → ℂ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ)
    (hK : ∀ k ∈ IntegralGLSubgroup x.v (Fin N), ∀ g, W (g * k) = W g) (hH : HeckeEig x α W) (h0 : ∃ i, α i = 0) (g : x.G N) :
    W g = 0 := by
  obtain ⟨i, hi⟩ := h0
  have := central hϖ hK hH (g * (tμ N x.v (ind (Lj N N)))⁻¹)
  rw [inv_mul_cancel_right, Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul] at this
  exact this

theorem one_case {W : x.G 1 → ℂ} {α : Fin 1 → ℂ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ)
    (hK : ∀ k ∈ IntegralGLSubgroup x.v (Fin 1), ∀ g, W (g * k) = W g) (hH : HeckeEig x α W) (h0 : α 0 ≠ 0) (k : ℤ) :
    W (tμ 1 x.v (fun _ => k)) = α 0 ^ k * W 1 := by
  have c := central hϖ hK hH
  rw [ind_top, Fin.prod_univ_one] at c
  have step : ∀ k : ℤ, W (tμ 1 x.v (fun _ => k + 1)) = α 0 * W (tμ 1 x.v (fun _ => k)) := fun k => by
    rw [show (fun _ : Fin 1 => k + 1) = (fun _ => k) + (fun _ => (1 : ℤ)) from rfl, tμ_add, c]
  induction k using Int.induction_on with
  | zero => simp [show (fun _ : Fin 1 => (0 : ℤ)) = 0 from rfl]
  | succ k ih =>
    rw [show ((k : ℤ) + 1) = (k : ℤ) + 1 from rfl, step, ih, zpow_add₀ h0, zpow_one]; ring
  | pred k ih =>
    have := step (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    rw [zpow_sub₀ h0, zpow_one]
    field_simp
    linear_combination -this
end ArtinGaloisProofs.CasselmanShalikaHeckeSums

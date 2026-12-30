import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.CutoffAverages
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation

theorem exists_kz_eq_sum_prod_exp (vdm : Bool) {h : ℕ} (η : Fin h → ℝ → ℂ) (j : ℤ) :
    ∃ (s : Equiv.Perm (Fin h) → ℂ) (k : Equiv.Perm (Fin h) → Fin h → ℕ),
      (∀ σ a, k σ a ≤ h) ∧ (∀ σ, ‖s σ‖ ≤ 1) ∧
      ∀ z : Fin h → ℂ, ArtinGalois.A9.kz vdm η j z =
        ∑ σ, s σ * ∏ a, hat (η a) (z a) * exp ((((j : ℝ) + k σ a : ℝ) : ℂ) * z a) := by
  cases vdm
  · refine ⟨fun σ => if σ = 1 then 1 else 0, fun _ _ => 0, fun _ _ => Nat.zero_le _,
      fun σ => by dsimp only; split_ifs <;> simp, fun z => ?_⟩
    rw [Finset.sum_eq_single 1 (fun σ _ hσ => by simp [hσ]) (by simp)]
    simp [ArtinGalois.A9.kz]
  · refine ⟨fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ), fun σ a => (σ.symm a : ℕ),
      fun σ a => (σ.symm a).2.le, fun σ => ?_, fun z => ?_⟩
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
    · simp only [ArtinGalois.A9.kz, if_pos, Matrix.det_apply', Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mul_assoc]
      refine congrArg _ ?_
      rw [← Equiv.prod_comp σ.symm (fun x => Matrix.vandermonde (fun a => exp (z a)) (σ x) x),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [Equiv.apply_symm_apply, Matrix.vandermonde_apply, ← Complex.exp_nat_mul]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def pw (W : TowerWithFamilies B) {h : ℕ} (ψ : Fin h → Option B.Form) (z : Fin h → ℂ) (p : B.P) : ℂ :=
  W.φ p * ArtinGalois.A9.az W ψ z (bar p)

theorem D_az_eq_exp_tsum {h : ℕ} (ψ : Fin h → Option B.Form) (z : Fin h → ℂ) :
    D W.φ (ArtinGalois.A9.az W ψ z) = exp (∑' p, pw W ψ z p) := rfl

variable {e₂ : ℝ} {N : ℕ} {KD : ℝ}

theorem pair_term (E : Env W c i e₂ N KD) (d : B.P → ℂ) (z : ℂ) (p : B.P) :
    W.φ p * sh d z (bar p) = sh W.φ z p * d (bar p) := by
  simp only [sh, placeNorm_bar₃ E.hM E.hB]; ring

theorem pw_eq_sum₂ (E : Env W c i e₂ N KD) {h : ℕ} (ψ : Fin h → Option B.Form) (z : Fin h → ℂ) (p : B.P) :
    pw W ψ z p = ∑ a, sh W.φ (z a) p * st (off W.S (dt B (ψ a))) (bar p) := by
  simp only [pw, ArtinGalois.A9.az, Finset.sum_apply, Finset.mul_sum, pair_term E]

theorem tame_T1 (E : Env W c i e₂ N KD) (hN : 1 ≤ N) {d : B.P → ℂ} (hd : T1 W c i d) :
    ArtinGalois.A6.Tame W c i N d := by
  have h := tame_mono (tame_single hd (u := 0) le_rfl) hN
  have e : sh d 0 = d := funext fun p => by simp [sh]
  rwa [e] at h

theorem exists_summable_majorant_sh_mul_st (E : Env W c i e₂ N KD) (hN : 1 ≤ N)
    (hS : ∀ a, ArtinGalois.A6.Tame W c i N a → Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2)
    {d : B.P → ℂ} (hd : T1 W c i d) :
    ∃ b : B.P → ℝ, (∀ p, 0 ≤ b p) ∧ Summable b ∧
      ∀ (z : ℂ) p, z.re = 2 * W.ι i → ‖sh W.φ z p * st d (bar p)‖ ≤ b p := by
  have hφ := tame_T1 E hN (d := W.φ) (Or.inl rfl)
  have hd' := tame_T1 E hN (T1_st E.hM E.hW hd)
  refine ⟨fun p => ‖sh W.φ (W.ι i / 2 : ℝ) p * sh (st d) (W.ι i / 2 : ℝ) (bar p)‖,
    fun p => norm_nonneg _, ((E.hM _ E.hB).2.2.2.2.2.2.1 _ _ (hS _ hφ) (hS _ hd')).1, fun z p hz => ?_⟩
  have h2 : (1 : ℝ) ≤ nm p := by
    have := two_le_placeNorm₂ E.hM E.hB p
    exact_mod_cast (by omega : 1 ≤ nm p)
  simp only [sh, norm_mul, placeNorm_bar₃ E.hM E.hB]
  rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast h2),
    Complex.norm_natCast_cpow_of_pos (by exact_mod_cast h2)]
  simp only [Complex.neg_re, Complex.ofReal_re, hz]
  have : (nm p : ℝ) ^ (-(2 * W.ι i)) ≤ (nm p : ℝ) ^ (-(W.ι i / 2)) * (nm p : ℝ) ^ (-(W.ι i / 2)) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le h2 (by linarith [E.hι])
  calc _ = ‖W.φ p‖ * ‖st d (bar p)‖ * (nm p : ℝ) ^ (-(2 * W.ι i)) := by ring
    _ ≤ ‖W.φ p‖ * ‖st d (bar p)‖ *
        ((nm p : ℝ) ^ (-(W.ι i / 2)) * (nm p : ℝ) ^ (-(W.ι i / 2))) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

theorem exists_majorant_pw_and_norm_D_az_le (E : Env W c i e₂ N KD) (hN : 1 ≤ N)
    (hS : ∀ a, ArtinGalois.A6.Tame W c i N a → Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2)
    {h : ℕ} (ψ : Fin h → Option B.Form) (hd : ∀ a, T1 W c i (off W.S (dt B (ψ a)))) :
    ∃ b : B.P → ℝ, Summable (fun p => ‖(b p : ℂ)‖) ∧ ∀ z : Fin h → ℂ, (∀ a, (z a).re = 2 * W.ι i) →
      (∀ p, ‖pw W ψ z p‖ ≤ b p) ∧ ‖D W.φ (ArtinGalois.A9.az W ψ z)‖ ≤ KD ^ h := by
  choose b hb0 hbs hbb using fun a => exists_summable_majorant_sh_mul_st E hN hS (hd a)
  refine ⟨fun p => ∑ a, b a p, ?_, fun z hz => ⟨fun p => ?_, ?_⟩⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    exact (summable_sum fun a (_ : a ∈ Finset.univ) => hbs a).abs
  · rw [pw_eq_sum₂ E]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hbb a _ p (hz a))
  · rw [D_az_eq_exp_tsum]
    simp only [pw_eq_sum₂ E]
    rw [Summable.tsum_finsetSum fun a _ => Summable.of_norm_bounded (hbs a) fun p => hbb a _ p (hz a),
      Complex.exp_sum, norm_prod]
    refine (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (g := fun _ => KD) ?_).trans (by simp)
    intro a _
    refine (E.hD _ _ ?_ ?_ _ (by rw [hz a]; linarith [E.hι]))
    · exact tame_T1 E hN (Or.inl rfl)
    · exact tame_T1 E hN (T1_st E.hM E.hW (hd a))

theorem eta_line {h : ℕ} {η : ℝ → ℂ} (hη : TwiceDiffBoundedCut 1 (-(h : ℝ)) h η) {ι k : ℝ} (hι : 0 ≤ ι) :
    let f : ℝ → ℂ := fun t => hat η ((2 * ι : ℝ) + t * I) * exp ((k : ℂ) * ((2 * ι : ℝ) + t * I))
    Integrable f ∧ ∫ t, ‖f t‖ ≤ 2 * Real.pi * (4 * h * Real.exp (2 * ι * (k + h))) := by
  intro f
  obtain ⟨h1, h2⟩ := hη.line (2 * ι)
  have hn : ∀ t, ‖f t‖ = ‖hat η ((2 * ι : ℝ) + t * I)‖ * Real.exp (2 * ι * k) := fun t => by
    simp [f, Complex.norm_exp]; ring_nf; simp
  refine ⟨h1.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop)) (c := Real.exp (2 * ι * k))
    (ae_of_all _ fun t => le_of_eq (by simp [Complex.norm_exp]; ring_nf)), ?_⟩
  simp only [hn, integral_mul_const]
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
  have e : Real.exp (2 * ι * -(h : ℝ)) ≤ Real.exp (2 * ι * h) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
  have := Real.pi_pos
  rw [mul_add (2 * ι), Real.exp_add]
  calc _ ≤ 2 * Real.pi * 1 * ((h : ℝ) - -(h : ℝ)) * (Real.exp (2 * ι * h) + Real.exp (2 * ι * h)) *
        Real.exp (2 * ι * k) := by
        have h0 : 0 ≤ 2 * Real.pi * 1 * ((h : ℝ) - -(h : ℝ)) :=
          mul_nonneg (by positivity) (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
        gcongr
    _ = _ := by ring

end ArtinGaloisProofs.CutoffMomentBound

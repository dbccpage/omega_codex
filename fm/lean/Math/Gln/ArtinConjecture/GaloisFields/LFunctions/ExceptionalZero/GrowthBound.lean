import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.ShiftedGramPositivity
set_option autoImplicit false
open NumberField Complex Filter Topology Metric
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4e
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem cond_one_le (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (π : (base T).Form) : 1 ≤ (base T).cond π := by
  show 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  apply one_le_mul_of_one_le_of_one_le
  · refine one_le_finprod fun v => ?_
    apply one_le_pow₀
    unfold RamanujanSelberg.q
    have : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
    exact_mod_cast this
  · refine Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun τ _ => ?_
    refine Multiset.prod_induction (fun x => 1 ≤ x) _ (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun z hz => ?_
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.1 hz
    simp

theorem sq_sh {B : Places} (d : B.P → ℂ) (hq : ∀ p : B.P, 0 < nm p) (y : ℝ) (p : B.P) :
    ‖sh d ((y / 2 : ℝ) : ℂ) p‖ ^ 2 = ‖d p‖ ^ 2 * (nm p : ℝ) ^ (-y) := by
  unfold sh
  rw [norm_mul, norm_primePowerNorm_cpow_neg p (hq p), mul_pow]
  congr 1
  rw [Complex.ofReal_re, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring

theorem D_diag {B : Places} (d : B.P → ℂ) (hq : ∀ p : B.P, 0 < nm p) (y : ℝ) :
    D (sh d (y : ℂ)) (st d) = Complex.exp ((∑' p, ‖d p‖ ^ 2 * (nm p : ℝ) ^ (-y) : ℝ) : ℂ) := by
  unfold D
  rw [pairing_shift_star_eq_tsum, Complex.ofReal_tsum]
  congr 2
  funext p
  rw [Complex.mul_conj, ← Complex.ofReal_neg, coef_pow (nm p) (-y)]
  push_cast
  rw [Complex.normSq_eq_norm_sq]
  push_cast
  ring
where
  coef_pow (n : ℕ) (s : ℝ) : (n : ℂ) ^ (s : ℂ) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl

theorem growth {B : Base} (W : TowerWithFamilies B) (hq : ∀ p : B.P, 0 < nm p) (π π' : B.Form) (gij gii gjj : ℂ → ℂ)
    (hij : ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W π π' gij) (hii : ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W π π gii) (hjj : ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W π' π' gjj)
    (hsi : ∀ y > (0 : ℝ), Summable fun p => ‖sh (W.dat π) y p‖ ^ 2)
    (hsj : ∀ y > (0 : ℝ), Summable fun p => ‖sh (W.dat π') y p‖ ^ 2)
    (M R₀ τ : ℝ) (hM : 0 < M)
    (hup : ∀ g ∈ [gij, gii, gjj], ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 → ‖z‖ ≤ R₀ → ‖g z‖ ≤ M)
    (hR : 1 + |τ| ≤ R₀) :
    ∀ w ∈ closedBall (((1 / 5 : ℝ)) : ℂ) (4 * (1 / 5)),
      ‖gij (w + τ * I)‖ ≤ Real.exp (Real.log (50 * M ^ 2)) * ‖gij (((1 / 5 : ℝ) : ℂ) + τ * I)‖ := by
  intro w hw
  set di := W.dat π
  set dj := W.dat π'
  have hsum : ∀ d : B.P → ℂ, (∀ y > (0 : ℝ), Summable fun p => ‖sh d y p‖ ^ 2) →
      Summable fun p => ‖d p‖ ^ 2 * (nm p : ℝ) ^ (-(1 / 10 : ℝ)) := fun d hd =>
    (hd (1 / 20) (by norm_num)).congr fun p => by
      have := sq_sh d hq (1 / 10) p
      norm_num at this ⊢
      exact this
  have hN : ∀ (d : B.P → ℂ) (g : ℂ → ℂ) (ρ : B.Form), W.dat ρ = d → ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W ρ ρ g → g ∈ [gij, gii, gjj] →
      Real.exp (∑' p, ‖d p‖ ^ 2 * (nm p : ℝ) ^ (-(1 / 10 : ℝ))) ≤ 10 * M := by
    intro d g ρ hd hg hmem
    have h1 := hg.2 ((1 / 10 : ℝ) : ℂ) (by norm_num)
    rw [if_pos rfl, hd, D_diag d hq] at h1
    have h2 := hup g hmem ((1 / 10 : ℝ) : ℂ) (by norm_num) (by norm_num)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; rw [abs_of_pos (by norm_num)]; linarith [abs_nonneg τ])
    rw [h1, norm_mul, Complex.norm_exp, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)] at h2
    linarith
  have hNi := hN di gii π rfl hii (by simp)
  have hNj := hN dj gjj π' rfl hjj (by simp)
  set Ni := ∑' p, ‖di p‖ ^ 2 * (nm p : ℝ) ^ (-(1 / 10 : ℝ))
  set Nj := ∑' p, ‖dj p‖ ^ 2 * (nm p : ℝ) ^ (-(1 / 10 : ℝ))
  set u₀ : ℂ := ((1 / 5 : ℝ) : ℂ) + τ * I
  have hu₀ : u₀.re = 1 / 5 := by simp [u₀]
  have hbd : ∀ p, ‖di p * conj (dj p) * (nm p : ℂ) ^ (-u₀)‖ ≤
      (‖di p‖ ^ 2 * (nm p : ℝ) ^ (-(1 / 10 : ℝ)) + ‖dj p‖ ^ 2 * (nm p : ℝ) ^ (-(1 / 10 : ℝ))) / 2 := fun p => by
    have h := term_le di dj p (hq p) (1 / 10) u₀ (by rw [hu₀]; norm_num)
    rw [sq_sh di hq, sq_sh dj hq] at h
    exact h
  have hs2 : Summable fun p =>
      (‖di p‖ ^ 2 * (nm p : ℝ) ^ (-(1 / 10 : ℝ)) + ‖dj p‖ ^ 2 * (nm p : ℝ) ^ (-(1 / 10 : ℝ))) / 2 :=
    ((hsum di hsi).add (hsum dj hsj)).div_const 2
  have hpr : ‖pr (sh di u₀) (st dj)‖ ≤ (Ni + Nj) / 2 := by
    rw [pairing_shift_star_eq_tsum]
    have hsn : Summable fun p => ‖di p * conj (dj p) * (nm p : ℂ) ^ (-u₀)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hs2
    calc ‖∑' p, di p * conj (dj p) * (nm p : ℂ) ^ (-u₀)‖ ≤ ∑' p, ‖di p * conj (dj p) * (nm p : ℂ) ^ (-u₀)‖ :=
          norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' p, (‖di p‖ ^ 2 * (nm p : ℝ) ^ (-(1 / 10 : ℝ)) + ‖dj p‖ ^ 2 * (nm p : ℝ) ^ (-(1 / 10 : ℝ))) / 2 :=
          hsn.tsum_le_tsum hbd hs2
      _ = (Ni + Nj) / 2 := by
          rw [tsum_div_const, (hsum di hsi).tsum_add (hsum dj hsj)]
  have hlow : 1 / (50 * M) ≤ ‖gij u₀‖ := by
    rw [hij.2 u₀ (by rw [hu₀]; norm_num), norm_mul]
    have hD : Real.exp (-((Ni + Nj) / 2)) ≤ ‖D (sh di u₀) (st dj)‖ := by
      unfold D
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      have := Complex.abs_re_le_norm (pr (sh di u₀) (st dj))
      have := neg_abs_le (pr (sh di u₀) (st dj)).re
      linarith
    have hE : 1 / (10 * M) ≤ Real.exp (-((Ni + Nj) / 2)) := by
      have h1 : Real.exp ((Ni + Nj) / 2) ≤ 10 * M := by
        have : Real.exp ((Ni + Nj) / 2) ^ 2 = Real.exp Ni * Real.exp Nj := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
        nlinarith [Real.exp_pos ((Ni + Nj) / 2), Real.exp_pos Ni, Real.exp_pos Nj,
          mul_le_mul hNi hNj (Real.exp_pos Nj).le (by linarith)]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) h1
    have hF : 1 / 5 ≤ ‖(if π = π' then u₀ else 1)‖ := by
      split_ifs
      · calc (1 / 5 : ℝ) = |u₀.re| := by rw [hu₀]; norm_num
          _ ≤ ‖u₀‖ := Complex.abs_re_le_norm u₀
      · simp; norm_num
    calc 1 / (50 * M) = (1 / 5) * (1 / (10 * M)) := by field_simp; ring
      _ ≤ ‖(if π = π' then u₀ else 1)‖ * ‖D (sh di u₀) (st dj)‖ :=
          mul_le_mul hF (hE.trans hD) (by positivity) (norm_nonneg _)
  have hwd : ‖w - ((1 / 5 : ℝ) : ℂ)‖ ≤ 4 * (1 / 5) := by simpa [dist_eq_norm] using hw
  have hre : |w.re - 1 / 5| ≤ 4 * (1 / 5) := by
    have := Complex.abs_re_le_norm (w - ((1 / 5 : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have hwn : ‖w‖ ≤ 1 := by
    have := norm_sub_norm_le w ((1 / 5 : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at this
    linarith
  have hupw : ‖gij (w + τ * I)‖ ≤ M := by
    apply hup gij (by simp) _
    · simp; linarith [(abs_le.1 hre).1]
    · simp; linarith [(abs_le.1 hre).2]
    · calc ‖w + τ * I‖ ≤ ‖w‖ + ‖(τ : ℂ) * I‖ := norm_add_le _ _
        _ ≤ 1 + |τ| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith
        _ ≤ R₀ := hR
  rw [Real.exp_log (by positivity)]
  calc ‖gij (w + τ * I)‖ ≤ M := hupw
    _ = 50 * M ^ 2 * (1 / (50 * M)) := by field_simp
    _ ≤ 50 * M ^ 2 * ‖gij u₀‖ := mul_le_mul_of_nonneg_left hlow (by positivity)
end ArtinGaloisProofs.a4e

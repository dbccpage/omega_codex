import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.Constants
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

theorem block_clearing_main {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) {h : ℕ}
    (ψ : Fin h → Option B.Form) (y' : ℝ) (cf : List (Ptc B)) (υ : ℝ) (γ Kb Cc : ℝ) (q : ℂ[X])
    (hT : 3 ≤ W.T i) (hι1 : W.ι i ≤ 1) (hy : 0 ≤ y') (hy1 : y' ≤ 1 / 2) (hyγ : 3 * y' ≤ γ) (hγ : 0 < γ)
    (hψ : ∀ k, (ψ k = none ∨ ∃ π, ψ k = some π ∧ B.rank π ≤ c.R) ∧ cd B (ψ k) ≤ W.T i)
    (hcf : cf.length ≤ c.R) (hcf2 : ∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = y' ∧ |ξ.2.im| ≤ 3 * W.H c i)
    (hsrc : ∀ x : B.P → ℂ, (x = W.φ ∨ ∃ π, B.rank π ≤ c.R ∧ B.cond π ≤ W.T i ^ c.C₁ ∧ x = W.dat π) →
      nsq (sh x ((W.ι i / 2 : ℝ) : ℂ)) ≤ Real.log (W.T i))
    (cc : Fin h → B.P → ℂ)
    (hcc : ∀ k, (∀ p, ‖cc k p‖ = ‖off W.S (dt B (ψ k)) p‖) ∨ ∀ p, ‖cc k p‖ = ‖off W.S (dt B (ψ k)) (bar p)‖)
    (ee : B.P → ℂ) (hee : (∀ p, ‖ee p‖ = ‖W.φ p‖) ∨ ∀ p, ‖ee p‖ = ‖W.φ (bar p)‖)
    (ω l : ℂ) (hωr : ω.re = y' + W.ι i) (hωi : |ω.im| ≤ 3 * W.T i + |υ|) (hlr : l.re = 3 * y' + W.ι i)
    (X : (Fin h → ℂ) → ℂ)
    (hX : ∀ z : Fin h → ℂ, (∀ k, (z k).re = 2 * y' + 2 * W.ι i) → X z = exp (∑' p,
      (ee p * (nm p : ℂ) ^ (-ω) * (1 - (nm p : ℂ) ^ (-l)) +
        ∑ k, cc k p * (nm p : ℂ) ^ (-(z k)) * (nm p : ℂ) ^ ω * (1 - (nm p : ℂ) ^ (-l))) * W.J cf (bar p)))
    (hq : q ≠ 0) (Gb : Fin h → Fin cf.length → ℂ → ℂ)
    (hGa : ∀ k j, AnalyticOnNhd ℂ (Gb k j) {v | -γ ≤ v.re ∧ v.re ≤ 1})
    (hGb : ∀ k j (v : ℂ), -γ ≤ v.re → v.re ≤ 1 →
      ‖Gb k j v‖ ≤ Kb * (cd B (ψ k) * B.cond (cf.get j).1 * (1 + ‖v‖)) ^ Cc)
    (hGe : ∀ k j (v : ℂ), 0 < v.re → v.re ≤ 1 →
      Gb k j v = q.eval (exp v) * D (sh (cc k) v) (W.dat (B.star (cf.get j).1))) :
    ∃ P : ℂ[X], P.Monic ∧ P.natDegree = cf.length * q.natDegree ∧
      PolesClearedBy (2 * W.ι i) (2 * y' + 2 * W.ι i)
        (Kf h c.R q Kb Cc * W.T i ^ PoleClearingExponent h c.R c.C₁ Cc * (1 + |υ|) ^ PoleClearingExponent h c.R c.C₁ Cc) (PoleClearingExponent h c.R c.C₁ Cc) P X := by
  have hB : ∀ p : B.P, 1 ≤ nm p := one_le_nm₃ hW
  have hC1 : 1 ≤ c.C₁ := hW.A1.2.1
  set T := W.T i with hTd
  set ι := W.ι i with hιd
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hι : 0 < ι := by simp only [hιd, TowerWithFamilies.ι, TowerWithFamilies.𝓛]; exact one_div_pos.2 hL
  have hξ : ∀ j : Fin cf.length, W.Pool c i (cf.get j).1 ∧ (cf.get j).2.re = y' ∧ |(cf.get j).2.im| ≤ 3 * W.H c i :=
    fun j => hcf2 _ (List.get_mem cf j)
  have npn : ∀ (p : B.P) (z : ℂ), ‖(nm p : ℂ) ^ z‖ = (nm p : ℝ) ^ z.re := fun p z =>
    Complex.norm_natCast_cpow_of_pos (by have := hB p; omega) z
  set hmb : Fin cf.length → B.P → ℂ := fun j p => W.hm (cf.get j) (bar p) with hmbd
  set hpb : Fin cf.length → B.P → ℂ := fun j p => W.hp (cf.get j) (bar p) with hpbd
  set dm : Fin cf.length → B.P → ℂ := fun j p => W.dat (B.star (cf.get j).1) (bar p) with hdmd
  set dp : Fin cf.length → B.P → ℂ := fun j p => W.dat (cf.get j).1 (bar p) with hdpd
  set E : B.P → ℂ := fun p => ee p * (nm p : ℂ) ^ (-ω) * (1 - (nm p : ℂ) ^ (-l)) with hEd
  have hω : ∀ p : B.P, ‖(nm p : ℂ) ^ ω‖ = (nm p : ℝ) ^ (y' + ι) := fun p => by rw [npn, hωr]
  have hl : ∀ p : B.P, ‖(nm p : ℂ) ^ (-l)‖ = (nm p : ℝ) ^ (-(3 * y' + ι)) := fun p => by
    rw [npn, Complex.neg_re, hlr]
  have hm : ∀ j p, ‖hmb j p‖ = ‖dm j p‖ * (nm p : ℝ) ^ y' := fun j p => by
    simp only [hmbd, hdmd, TowerWithFamilies.hm, sh]; rw [norm_mul, npn, (bar_bar_and_norm_bar_and_place_bar p).2.1, neg_neg, (hξ j).2.1]
  have hp : ∀ j p, ‖hpb j p‖ = ‖dp j p‖ * (nm p : ℝ) ^ (-y') := fun j p => by
    simp only [hpbd, hdpd, TowerWithFamilies.hp, sh]; rw [norm_mul, npn, (bar_bar_and_norm_bar_and_place_bar p).2.1, Complex.neg_re, (hξ j).2.1]
  have hE : ∀ p, ‖E p‖ ≤ 2 * ‖ee p‖ * (nm p : ℝ) ^ (-(y' + ι)) := fun p => by
    have hN : (1:ℝ) ≤ nm p := by exact_mod_cast hB p
    have h1 : ‖1 - (nm p : ℂ) ^ (-l)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, hl]
      have : (nm p : ℝ) ^ (-(3 * y' + ι)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
      linarith
    simp only [hEd]
    rw [norm_mul, norm_mul, npn, Complex.neg_re, hωr]
    calc ‖ee p‖ * (nm p : ℝ) ^ (-(y' + ι)) * ‖1 - (nm p : ℂ) ^ (-l)‖ ≤ ‖ee p‖ * (nm p : ℝ) ^ (-(y' + ι)) * 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  set L := Real.log T with hLd
  have hTC : T ≤ T ^ c.C₁ := by
    have := Real.rpow_le_rpow_of_exponent_le hT1 hC1; rwa [Real.rpow_one] at this
  have Uof : ∀ (x y : B.P → ℂ), (x = W.φ ∨ ∃ π, B.rank π ≤ c.R ∧ B.cond π ≤ T ^ c.C₁ ∧ x = W.dat π) →
      ((∀ p, ‖y p‖ = ‖x p‖) ∨ ∀ p, ‖y p‖ = ‖x (bar p)‖) →
      Summable (fun p => U y ι p ^ 2) ∧ ∑' p, U y ι p ^ 2 ≤ L := fun x y hx hy => by
    refine summable_sq_and_tsum_sq_le hW x ι L (summable_source_norm_sq hW x ?_ (ι / 2) (by linarith)) (hsrc x hx) y hy
    rcases hx with hx | ⟨π, hπ, -, hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨π, hπ, hx⟩
  have srcψ : ∀ k, off W.S (dt B (ψ k)) = W.φ ∨
      ∃ π, B.rank π ≤ c.R ∧ B.cond π ≤ T ^ c.C₁ ∧ off W.S (dt B (ψ k)) = W.dat π := fun k => by
    rcases (hψ k).1 with h0 | ⟨π, hπ, hr⟩
    · left; rw [h0]; rfl
    · right; refine ⟨π, hr, ?_, by rw [hπ]; rfl⟩
      have := (hψ k).2; rw [hπ] at this; simp only [cd] at this; linarith
  have hpool : ∀ j : Fin cf.length, B.rank (cf.get j).1 ≤ c.R ∧ B.cond (cf.get j).1 ≤ T ^ c.C₁ := fun j =>
    ⟨(hξ j).1.1, by have := (hξ j).1.2; simpa [TowerWithFamilies.H] using this⟩
  have hS := summable_majorant_and_tsum_le cc ee dm dp ι L (fun k => Uof _ _ (srcψ k) (hcc k)) (Uof _ _ (Or.inl rfl) hee)
    (fun j => Uof (W.dat (B.star (cf.get j).1)) _ (Or.inr ⟨_, by rw [(hW.a4.star _).2.1]; exact (hpool j).1,
      by rw [(hW.a4.star _).2.2.1]; exact (hpool j).2, rfl⟩) (Or.inr fun p => rfl))
    (fun j => Uof (W.dat (cf.get j).1) _ (Or.inr ⟨_, (hpool j).1, (hpool j).2, rfl⟩) (Or.inr fun p => rfl))
  set σ : Fin cf.length → ℂ := fun j => ω + (cf.get j).2 with hσd
  have hσr : ∀ j, (σ j).re = 2 * y' + ι := fun j => by
    simp only [hσd, Complex.add_re, hωr, (hξ j).2.1]; ring
  set Λ : Fin h → Fin cf.length → ℝ := fun k j => cd B (ψ k) * B.cond (cf.get j).1 with hΛd
  have cd1 : ∀ k, 1 ≤ cd B (ψ k) := fun k => by
    rcases (hψ k).1 with h0 | ⟨π, hπ, -⟩
    · rw [h0]; simp [cd]
    · rw [hπ]; simp only [cd]; exact (hW.a4.rank π).2
  have hΛ : ∀ k j, 1 ≤ Λ k j := fun k j => one_le_mul_of_one_le_of_one_le (cd1 k) (hW.a4.rank _).2
  set Cp := max Cc 0 with hCpd
  have hCp : 0 ≤ Cp := le_max_right _ _
  set V := Real.log (1 + |υ|) with hVd
  have hV : 0 ≤ V := Real.log_nonneg (by linarith [abs_nonneg υ])
  set e := (1 + 2 * c.C₁) * Cp with hed
  set M₀ := ‖q.leadingCoeff‖⁻¹ * Real.exp (2 * q.natDegree) * max Kb 0 * 10 ^ Cp with hM₀d
  have hΛσ : ∀ k j, Λ k j * (1 + ‖σ j‖) ≤ 10 * (T * T ^ c.C₁ * T ^ c.C₁) * (1 + |υ|) := fun k j => by
    have hTC1 : 1 ≤ T ^ c.C₁ := by linarith
    have hΛle : Λ k j ≤ T * T ^ c.C₁ := mul_le_mul (hψ k).2 (hpool j).2 (by linarith [(hW.a4.rank (cf.get j).1).2]) hT0.le
    have hσn : 1 + ‖σ j‖ ≤ 10 * T ^ c.C₁ * (1 + |υ|) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (σ j)
      have h2 : |(σ j).re| ≤ 2 := by rw [hσr, abs_of_nonneg (by linarith)]; linarith
      have h3 : |(σ j).im| ≤ 3 * T + |υ| + 3 * T ^ c.C₁ := by
        simp only [hσd, Complex.add_im]
        have := (hξ j).2.2; simp only [TowerWithFamilies.H] at this
        calc |ω.im + (cf.get j).2.im| ≤ |ω.im| + |(cf.get j).2.im| := abs_add_le _ _
          _ ≤ _ := by linarith
      nlinarith [abs_nonneg υ]
    calc Λ k j * (1 + ‖σ j‖) ≤ (T * T ^ c.C₁) * (10 * T ^ c.C₁ * (1 + |υ|)) :=
          mul_le_mul hΛle hσn (by positivity) (by positivity)
      _ = _ := by ring
  have hM : ∀ k j, ‖(q.leadingCoeff * exp (-σ j) ^ q.natDegree)⁻¹‖ * max Kb 0 * (Λ k j * (1 + ‖σ j‖)) ^ Cp ≤
      M₀ * Real.exp (e * L + Cp * V) := fun k j => by
    have e1 : ‖(q.leadingCoeff * exp (-σ j) ^ q.natDegree)⁻¹‖ ≤ ‖q.leadingCoeff‖⁻¹ * Real.exp (2 * q.natDegree) := by
      rw [norm_sc]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      rw [hσr]; nlinarith [(Nat.cast_nonneg q.natDegree : (0:ℝ) ≤ q.natDegree)]
    have e2 : (Λ k j * (1 + ‖σ j‖)) ^ Cp ≤ 10 ^ Cp * Real.exp (e * L + Cp * V) := by
      refine (Real.rpow_le_rpow (mul_nonneg (by linarith [hΛ k j]) (by positivity)) (hΛσ k j) hCp).trans (le_of_eq ?_)
      have hT3 : T * T ^ c.C₁ * T ^ c.C₁ = T ^ (1 + 2 * c.C₁) := by
        rw [show 1 + 2 * c.C₁ = 1 + c.C₁ + c.C₁ by ring, Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_one]
      rw [hT3, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hT0.le, Real.rpow_def_of_pos hT0 ((1 + 2 * c.C₁) * Cp),
        Real.rpow_def_of_pos (show (0:ℝ) < 1 + |υ| by linarith [abs_nonneg υ]) Cp,
        Real.exp_add, hed, ← hLd, ← hVd]
      ring_nf
    calc ‖(q.leadingCoeff * exp (-σ j) ^ q.natDegree)⁻¹‖ * max Kb 0 * (Λ k j * (1 + ‖σ j‖)) ^ Cp
        ≤ (‖q.leadingCoeff‖⁻¹ * Real.exp (2 * q.natDegree)) * max Kb 0 * (10 ^ Cp * Real.exp (e * L + Cp * V)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right e1 (le_max_right _ _)) e2
            (Real.rpow_nonneg (mul_nonneg (by linarith [hΛ k j]) (by positivity)) _) (by positivity)
      _ = _ := by rw [hM₀d]; ring
  have hS0 : 0 ≤ ∑' p, SquareSumMajorant cc ee dm dp ι p := tsum_nonneg (majorant_nonneg cc ee dm dp ι)
  have hmR : (cf.length : ℝ) ≤ c.R := by exact_mod_cast hcf
  have hSSL : ∑' p, SquareSumMajorant cc ee dm dp ι p ≤ (h + 1 + 2 * c.R) * L :=
    hS.2.trans (mul_le_mul_of_nonneg_right (by linarith) hL.le)
  set C := PoleClearingExponent h c.R c.C₁ Cc with hCd
  have hCge : 4 * (c.R : ℝ) * (h + 1 + 2 * c.R) + 4 * c.R * (h + 1 + 2 * c.R) * h + e * h * c.R ≤ C := by
    rw [hCd]; unfold PoleClearingExponent; rw [hed, ← hCpd]
    have : 0 ≤ Cp * h * c.R + Cp * c.R := by positivity
    linarith
  have hCge2 : Cp * h * c.R ≤ C := by
    rw [hCd]; unfold PoleClearingExponent; rw [← hCpd]
    have : 0 ≤ 4 * (c.R : ℝ) * (h + 1 + 2 * c.R) + 4 * c.R * (h + 1 + 2 * c.R) * h +
      (1 + 2 * c.C₁) * Cp * h * c.R + Cp * c.R := by positivity
    linarith
  have hCge3 : Cp * cf.length ≤ C := by
    rw [hCd]; unfold PoleClearingExponent; rw [← hCpd]
    have : Cp * cf.length ≤ Cp * c.R := mul_le_mul_of_nonneg_left hmR hCp
    have : 0 ≤ 4 * (c.R : ℝ) * (h + 1 + 2 * c.R) + 4 * c.R * (h + 1 + 2 * c.R) * h +
      (1 + 2 * c.C₁) * Cp * h * c.R + Cp * h * c.R := by positivity
    linarith
  have hC0 : 0 ≤ C := by linarith [one_le_Cf h c.R c.C₁ Cc (by linarith)]
  have hTC' : 1 ≤ T ^ C := Real.one_le_rpow hT1 hC0
  have hυC : 1 ≤ (1 + |υ|) ^ C := Real.one_le_rpow (by linarith [abs_nonneg υ]) hC0
  have hKf := Kf_one h c.R q Kb Cc
  have hexp : Real.exp (C * L + C * V) = T ^ C * (1 + |υ|) ^ C := by
    rw [Real.exp_add, Real.rpow_def_of_pos hT0, Real.rpow_def_of_pos (show (0:ℝ) < 1 + |υ| by linarith [abs_nonneg υ]),
      ← hLd, ← hVd]
    ring_nf
  refine ⟨∏ j, MonicRescaling q (exp (-σ j)), (monic_and_natDegree_prod_monicRescaling hq _ fun j => Complex.exp_ne_zero _).1,
    (monic_and_natDegree_prod_monicRescaling hq _ fun j => Complex.exp_ne_zero _).2, ?_, ?_⟩
  · intro w hw
    refine (P_bd q σ w _ hw (fun j => by rw [hσr]; linarith) (fun j => by rw [hσr]; linarith)).trans ?_
    set Bq := ‖q.leadingCoeff‖⁻¹ * Real.exp (2 * q.natDegree) *
      ((∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖) * 3 ^ q.natDegree) with hBqd
    have h1 : Bq ^ cf.length ≤ max Bq 1 ^ c.R :=
      (pow_le_pow_left₀ (by positivity) (le_max_left _ _) cf.length).trans (pow_le_pow_right₀ (le_max_right _ _) hcf)
    have h2 : max Bq 1 ^ c.R ≤ Kf h c.R q Kb Cc := by
      unfold Kf; rw [← hBqd]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_max_right _ _))
    calc Bq ^ cf.length ≤ Kf h c.R q Kb Cc := h1.trans h2
      _ ≤ Kf h c.R q Kb Cc * T ^ C * (1 + |υ|) ^ C := by
        rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hTC' hυC)
  · intro A
    obtain ⟨Xh, h1, h2, h3, h4⟩ := block_clearing hB A ι y' hι hy cc ee dm dp hmb hpb ω l E hω hl hm hp hE hS.1 X
      (fun z hz => by rw [hX z hz]; exact congrArg _ (tsum_congr fun p => by rw [J_bar]))
      q Gb σ γ (max Kb 0) Cc (M₀ * Real.exp (e * L + Cp * V)) Λ hγ.le hΛ hGa
      (fun k j v h1 h2 => (hGb k j v h1 h2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by
          have := cd1 k; have := (hW.a4.rank (cf.get j).1).2; positivity) _)))
      (fun k j ζ hζ => by
        have hv : (ζ - σ j).re = ι := by rw [Complex.sub_re, hζ, hσr]; ring
        rw [hGe k j _ (by rw [hv]; exact hι) (by rw [hv]; exact hι1)]
        congr 1
        exact congrArg Complex.exp (pr_sh_eq_ser_bet hW cc ω cf k j ζ))
      (fun j => by rw [hσr]; linarith) (fun j => by rw [hσr]; linarith) hM
    refine ⟨Xh, h1, fun z hz => (h2 z hz).trans ?_, h3, h4⟩
    have hb := bound_conv (h := h) (M₀ := M₀) hcf hL.le hV hS0 hSSL (by positivity) (by rw [hed]; positivity) hCp
      hCge hCge2
    rw [hexp] at hb
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun k _ => by positivity) (by positivity)
    · refine hb.trans ?_
      rw [mul_assoc (Kf h c.R q Kb Cc)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      unfold Kf; rw [← hM₀d]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_max_right _ _))
    · exact Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ =>
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (z k)]) hCge3

end ArtinGaloisProofs.BlockClearingProof

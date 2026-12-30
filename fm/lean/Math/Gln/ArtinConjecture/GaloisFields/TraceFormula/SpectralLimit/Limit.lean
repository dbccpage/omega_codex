import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SpectralCoefficients
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.ExponentInequality
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem th_pos (R : ℕ) : 0 < th R := by unfold th; positivity

theorem core (hA : Ana) {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hk : BaseField k)
    (R r : ℕ) (hrR : r < R) (n : ℕ) (hnR : R + 1 ≤ n) (c0 : Consts)
    (hA3 : ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → (W0 T Tw n gc).A3 c0)
    (hmo : ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (i : (W0 T Tw n gc).Fam) (m : ℕ) (π : Fin m → Form k) (z : Fin m → ℂ),
      ∑ a, (base T).rank (π a) ≤ R → (∀ a, -th R / 8 < (z a).re) →
        (W0 T Tw n gc).placewiseMean i 1 (∑ a, sh ((W0 T Tw n gc).dat (π a)) (z a)) = 1)
    (O M₀ : ℝ) (hM₀ : 2 * |O| + 2 ≤ M₀) (Tw : Tower2 k) (hN : Tw.N = 2 * n + 1) (G : GeometricSideData Tw n)
    (hsplit : Split T gc G O M₀) (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ) :
    Tendsto (fun i : (W0 T Tw n gc).Fam => ∑ τ : (W0 T Tw n gc).Mem i, G.m i τ *
      ArtinGalois.AutomorphicHeckeAnalysis.testPolynomial T Tw n gc i c.2.1 x (ArtinGalois.AutomorphicHeckeAnalysis.Ytr T Tw n gc r i) ((W0 T Tw n gc).ev i τ).2) (ArtinGalois.AutomorphicHeckeAnalysis.GrowingLevelFilter Tw)
      (𝓝 (ArtinGalois.AutomorphicHeckeAnalysis.Rhs T Tw n gc c.2.1 x)) := by
  set π := c.2.1
  have hsum : ∑ a, (base T).rank (π a) = r + 1 := c.2.2
  have hrk : ∀ a, (base T).rank (π a) ≤ R := fun a => by
    have := Finset.single_le_sum (f := fun a => (base T).rank (π a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  have hB : (places k).HasBoundedNormMultiplicity := hA.pl k
  have hRN : R < Tw.N := by omega
  have hθ := th_pos R
  obtain ⟨K₁, hK₁⟩ := (hA.b41 k k' L K hS T gc hk).1 R
  have hstar := (hA.b41 k k' L K hS T gc hk).2
  set Kd : ℝ := max K₁ 0
  have hKd : 0 ≤ Kd := le_max_right _ _
  have hdat : ∀ (ρ : Form k), (base T).rank ρ ≤ R → ∀ p, ‖(W0 T Tw n gc).dat ρ p‖ ≤ Kd := by
    intro ρ hρ p
    have h1 := hK₁ ρ p hρ
    have hn1 : (nm p : ℝ) ^ (-th R) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast primeNorm_pos_of_ax hB p) (by linarith)
    have hn0 : 0 ≤ (nm p : ℝ) ^ (-th R) := by positivity
    unfold TowerWithFamilies.dat off
    split_ifs
    · simpa using hKd
    · calc ‖(base T).dat ρ p‖ ≤ K₁ * (nm p : ℝ) ^ (-th R) := h1
        _ ≤ Kd * (nm p : ℝ) ^ (-th R) := mul_le_mul_of_nonneg_right (le_max_left _ _) hn0
        _ ≤ Kd * 1 := mul_le_mul_of_nonneg_left hn1 hKd
        _ = Kd := mul_one _
  have hd : ∀ a p, ‖(W0 T Tw n gc).dat (π a) p‖ ≤ Kd := fun a p => hdat _ (hrk a) p
  have hd' : ∀ a p, ‖(W0 T Tw n gc).dat (conjugateDualForm (π a)) p‖ ≤ Kd :=
    fun a p => hdat _ (by rw [(hstar (π a)).2.1]; exact hrk a) p
  set Nx : ℝ := ((W0 T Tw n gc).N : ℝ) + 1
  have hNx : 0 ≤ Nx := by positivity
  set M' : ℝ := 3 * M₀ / 2
  have hO := abs_nonneg O
  have hM'1 : M₀ < M' := by simp only [M']; linarith
  have hM'2 : M' < 2 * M₀ := by simp only [M']; linarith
  have hM'0 : 0 ≤ M' := by simp only [M']; linarith
  have hM'3 : 3 * |O| + 3 ≤ M' := by simp only [M']; linarith
  set w : ℝ := |O| + M'
  have hw : 0 ≤ w := by simp only [w]; linarith
  set Bv : ℝ := 5 * (|O| + ((r : ℝ) + 2) * (2 + w)) + 5
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hBv : 2 ≤ Bv := by simp only [Bv]; nlinarith
  have hBw : 3 / 2 + w < Bv := by simp only [Bv]; nlinarith
  obtain ⟨-, Ag, Kg, J, descentField2⟩ := (hA.epsG k k' L K hS T gc hk) R Tw hRN (Bv + 1)
  have hgd : ∀ a, DifferentiableOn ℂ (gam Tw (π a)) {u : ℂ | u.re < th R} := fun a => (descentField2 (π a) (hrk a)).1
  set Ng : ℕ := ⌈|Ag|⌉₊
  set Cg : ℝ := |Kg| * (∑ a, |(base T).cond (π a)| ^ Ag) * (1 + Bv) ^ Ng
  have hgb : ∀ a (z : ℂ), -Bv ≤ z.re → z.re ≤ -2 → ‖gam Tw (π a) z‖ ≤ Cg * (1 + |z.im|) ^ Ng := by
    intro a z h1 h2
    have hz : |z.re| ≤ Bv := abs_le.mpr ⟨h1, by linarith⟩
    have hb := (descentField2 (π a) (hrk a)).2.1 z (by linarith) (by linarith)
    refine (rpow_poly Kg Ag _ Bv (by linarith) z hz _ hb).trans ?_
    have hs : |(base T).cond (π a)| ^ Ag ≤ ∑ a, |(base T).cond (π a)| ^ Ag :=
      Finset.single_le_sum (f := fun a => |(base T).cond (π a)| ^ Ag) (fun _ _ => by positivity) (Finset.mem_univ a)
    have : 0 ≤ (1 + Bv) ^ Ng * (1 + |z.im|) ^ Ng := by positivity
    calc |Kg| * |(base T).cond (π a)| ^ Ag * (1 + Bv) ^ Ng * (1 + |z.im|) ^ Ng
        = |Kg| * |(base T).cond (π a)| ^ Ag * ((1 + Bv) ^ Ng * (1 + |z.im|) ^ Ng) := by ring
      _ ≤ |Kg| * (∑ a, |(base T).cond (π a)| ^ Ag) * ((1 + Bv) ^ Ng * (1 + |z.im|) ^ Ng) := by gcongr
      _ = Cg * (1 + |z.im|) ^ Ng := by simp only [Cg]; ring
  obtain ⟨c₁, c₂, hc₁, hc₂, hmain⟩ := family_spectral_side_sub_integral_estimate T Tw n gc hB π x Bv hBv Kd hKd hd hd' Nx hNx w hw hBw (th R) hθ hgd
    Cg Ng hgb
  obtain ⟨CC, hCC, hψ⟩ := psi_bound T gc G hsplit M' hM'1 hM'2 hM'0
  have htfe : ∀ a, _ := fun a => (hA.functionalEquation₃ k k' L K hS T gc hk) Tw n (π a) hN (by have := hrk a; omega : (base T).rank (π a) < Tw.N)
  have hK1 := fun a => (htfe a).2 Bv
  choose Ke1 hyp196 hKe1 using hK1
  have hXpos : ∀ i : Fam Tw, 0 < Tw.X i.1 := fun i => by
    unfold Tower.X; exact pow_pos (lt_of_lt_of_le one_pos (T_one Tw i.1)) _
  have hX1 : ∀ i : Fam Tw, 1 ≤ Tw.X i.1 := fun i => by unfold Tower.X; exact one_le_pow₀ (T_one Tw i.1)
  have hne : ∀ (i : Fam Tw) a (z : ℂ), eps Tw i (π a) z ≠ 0 := by
    intro i a z
    obtain ⟨K0, hK0, hK0'⟩ := (htfe a).2 |z.re|
    have h := ((hK0' i).2 z le_rfl).1
    have : 0 < K0⁻¹ * Tw.X i.1 ^ (-((base T).rank (π a) * z.re)) :=
      mul_pos (inv_pos.mpr hK0) (Real.rpow_pos_of_pos (hXpos i) _)
    intro h0; rw [h0, norm_zero] at h; linarith
  have hKe : ∀ (i : Fam Tw) a (z : ℂ), |z.re| ≤ Bv →
      ‖(eps Tw i (π a) z)⁻¹‖ ≤ Ke1 a * Tw.X i.1 ^ ((base T).rank (π a) * Bv) := by
    intro i a z hz
    have h := ((hKe1 a i).2 z hz).1
    have hL : 0 < (Ke1 a)⁻¹ * Tw.X i.1 ^ (-((base T).rank (π a) * z.re)) :=
      mul_pos (inv_pos.mpr (hyp196 a)) (Real.rpow_pos_of_pos (hXpos i) _)
    rw [norm_inv]
    calc ‖eps Tw i (π a) z‖⁻¹ ≤ ((Ke1 a)⁻¹ * Tw.X i.1 ^ (-((base T).rank (π a) * z.re)))⁻¹ :=
          inv_anti₀ hL h
      _ = Ke1 a * Tw.X i.1 ^ ((base T).rank (π a) * z.re) := by
          rw [mul_inv, inv_inv, Real.rpow_neg (hXpos i).le, inv_inv]
      _ ≤ Ke1 a * Tw.X i.1 ^ ((base T).rank (π a) * Bv) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hX1 i) ?_) (hyp196 a).le
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hz) (Nat.cast_nonneg _)
  set Q : ℝ := ∏ a, Ke1 a
  have hQ : 0 ≤ Q := Finset.prod_nonneg fun a _ => (hyp196 a).le
  set Ctot : ℝ := c₁ * n * CC + c₂ * Q * (n * CC + 1)
  have hWN : (W0 T Tw n gc).N = 2 * n + 1 := rfl
  have hXX : ∀ i : Fam Tw, Tw.X i.1 = (W0 T Tw n gc).T i ^ (W0 T Tw n gc).N := by
    intro i; show Tw.T i.1 ^ Tw.N = Tw.T i.1 ^ (2 * n + 1); rw [hN]
  have hbound : ∀ i : (W0 T Tw n gc).Fam, ‖(∑ τ : (W0 T Tw n gc).Mem i, G.m i τ *
      ArtinGalois.AutomorphicHeckeAnalysis.testPolynomial T Tw n gc i π x (ArtinGalois.AutomorphicHeckeAnalysis.Ytr T Tw n gc r i) ((W0 T Tw n gc).ev i τ).2) -
        ArtinGalois.AutomorphicHeckeAnalysis.Rhs T Tw n gc π x‖ ≤ Ctot * ((W0 T Tw n gc).T i) ^ (-1 : ℝ) := by
    intro i
    obtain ⟨hprob, hmono, hx, hmeas, hLen⟩ := w0_poly (T := T) (gc := gc) hA.pl (hA3 Tw hN) i
    have hT1 : 1 ≤ (W0 T Tw n gc).T i := T_one Tw i.1
    set A : ℝ := n * CC * (W0 T Tw n gc).X i ^ O * (W0 T Tw n gc).T i ^ (-(((W0 T Tw n gc).N : ℝ) - 1) * M')
    have hA0 : 0 ≤ A := by
      have : 0 < (W0 T Tw n gc).T i := by linarith
      have : 0 < (W0 T Tw n gc).X i := by unfold TowerWithFamilies.X; positivity
      positivity
    have hGi : ∀ τ : Mem Tw i, ∃ G G' : Fin c.1 → ℂ → ℂ, (∀ a, Differentiable ℂ (G a)) ∧
        (∀ a, ArtinGalois.AutomorphicAnalyticInputs.FinOrd (G a)) ∧ (∀ a u, 1 / 2 < u.re → G a u = PartialRankinSelbergEulerProduct T Tw n gc i τ (π a) u) ∧
        (∀ a u, 1 / 2 < u.re → G' a u = PartialRankinSelbergEulerProduct T Tw n gc i τ (conjugateDualForm (π a)) u) ∧
        (∀ a u, u.re ≤ 0 → G a u = eps Tw i (π a) u * gam Tw (π a) u * G' a (-u)) := by
      intro τ
      have h := fun a => (htfe a).1 i τ
      choose g g' hg using h
      exact ⟨g, g', fun a => (hg a).1, fun a => (hg a).2.2.1, fun a u hu => ((hg a).2.2.2.2.1 u hu).1,
        fun a u hu => ((hg a).2.2.2.2.1 u hu).2, fun a u hu => (hg a).2.2.2.2.2 u hu⟩
    have hmoi : ∀ z : Fin c.1 → ℂ, (∀ a, 1 ≤ (z a).re) →
        (W0 T Tw n gc).placewiseMean i 1 (∑ a, sh ((W0 T Tw n gc).dat (conjugateDualForm (π a))) (z a)) = 1 := by
      intro z hz
      refine hmo Tw hN i c.1 (fun a => conjugateDualForm (π a)) z ?_ (fun a => by have := hz a; linarith [th_pos R])
      have : ∑ a, (base T).rank (conjugateDualForm (π a)) = ∑ a, (base T).rank (π a) :=
        Finset.sum_congr rfl fun a _ => (hstar (π a)).2.1
      rw [this, hsum]; omega
    have hY : 0 < ArtinGalois.AutomorphicHeckeAnalysis.Ytr T Tw n gc r i := by
      unfold ArtinGalois.AutomorphicHeckeAnalysis.Ytr; exact Real.rpow_pos_of_pos (by unfold TowerWithFamilies.X; positivity) _
    have hm := hmain i (G.m i) A (fun a => Ke1 a * Tw.X i.1 ^ ((base T).rank (π a) * Bv)) (ArtinGalois.AutomorphicHeckeAnalysis.Ytr T Tw n gc r i)
      hA0 (fun a => mul_nonneg (hyp196 a).le (Real.rpow_nonneg (hXpos i).le _)) hY hprob hLen hmeas hmono hx
      (hψ i hprob) (fun a => (hKe1 a i).1) (hne i) (hKe i) hGi hmoi
    refine hm.trans ?_
    set t := (W0 T Tw n gc).T i
    have hprod : ∏ a, (Ke1 a * Tw.X i.1 ^ ((base T).rank (π a) * Bv)) = Q * (t ^ (W0 T Tw n gc).N) ^ (((r : ℝ) + 1) * Bv) := by
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (hXpos i), ← Finset.sum_mul, hXX i]
      congr 2
      have : ((∑ a, (base T).rank (π a) : ℕ) : ℝ) = (r : ℝ) + 1 := by rw [hsum]; push_cast; ring
      rw [← this]; push_cast; ring
    have hN3 : 3 ≤ (W0 T Tw n gc).N := by rw [hWN]; omega
    have hfe := final_exp t hT1 (W0 T Tw n gc).N hN3 O M' r Bv w n CC Q c₁ c₂ hM'3 hr0 rfl rfl (Nat.cast_nonneg n)
      hCC hQ hc₁ hc₂
    unfold ArtinGalois.AutomorphicHeckeAnalysis.Ytr
    rw [hprod]
    unfold TowerWithFamilies.X at hfe ⊢
    simp only [A]
    unfold TowerWithFamilies.X
    exact hfe
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm hbound ?_)
  have := ((tendsto_rpow_neg_atTop (y := 1) one_pos).comp (T_tendsto Tw)).const_mul Ctot
  simp only [mul_zero] at this
  exact this

end ArtinGaloisProofs.SpectralSideMean

import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.TrivialInduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.PrimePowerNorms
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds
open ArtinGalois.Pair ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.FieldTowers ArtinGalois.InducedDatumApproximation DworkFamily.St ArtinGaloisProofs.e_adj Complex

section core
variable {k : Fld} [NumberField k] [IsCMField k]

def GoodMu (Tw : Tower k) (Sig : Finset (RamanujanSelberg.Pl k)) (φd : Dat k) (c : GoodnessConstants) (e : ℕ) (t : Tw.Dat)
    (μ : Multiset ℂ) : Prop :=
  ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ u : ℂ, 1 < u.re → G u = TwistedPartialEulerProduct Tw Sig φd t u) ∧
    (∀ M : ℕ, 1 ≤ M → ∀ u : ℂ, -(M : ℝ) ≤ u.re →
      ‖G u‖ ≤ c.CM M * (Tw.X e * (1 + ‖u‖) ^ Tw.N) ^ (c.C₀ * M)) ∧
    ∃ (Q : ℝ) (J : ℕ) (α : Fin J → ℂ) (qq : Fin J → ℕ), μ ∈ c.Gs ∧ 0 < Q ∧ J ≤ c.J₀ ∧
      (∀ i, ∃ (p : ℕ) (j : ℕ), p.Prime ∧ 1 ≤ j ∧ qq i = p ^ j ∧
        ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ Sig) ∧ (p : 𝓞 k) ∈ w.asIdeal) ∧
      0 < c.ϑB ∧ (∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-c.ϑB)) ∧
      ∃ θ : ℝ, ∀ y : ℝ, (Complex.exp (-(θ * Complex.I)) * ((Q : ℂ) ^ (y * Complex.I) *
        ComplexGammaProduct μ (y * Complex.I) * (∏ i, (1 - α i * (qq i : ℂ) ^ (-(y * Complex.I)))⁻¹) * G (y * Complex.I))).im = 0

theorem good_iff (Tw : Tower k) (Sig : Finset (RamanujanSelberg.Pl k)) (φd : Dat k) (c : GoodnessConstants) (e : ℕ) (t : Tw.Dat) :
    Good Tw Sig φd c e t ↔ ∃ μ, GoodMu Tw Sig φd c e t μ := by
  constructor
  · rintro ⟨G, h1, h2, h3, Q, μ, J, α, qq, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨μ, G, h1, h2, h3, Q, J, α, qq, h4, h5, h6, h7, h8, h9, h10⟩
  · rintro ⟨μ, G, h1, h2, h3, Q, J, α, qq, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨G, h1, h2, h3, Q, μ, J, α, qq, h4, h5, h6, h7, h8, h9, h10⟩

theorem core {r : ℕ} (Tw : Tower k) (Sig : Finset (RamanujanSelberg.Pl k)) (dat : Option (Fin r) → Dat k) (Δ : Dat k)
    (hΔ : ∀ w, w ∉ Sig → ∀ m, 0 < m → Δ w m = dat none w m - ∑ i, dat (some i) w m)
    (hΔS : ∀ w ∈ Sig, ∀ m, Δ w m = 0)
    (Cb : ℝ) (hCb : 0 ≤ Cb)
    (hb : ∀ ι w m, 0 < m → ‖dat ι w m‖ ≤ Cb * RamanujanSelberg.q w ^ ((m : ℝ) / 2))
    (hbΔ : ∀ w m, 0 < m → ‖Δ w m‖ ≤ Cb * RamanujanSelberg.q w ^ ((m : ℝ) / 2))
    (c : Option (Fin r) → GoodnessConstants) (β : ℝ) (hβ : 0 < β) (A : ℕ)
    (hAp : ∀ C : ℝ, 1 ≤ C → ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ L₁ L₂ h : ℂ → ℂ, Differentiable ℂ L₁ → Differentiable ℂ L₂ →
      Differentiable ℂ h →
      (∀ u ∈ Metric.closedBall (2 : ℂ) 3, ‖L₁ u‖ ≤ C * X ^ ((∑ ι, (c ι).C₀ : ℕ) : ℝ) ∧
        ‖L₂ u‖ ≤ C * X ^ ((∑ ι, (c ι).C₀ : ℕ) : ℝ)) → C⁻¹ ≤ ‖L₂ 2‖ →
      (∀ u : ℂ, -β / 2 ≤ u.re → ‖h u‖ ≤ C * (1 + ‖u‖)) →
      (∀ u : ℂ, u.re = 3 → |u.im| ≤ 2 → ‖L₁ u - Complex.exp (h u) * L₂ u‖ ≤ C / X ^ ((A : ℝ) / 2)) →
      1 ≤ MeasureTheory.volume {t : ℝ | |t| ≤ 1 ∧ L₂ (t * Complex.I) ≠ 0 ∧
        ‖L₁ (t * Complex.I) / L₂ (t * Complex.I) - Complex.exp (h (t * Complex.I))‖ ≤ X⁻¹})
    (hA1 : 1 ≤ A) (hLim : Limit) (n₀ : ℕ) (hn₀2 : 2 ≤ n₀)
    (hn₀ : ∀ p : ℕ, p.Prime → (∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ Sig) ∧ (p : 𝓞 k) ∈ w.asIdeal) →
      ∀ a : ℕ, p ^ a ≠ n₀)
    (CM cM : ℝ) (hcM : 0 < cM)
    (hgood : ∀ x : ℕ, ∃ e ≥ x, ∃ t t' : Tw.Dat, (∀ w, ∀ z ∈ t w, ‖z‖ = 1) ∧ (∀ w, ∀ z ∈ t' w, ‖z‖ = 1) ∧
      (∀ w, (t w).card = Tw.N) ∧ (∀ w, (t' w).card = Tw.N) ∧
      (∀ ι, ∃ μ, GoodMu Tw Sig (dat ι) (c ι) e t μ ∧ GoodMu Tw Sig (dat ι) (c ι) e t' μ) ∧
      (∀ u : ℂ, -β / 2 ≤ u.re → ‖hd Tw Δ (Tw.X e ^ ((A : ℝ) / 2)) t t' u‖ ≤ CM * (1 + ‖u‖)) ∧
      cM ≤ ‖coN Tw Δ t t' (n₀ : ℝ)‖) : False := by
  classical
  set N := Tw.N with hNdef
  set Z := Z2 Tw with hZdef
  have hZ0 : 0 ≤ Z := Z2_nn Tw
  have hϑB : ∀ ι, 0 < (c ι).ϑB := by
    obtain ⟨e, -, t, t', -, -, -, -, hG, -⟩ := hgood 0
    intro ι
    obtain ⟨μ, ⟨G, -, -, -, Q, J, α, qq, -, -, -, -, hϑ, -⟩, -⟩ := hG ι
    exact hϑ
  set ϑm : ℝ := Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ (fun ι => (c ι).ϑB) with hϑmdef
  have hϑm : 0 < ϑm := (Finset.lt_inf'_iff _).2 fun ι _ => hϑB ι
  have hϑmle : ∀ ι, ϑm ≤ (c ι).ϑB := fun ι => Finset.inf'_le (fun ι => (c ι).ϑB) (Finset.mem_univ ι)
  set β' := min β ϑm with hβ'def
  have hβ' : 0 < β' := lt_min hβ hϑm
  set a := (N : ℝ) * Cb * Z with hadef
  set Kb : ℝ := ∏ ι, (|(c ι).CM 1| * (6 : ℝ) ^ (N * (c ι).C₀)) with hKb
  set Ct : ℝ := 2 * (2 * N * Cb * Z) * Real.exp a ^ (r + 1) * Real.exp (6 * |CM|) with hCt
  set C : ℝ := max 1 (max Kb (max (Real.exp a ^ (r + 1)) (max CM Ct))) with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCKb : Kb ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCa : Real.exp a ^ (r + 1) ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCM : CM ≤ C := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCCt : Ct ≤ C := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨X₀, hX₀⟩ := hAp C hC1
  set Bρ : Option (Fin r) → ℝ := fun ι => ((2 : ℝ) ^ (-(c ι).ϑB / 2)) ^ 2 * (1 - (2 : ℝ) ^ (-(c ι).ϑB / 2))⁻¹ / 2 +
    (2 : ℝ) ^ (-(c ι).ϑB / 2) with hBρ
  have hBρ0 : ∀ ι, 0 ≤ Bρ ι := fun ι => by
    have := rho_lt (hϑB ι)
    have h0 : 0 < (2 : ℝ) ^ (-(c ι).ϑB / 2) := by positivity
    have : 0 < 1 - (2 : ℝ) ^ (-(c ι).ϑB / 2) := by linarith
    positivity
  set d : ℝ := (Module.finrank ℤ (𝓞 k) : ℝ) with hddef
  set CL : ℝ := |CM| + 2 * ∑ ι, ((c ι).J₀ : ℝ) * Bρ ι + 2 * N * Cb * d + 2 * ∑ ι, ((c ι).J₀ : ℝ) with hCL
  set M : ℝ := max (n₀ : ℝ) (2 * N * Cb * Z) with hM
  set X₁ : ℝ := max X₀ (max 1 (max (M ^ 2) (2 * Real.exp (2 * |CM|)))) with hX₁
  set K0 : ℝ := Real.pi * Real.exp (2 * |CM|) with hK0
  have key : ∀ j : ℕ, ∃ (g : ℂ → ℂ) (cc : ℕ → ℂ) (x x' ε : ℝ),
      DifferentiableOn ℂ g {u : ℂ | -β' / 2 < u.re} ∧
      (∀ u : ℂ, -β' / 2 < u.re → ‖g u‖ ≤ CL * (1 + ‖u‖)) ∧
      (cc 0 = 0 ∧ cc 1 = 0 ∧ ∀ n, ‖cc n‖ ≤ CL * n) ∧
      (∀ u : ℂ, 3 ≤ u.re → HasSum (fun n : ℕ => cc n * (n : ℂ) ^ (-u)) (g u)) ∧
      0 ≤ ε ∧ ε ≤ K0 * (1 / 2) ^ j ∧
      1 ≤ MeasureTheory.volume {y : ℝ | |y| ≤ 1 ∧
        ∃ jj : ℤ, |(g (y * I)).im + x * y + x' - jj * Real.pi| ≤ ε} ∧
      cM ≤ ‖cc n₀‖ := by
    intro j
    obtain ⟨e, hej, t, t', ht, ht', hN, hN', hG, hhd, hco⟩ := hgood (max j ⌈X₁⌉₊)
    have hXe1 : X₁ ≤ Tw.X e := by
      have h1 := two_pow_le_tower_cutoff Tw e
      have h3 : (⌈X₁⌉₊ : ℝ) ≤ e := by exact_mod_cast le_of_max_le_right hej
      have h2 : (e : ℝ) < 2 ^ e := by exact_mod_cast Nat.lt_two_pow_self
      linarith [Nat.le_ceil X₁]
    have hXe2 : (2 : ℝ) ^ j ≤ Tw.X e :=
      (pow_le_pow_right₀ (by norm_num) (le_of_max_le_left hej)).trans (two_pow_le_tower_cutoff Tw e)
    set X := Tw.X e with hXdef
    have hX0 : X₀ ≤ X := (le_max_left _ _).trans hXe1
    have hX1 : 1 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hXe1
    have hXM : M ^ 2 ≤ X := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hXe1
    have hX2 : 2 * Real.exp (2 * |CM|) ≤ X :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hXe1
    set Y := X ^ ((A : ℝ) / 2) with hYdef
    have hYM : M ≤ Y := Y_ge hX1 (le_max_of_le_left (Nat.cast_nonneg _)) hXM hA1
    have hY0 : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
    have hn₀Y : (n₀ : ℝ) ≤ Y := (le_max_left _ _).trans hYM
    have hYt : 2 * N * Cb * Z ≤ Y := (le_max_right _ _).trans hYM
    choose μ hμ using hG
    choose G hGd hGL hG1 Q J α qq hμm hQ hJ hqqP hϑ hα θ hθ using fun ι => (hμ ι).1
    choose Gp hGpd hGpL hGp1 Qp Jp αp qqp hμmp hQp hJp hqqpP hϑp hαp θp hθp using fun ι => (hμ ι).2
    have hqq : ∀ ι i, 2 ≤ qq ι i ∧ ∀ a, qq ι i ^ a ≠ n₀ := fun ι i => two_le_and_pow_ne_of_primePower hn₀2 hn₀ (hqqP ι i)
    have hqqp : ∀ ι i, 2 ≤ qqp ι i ∧ ∀ a, qqp ι i ^ a ≠ n₀ := fun ι i => two_le_and_pow_ne_of_primePower hn₀2 hn₀ (hqqpP ι i)
    have hvolA := approx_in dat Δ hΔ hΔS hCb hb hbΔ c t t' ht ht' hN hN' e G Gp hGd hGpd hGL hGpL
      (fun ι u hu => hG1 ι 1 le_rfl u hu) (fun ι u hu => hGp1 ι 1 le_rfl u hu) β hβ A CM hhd C hX1 hCKb hCa hCM
      hCCt hYt (hX₀ X hX0)
    set h := hd Tw Δ Y t t' with hhdef
    set g : ℂ → ℂ := fun u => h u + (lp (α none) (qq none) u - lp (αp none) (qqp none) u) +
      ∑ i, (lp (αp (some i)) (qqp (some i)) u - lp (α (some i)) (qq (some i)) u) with hgdef
    set cc : ℕ → ℂ := fun n => hc Tw Δ Y t t' n + (localPowerSumCoeff (α none) (qq none) n - localPowerSumCoeff (αp none) (qqp none) n) +
      ∑ i, (localPowerSumCoeff (αp (some i)) (qqp (some i)) n - localPowerSumCoeff (α (some i)) (qq (some i)) n) with hccdef
    set xx : ℝ := (Real.log (Q none) - Real.log (Qp none)) + ∑ i, (Real.log (Qp (some i)) - Real.log (Q (some i)))
    set xx' : ℝ := -(θ none - θp none) - ∑ i, (θp (some i) - θ (some i))
    set εe : ℝ := Real.pi * (X⁻¹ * Real.exp (2 * |CM|)) with hεe
    have hsub : ∀ ι, {u : ℂ | -β' / 2 < u.re} ⊆ {u : ℂ | -(c ι).ϑB / 2 < u.re} := fun ι u hu => by
      have : β' ≤ (c ι).ϑB := (min_le_right _ _).trans (hϑmle ι)
      simp only [Set.mem_setOf_eq] at hu ⊢; linarith
    have hlpb : ∀ ι (u : ℂ), -β' / 2 < u.re →
        ‖lp (α ι) (qq ι) u‖ ≤ (c ι).J₀ * Bρ ι ∧ ‖lp (αp ι) (qqp ι) u‖ ≤ (c ι).J₀ * Bρ ι := by
      intro ι u hu
      have hu' : -(c ι).ϑB / 2 ≤ u.re := le_of_lt (hsub ι hu)
      constructor
      · refine (lp_bd (fun i => (hqq ι i).1) (hα ι) (hϑ ι) hu').trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ ι) (hBρ0 ι)
      · refine (lp_bd (fun i => (hqqp ι i).1) (hαp ι) (hϑp ι) hu').trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJp ι) (hBρ0 ι)
    have hsumJB : 0 ≤ ∑ ι, ((c ι).J₀ : ℝ) * Bρ ι := Finset.sum_nonneg fun ι _ => mul_nonneg (Nat.cast_nonneg _) (hBρ0 ι)
    have hsumJ : 0 ≤ ∑ ι, ((c ι).J₀ : ℝ) := Finset.sum_nonneg fun ι _ => Nat.cast_nonneg _
    have hNCbd : 0 ≤ 2 * (N : ℝ) * Cb * d := by positivity
    refine ⟨g, cc, xx, xx', εe, ?_, ?_, ?_, ?_, by positivity, ?_, ?_, ?_⟩
    ·
      refine (((differentiable_hd Δ hY0 t t').differentiableOn.add
        (((lp_diff (fun i => (hqq none i).1) (hα none) (hϑ none)).mono (hsub none)).sub
          ((lp_diff (fun i => (hqqp none i).1) (hαp none) (hϑp none)).mono (hsub none)))).add
        (DifferentiableOn.fun_sum fun i _ =>
          ((lp_diff (fun i' => (hqqp (some i) i').1) (hαp (some i)) (hϑp (some i))).mono (hsub (some i))).sub
          ((lp_diff (fun i' => (hqq (some i) i').1) (hα (some i)) (hϑ (some i))).mono (hsub (some i)))))
    ·
      intro u hu
      have hhu : ‖h u‖ ≤ |CM| * (1 + ‖u‖) := by
        have : -β / 2 ≤ u.re := by
          have : β' ≤ β := min_le_left _ _
          linarith
        exact (hhd u this).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      have hs1 : ‖∑ i, (lp (αp (some i)) (qqp (some i)) u - lp (α (some i)) (qq (some i)) u)‖ ≤
          ∑ i, 2 * (((c (some i)).J₀ : ℝ) * Bρ (some i)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans ?_)
        have := hlpb (some i) u hu; linarith
      have hs0 : ‖lp (α none) (qq none) u - lp (αp none) (qqp none) u‖ ≤ 2 * (((c none).J₀ : ℝ) * Bρ none) :=
        (norm_sub_le _ _).trans (by have := hlpb none u hu; linarith)
      have htot : ∑ ι, ((c ι).J₀ : ℝ) * Bρ ι = ((c none).J₀ : ℝ) * Bρ none + ∑ i, ((c (some i)).J₀ : ℝ) * Bρ (some i) :=
        Fintype.sum_option _
      calc ‖g u‖ ≤ ‖h u‖ + ‖lp (α none) (qq none) u - lp (αp none) (qqp none) u‖ +
            ‖∑ i, (lp (αp (some i)) (qqp (some i)) u - lp (α (some i)) (qq (some i)) u)‖ :=
            norm_add₃_le
        _ ≤ |CM| * (1 + ‖u‖) + 2 * ∑ ι, ((c ι).J₀ : ℝ) * Bρ ι := by
            rw [htot, ← Finset.mul_sum] at *
            have : ∑ i, 2 * (((c (some i)).J₀ : ℝ) * Bρ (some i)) = 2 * ∑ i, ((c (some i)).J₀ : ℝ) * Bρ (some i) :=
              (Finset.mul_sum _ _ _).symm
            linarith
        _ ≤ CL * (1 + ‖u‖) := by
            have h1 : (1 : ℝ) ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
            have : 2 * ∑ ι, ((c ι).J₀ : ℝ) * Bρ ι ≤ 2 * (∑ ι, ((c ι).J₀ : ℝ) * Bρ ι) * (1 + ‖u‖) := by nlinarith
            rw [hCL]; nlinarith [abs_nonneg CM]
    ·
      have hc01 : ∀ n, n ≤ 1 → cc n = 0 := by
        intro n hn
        simp only [hccdef, hc_small Tw Δ Y t t' n hn, localPowerSumCoeff_eq_zero_of_le_one (fun i => (hqq _ i).1) n hn,
          localPowerSumCoeff_eq_zero_of_le_one (fun i => (hqqp _ i).1) n hn, sub_self, add_zero, Finset.sum_const_zero]
      refine ⟨hc01 0 (by norm_num), hc01 1 le_rfl, fun n => ?_⟩
      have h1 := hc_bd Tw Δ Y t t' hCb ht ht' hN hN' hbΔ n
      have hl : ∀ ι, ‖localPowerSumCoeff (α ι) (qq ι) n‖ ≤ (c ι).J₀ * n ∧ ‖localPowerSumCoeff (αp ι) (qqp ι) n‖ ≤ (c ι).J₀ * n := by
        intro ι
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        constructor
        · exact (norm_localPowerSumCoeff_le (fun i => (hqq ι i).1) (hα ι) (hϑ ι) n).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ ι) hn0)
        · exact (norm_localPowerSumCoeff_le (fun i => (hqqp ι i).1) (hαp ι) (hϑp ι) n).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hJp ι) hn0)
      have hs1 : ‖∑ i, (localPowerSumCoeff (αp (some i)) (qqp (some i)) n - localPowerSumCoeff (α (some i)) (qq (some i)) n)‖ ≤
          ∑ i, 2 * (((c (some i)).J₀ : ℝ) * n) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans ?_)
        have := hl (some i); linarith
      have hs0 : ‖localPowerSumCoeff (α none) (qq none) n - localPowerSumCoeff (αp none) (qqp none) n‖ ≤ 2 * (((c none).J₀ : ℝ) * n) :=
        (norm_sub_le _ _).trans (by have := hl none; linarith)
      have htot : ∑ ι, ((c ι).J₀ : ℝ) = ((c none).J₀ : ℝ) + ∑ i, ((c (some i)).J₀ : ℝ) := Fintype.sum_option _
      have e2 : ∑ i, 2 * (((c (some i)).J₀ : ℝ) * n) = 2 * (∑ i, ((c (some i)).J₀ : ℝ)) * n := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc ‖cc n‖ ≤ ‖hc Tw Δ Y t t' n‖ + ‖localPowerSumCoeff (α none) (qq none) n - localPowerSumCoeff (αp none) (qqp none) n‖ +
            ‖∑ i, (localPowerSumCoeff (αp (some i)) (qqp (some i)) n - localPowerSumCoeff (α (some i)) (qq (some i)) n)‖ := norm_add₃_le
        _ ≤ (2 * N * Cb * d) * n + 2 * (∑ ι, ((c ι).J₀ : ℝ)) * n := by
            rw [htot]; rw [e2] at hs1; nlinarith
        _ ≤ CL * n := by
            rw [hCL]; nlinarith [abs_nonneg CM, mul_nonneg hsumJB hn0, mul_nonneg (abs_nonneg CM) hn0]
    ·
      intro u hu
      have hu' : ∀ ι, -(c ι).ϑB / 2 ≤ u.re := fun ι => by have := hϑB ι; linarith
      have H := ((hasSum_dirichlet_series_hd Δ hY0 t t' u).add ((lp_hasSum (fun i => (hqq none i).1) (hα none) (hϑ none) (hu' none)).sub
        (lp_hasSum (fun i => (hqqp none i).1) (hαp none) (hϑp none) (hu' none)))).add
        (hasSum_sum (s := Finset.univ) fun i _ => (lp_hasSum (fun i' => (hqqp (some i) i').1) (hαp (some i)) (hϑp (some i)) (hu' (some i))).sub
          (lp_hasSum (fun i' => (hqq (some i) i').1) (hα (some i)) (hϑ (some i)) (hu' (some i))))
      convert H using 1
      funext n
      simp only [hccdef, add_mul, sub_mul, Finset.sum_mul]
    ·
      have h1 : X⁻¹ ≤ (1 / 2 : ℝ) ^ j := by
        rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) hXe2
      rw [hεe, hK0]
      have := Real.exp_pos (2 * |CM|)
      calc Real.pi * (X⁻¹ * Real.exp (2 * |CM|)) = Real.pi * Real.exp (2 * |CM|) * X⁻¹ := by ring
        _ ≤ Real.pi * Real.exp (2 * |CM|) * (1 / 2) ^ j :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    ·
      set Ex : Finset ℝ := Finset.univ.biUnion fun ι => (μ ι).toFinset.image (fun m => -m.im) with hExdef
      have hEx : MeasureTheory.volume (Ex : Set ℝ) = 0 := (Ex.finite_toSet).measure_zero _
      refine le_trans hvolA ?_
      rw [← MeasureTheory.measure_diff_null hEx]
      refine MeasureTheory.measure_mono fun y hy => ?_
      obtain ⟨⟨hy1, hyne, hyL⟩, hyE⟩ := hy
      refine ⟨hy1, ?_⟩
      have hΓ : ∀ ι, ComplexGammaProduct (μ ι) (y * I) ≠ 0 := fun ι => gammaProduct_imaginary_ne_zero fun m hm hym => hyE (by
        rw [Finset.mem_coe, hExdef, Finset.mem_biUnion]
        exact ⟨ι, Finset.mem_univ _, Finset.mem_image.2 ⟨m, Multiset.mem_toFinset.2 hm, hym.symm⟩⟩)
      have hhy : ‖h (y * I)‖ ≤ 2 * |CM| := by
        have h0 : -β / 2 ≤ ((y : ℂ) * I).re := by simp; linarith
        refine (hhd _ h0).trans ?_
        have : ‖(y : ℂ) * I‖ ≤ 1 := by simpa using hy1
        calc CM * (1 + ‖(y : ℂ) * I‖) ≤ |CM| * (1 + ‖(y : ℂ) * I‖) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |CM| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ = 2 * |CM| := by ring
      have hXpos : 0 < X := by linarith
      have hexp : Real.exp ‖h (y * I)‖ ≤ Real.exp (2 * |CM|) := Real.exp_le_exp.2 hhy
      have hε : X⁻¹ * Real.exp ‖h (y * I)‖ ≤ 1 / 2 := by
        calc X⁻¹ * Real.exp ‖h (y * I)‖ ≤ X⁻¹ * Real.exp (2 * |CM|) :=
              mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 hXpos.le)
          _ ≤ 1 / 2 := by
              rw [inv_mul_le_iff₀ hXpos]; linarith
      obtain ⟨jj, hjj⟩ := angle_in θ θp Q Qp (fun ι => (c ι).ϑB) (fun ι => (c ι).ϑB) μ J Jp α qq αp qqp G Gp
        hQ hQp (fun ι i => (hqq ι i).1) hα hϑ (fun ι i => (hqqp ι i).1) hαp hϑp h y
        (fun ι => hθ ι y) (fun ι => hθp ι y) hΓ hyL hε
      refine ⟨jj, hjj.trans ?_⟩
      rw [hεe]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 hXpos.le))
        Real.pi_pos.le
    ·
      have hcc0 : cc n₀ = coN Tw Δ t t' n₀ := by
        simp only [hccdef, localPowerSumCoeff_eq_zero_of_not_pow (fun i => (hqq _ i).1) n₀ (fun i a => (hqq _ i).2 a),
          localPowerSumCoeff_eq_zero_of_not_pow (fun i => (hqqp _ i).1) n₀ (fun i a => (hqqp _ i).2 a), sub_self, add_zero,
          Finset.sum_const_zero, hc, if_pos hn₀Y]
      rw [hcc0]; exact hco
  choose g cc x x' ε hgd hgb hcc hhs hε0 hεb hvol hcM' using key
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ => K0 * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul K0
      simpa using this
    exact squeeze_zero hε0 hεb h2
  have hlim := hLim β' CL g cc x x' ε hβ' hgd hgb hcc hhs hεt hvol n₀
  have hev : ∀ᶠ j in atTop, ‖cc j n₀‖ < cM := by
    have := (continuous_norm.tendsto 0).comp hlim
    simp only [norm_zero] at this
    exact this.eventually (gt_mem_nhds hcM)
  obtain ⟨j, hj⟩ := hev.exists
  exact absurd (hcM' j) (not_le.2 hj)
end core

end ArtinGaloisProofs.TowerRankinSelbergBounds

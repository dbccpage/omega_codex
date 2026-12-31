import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.UnitParts

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.R MvPowerSeries

noncomputable section

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [CharZero L]

open Classical in
def unitPartInv (k0 : MvPowerSeries (Fin 1) L) : MvPowerSeries (Fin 1) L :=
  if h : ∃ a ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)), a * weierstrassUnitPart k0 = 1 then Classical.choose h else 1

def unitPartRatio (g0 k0 : MvPowerSeries (Fin 1) L) : MvPowerSeries (Fin 1) L :=
  weierstrassUnitPart g0 * unitPartInv k0

def unitRatioExp (g0 k0 : MvPowerSeries (Fin 1) L) (β : L) : MvPowerSeries (Fin 1) L :=
  unitPartRatio g0 k0 * expSeriesOneVar β

def unitRatioExpCoeff (g0 k0 : MvPowerSeries (Fin 1) L) (β : L) (n : ℕ) : L :=
  coeff (Finsupp.single 0 n) (unitRatioExp g0 k0 β) / coeff (0 : Fin 1 →₀ ℕ) (unitRatioExp g0 k0 β)

theorem norm_sub_le_max_ultrametric₂ (a b : L) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

theorem unitPartInv_spec {k0 : MvPowerSeries (Fin 1) L} (hk : k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (hk0 : k0 ≠ 0) :
    unitPartInv k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) ∧ unitPartInv k0 * weierstrassUnitPart k0 = 1 := by
  obtain ⟨hBT, hBw, -, -, -⟩ := weierstrassUnitPart_props hk hk0
  have hex : ∃ a ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)), a * weierstrassUnitPart k0 = 1 := exists_inverse_of_hasWeierstrassDegree_zero hBT hBw
  rw [unitPartInv, dif_pos hex]
  exact Classical.choose_spec hex

theorem gauss_one_var_one : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (1 : MvPowerSeries (Fin 1) L) = 1 := by
  have := polyradiusGaussNorm_C (fun _ : Fin 1 => (1 : ℝ)) (1 : L)
  rw [map_one, norm_one] at this; exact this

theorem coeff0_exp (b : L) : coeff (0 : Fin 1 →₀ ℕ) (expSeriesOneVar b) = 1 := by
  have := exp1_coeff b 0
  rw [Finsupp.single_zero] at this; rw [this]; simp

theorem unitPartRatio_props {g0 k0 : MvPowerSeries (Fin 1) L}
    (hg : g0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hk : k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (hg0 : g0 ≠ 0) (hk0 : k0 ≠ 0) :
    unitPartRatio g0 k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) ∧ coeff (0 : Fin 1 →₀ ℕ) (unitPartRatio g0 k0) ≠ 0 ∧
      ∀ t, ‖coeff t (unitPartRatio g0 k0)‖ ≤ ‖coeff (0 : Fin 1 →₀ ℕ) (unitPartRatio g0 k0)‖ := by
  have hrh : ∀ i : Fin 1, (0 : ℝ) < (fun _ : Fin 1 => (1 : ℝ)) i := fun _ => one_pos
  obtain ⟨hAT, -, hA0, hgA, -⟩ := weierstrassUnitPart_props hg hg0
  obtain ⟨hBT, -, hB0, hgB, -⟩ := weierstrassUnitPart_props hk hk0
  obtain ⟨hBiT, hBi⟩ := unitPartInv_spec hk hk0
  have hc0 : coeff (0 : Fin 1 →₀ ℕ) (unitPartInv k0) * coeff 0 (weierstrassUnitPart k0) = 1 := by
    rw [← coeff_zero_mul_oneVar, hBi]; simp
  have hBi0 : coeff (0 : Fin 1 →₀ ℕ) (unitPartInv k0) ≠ 0 := by
    intro h; rw [h, zero_mul] at hc0; exact zero_ne_one hc0
  have hgBi : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (unitPartInv k0) =
      ‖coeff (0 : Fin 1 →₀ ℕ) (unitPartInv k0)‖ := by
    have h1 : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (unitPartInv k0) *
        polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (weierstrassUnitPart k0) = 1 := by
      rw [← polyradiusGaussNorm_mul hrh hBiT hBT, hBi, gauss_one_var_one]
    have h2 : ‖coeff (0 : Fin 1 →₀ ℕ) (unitPartInv k0)‖ * ‖coeff (0 : Fin 1 →₀ ℕ) (weierstrassUnitPart k0)‖ = 1 := by
      rw [← norm_mul, hc0, norm_one]
    rw [hgB] at h1
    have hpos : 0 < ‖coeff (0 : Fin 1 →₀ ℕ) (weierstrassUnitPart k0)‖ := norm_pos_iff.mpr hB0
    exact mul_right_cancel₀ hpos.ne' (h1.trans h2.symm)
  have hWT : unitPartRatio g0 k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) := mul_mem hAT hBiT
  have hW0 : coeff (0 : Fin 1 →₀ ℕ) (unitPartRatio g0 k0) =
      coeff 0 (weierstrassUnitPart g0) * coeff 0 (unitPartInv k0) := coeff_zero_mul_oneVar _ _
  refine ⟨hWT, by rw [hW0]; exact mul_ne_zero hA0 hBi0, fun t => ?_⟩
  refine (norm_coeff_le_polyradiusGaussNorm_one hWT t).trans (le_of_eq ?_)
  rw [unitPartRatio, polyradiusGaussNorm_mul hrh hAT hBiT, hgA, hgBi, ← norm_mul, ← hW0, unitPartRatio]

theorem coeff_zero_unitRatioExp (g0 k0 : MvPowerSeries (Fin 1) L) (β : L) :
    coeff (0 : Fin 1 →₀ ℕ) (unitRatioExp g0 k0 β) = coeff 0 (unitPartRatio g0 k0) := by
  rw [unitRatioExp, coeff_zero_mul_oneVar, coeff0_exp, mul_one]

theorem unitRatioExp_le {g0 k0 : MvPowerSeries (Fin 1) L}
    (hg : g0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hk : k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (hg0 : g0 ≠ 0) (hk0 : k0 ≠ 0) {β : L} {Lb : ℝ} (hLb1 : 1 ≤ Lb)
    (hLb : ∀ b : ℕ, ‖β ^ b / (b.factorial : L)‖ ≤ Lb ^ b) (j : ℕ) :
    ‖coeff (Finsupp.single 0 j) (unitRatioExp g0 k0 β)‖ ≤ Lb ^ j * ‖coeff (0 : Fin 1 →₀ ℕ) (unitPartRatio g0 k0)‖ := by
  obtain ⟨-, -, hWle⟩ := unitPartRatio_props hg hk hg0 hk0
  rw [unitRatioExp, coeff_mul1]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
  rw [exp1_coeff, norm_mul]
  have hx2 : x.2 ≤ j := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega
  calc ‖coeff (Finsupp.single 0 x.1) (unitPartRatio g0 k0)‖ * ‖β ^ x.2 / (x.2.factorial : L)‖
      ≤ ‖coeff (0 : Fin 1 →₀ ℕ) (unitPartRatio g0 k0)‖ * Lb ^ x.2 :=
        mul_le_mul (hWle _) (hLb _) (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖coeff (0 : Fin 1 →₀ ℕ) (unitPartRatio g0 k0)‖ * Lb ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLb1 hx2) (norm_nonneg _)
    _ = _ := mul_comm _ _

theorem hasWeierstrassDegree_C_mul_expSeriesOneVar {c b : L} (hc0 : c ≠ 0)
    (hsmall : ∀ n : ℕ, 1 ≤ n → ‖b ^ n / (n.factorial : L)‖ < 1)
    (hT : MvPowerSeries.C c * expSeriesOneVar b ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) :
    hasWeierstrassDegree (MvPowerSeries.C c * expSeriesOneVar b) 0 := by
  have hco : ∀ t, coeff t (MvPowerSeries.C c * expSeriesOneVar b) = c * (b ^ (t 0) / ((t 0).factorial : L)) :=
    fun t => MvPowerSeries.coeff_C_mul t _ c
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hsm : ∀ t : Fin 1 →₀ ℕ, 0 < t 0 → ‖coeff t (MvPowerSeries.C c * expSeriesOneVar b)‖ < ‖c‖ := by
    intro t ht
    rw [hco, norm_mul]
    have := hsmall (t 0) ht
    calc ‖c‖ * ‖b ^ t 0 / ((t 0).factorial : L)‖ < ‖c‖ * 1 := mul_lt_mul_of_pos_left this hcpos
      _ = ‖c‖ := mul_one _
  have hc00 : coeff (0 : Fin 1 →₀ ℕ) (MvPowerSeries.C c * expSeriesOneVar b) = c := by rw [hco]; simp
  have hg : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (MvPowerSeries.C c * expSeriesOneVar b) = ‖c‖ := by
    apply le_antisymm
    · refine polyradiusGaussNorm_le_of_forall_le (norm_nonneg c) fun t => ?_
      rw [fin_one_prod_one_pow, mul_one]
      rcases Nat.eq_zero_or_pos (t 0) with h | h
      · rw [finsupp_fin_one_eq_single₃ t, h, Finsupp.single_zero, hc00]
      · exact (hsm t h).le
    · have := norm_coeff_le_polyradiusGaussNorm_one hT (0 : Fin 1 →₀ ℕ)
      rwa [hc00] at this
  refine ⟨fun h0 => ?_, by rw [Finsupp.single_zero, hc00, hg], fun t ht => by rw [hg]; exact hsm t ht⟩
  have := hc00; rw [h0, map_zero] at this; exact hc0 this.symm

theorem g1_ne {G : MvPowerSeries (Fin 1) L} (hG : G ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (hG0 : G ≠ 0) : 0 < polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G :=
  polyradiusGaussNorm_pos (fun _ => one_pos) hG hG0

theorem mul_ne_zero_of_mem_tateAlgebra {G H : MvPowerSeries (Fin 1) L} (hG : G ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (hH : H ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hG0 : G ≠ 0) (hH0 : H ≠ 0) : G * H ≠ 0 := by
  intro h
  have := polyradiusGaussNorm_mul (fun _ => one_pos) hG hH
  rw [h, polyradiusGaussNorm_one_zero] at this
  have := mul_pos (g1_ne hG hG0) (g1_ne hH hH0)
  linarith

theorem twistedSeries_mem_and_ne_zero {lam : L} (hlam : ‖lam‖ = 1) {m : L →+* L} (hm : ∀ x, ‖m x‖ = ‖x‖)
    {G : MvPowerSeries (Fin 1) L} (hG : G ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hG0 : G ≠ 0) :
    twistedSeries lam m G ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) ∧ twistedSeries lam m G ≠ 0 := by
  have h := weierstrass_degree_of_coeff_norm_eq (twF_norm hlam (fun x => hm x) G) hG
  refine ⟨h.1, fun h0 => ?_⟩
  have h2 := h.2.1; rw [h0, polyradiusGaussNorm_one_zero] at h2
  have := g1_ne hG hG0; linarith

theorem norm_twisted_coeff_sub_le {g0 k0 : MvPowerSeries (Fin 1) L}
    (hg : g0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hk : k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (hg0 : g0 ≠ 0) (hk0 : k0 ≠ 0) {lam : L} (hlam : ‖lam‖ = 1) (m : L →+* L)
    (hm : ∀ x, ‖m x‖ = ‖x‖) {c βs β : L} (hc : c ≠ 0) (hβ : lam * m β = βs + β)
    (hexT : MvPowerSeries.C c * expSeriesOneVar βs ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (hsmall : ∀ n : ℕ, 1 ≤ n → ‖βs ^ n / (n.factorial : L)‖ < 1) {ε' : ℝ} (hε' : ε' < 1)
    (hclose : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ))
      (twistedSeries lam m g0 * (MvPowerSeries.C c * expSeriesOneVar βs) * k0 - g0 * twistedSeries lam m k0) ≤
        ε' * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (g0 * twistedSeries lam m k0))
    {Lb : ℝ} (hLb1 : 1 ≤ Lb) (hLb : ∀ b : ℕ, ‖β ^ b / (b.factorial : L)‖ ≤ Lb ^ b) (n : ℕ) :
    ‖lam ^ n * m (unitRatioExpCoeff g0 k0 β n) - unitRatioExpCoeff g0 k0 β n‖ ≤ Lb ^ n * ε' := by
  have hlam0 : lam ≠ 0 := by intro h; rw [h, norm_zero] at hlam; exact zero_ne_one hlam
  set tw := twistedSeries lam m with htw
  set A := weierstrassUnitPart g0 with hA
  set B := weierstrassUnitPart k0 with hB
  set Bi := unitPartInv k0 with hBidef
  set W := unitPartRatio g0 k0 with hW
  set E := MvPowerSeries.C c * expSeriesOneVar βs with hE
  obtain ⟨htgT, htg0⟩ := twistedSeries_mem_and_ne_zero hlam hm hg hg0
  obtain ⟨htkT, htk0⟩ := twistedSeries_mem_and_ne_zero hlam hm hk hk0
  have hE0 : E ≠ 0 := (hasWeierstrassDegree_C_mul_expSeriesOneVar hc hsmall hexT).1
  have hEw := hasWeierstrassDegree_C_mul_expSeriesOneVar hc hsmall hexT
  obtain ⟨Ng, hNg⟩ := weierstrassUnitPart_tw hlam m hm hg hg0
  obtain ⟨Nk, hNk⟩ := weierstrassUnitPart_tw hlam m hm hk hk0
  have hG1T : g0 * tw k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) := mul_mem hg htkT
  have hG10 : g0 * tw k0 ≠ 0 := mul_ne_zero_of_mem_tateAlgebra hg htkT hg0 htk0
  have hprodMemTate : tw g0 * E ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) := mul_mem htgT hexT
  have hG2a0 : tw g0 * E ≠ 0 := mul_ne_zero_of_mem_tateAlgebra htgT hexT htg0 hE0
  have hG2T : tw g0 * E * k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) := mul_mem hprodMemTate hk
  have hup1 : weierstrassUnitPart (g0 * tw k0) = A * (MvPowerSeries.C (lam ^ Nk) * tw B) := by
    rw [weierstrassUnitPart_mul hg htkT hg0 htk0, hNk]
  have hup2 : weierstrassUnitPart (tw g0 * E * k0) = MvPowerSeries.C (lam ^ Ng) * tw A * E * B := by
    rw [weierstrassUnitPart_mul hprodMemTate hk hG2a0 hk0, weierstrassUnitPart_mul htgT hexT htg0 hE0, hNg,
      weierstrassUnitPart_unit hexT hEw]
  obtain ⟨q, hqT, hqle, hstab⟩ := weierstrassUnitPart_stable hG1T hG2T hG10 hε' hclose
  rw [hup1, hup2] at hstab
  obtain ⟨-, hBBi⟩ := unitPartInv_spec hk hk0
  have htwB : tw Bi * tw B = 1 := by rw [htw, ← twistedSeries_mul, hBBi, twistedSeries_one]
  have htwW : tw W = tw A * tw Bi := by rw [hW, unitPartRatio, htw, twistedSeries_mul]
  set a' := lam ^ Ng with ha'
  set b' := lam ^ Nk with hb'
  have key : MvPowerSeries.C a' * tw W * E = MvPowerSeries.C b' * W * (1 + q) := by
    rw [htwW, hW, unitPartRatio]
    linear_combination (Bi * tw Bi) * hstab - (MvPowerSeries.C a' * tw A * tw Bi * E) * hBBi +
      (MvPowerSeries.C b' * A * Bi * (1 + q)) * htwB
  set V := unitRatioExp g0 k0 β with hV
  have htwV : tw V = tw W * expSeriesOneVar βs * expSeriesOneVar β := by
    rw [hV, unitRatioExp, htw, twistedSeries_mul, twF_exp1, hβ, exp1_add]; ring
  have keyV : MvPowerSeries.C (a' * c) * tw V = MvPowerSeries.C b' * (V + V * q) := by
    rw [htwV, map_mul]
    have : V = W * expSeriesOneVar β := rfl
    rw [this]
    linear_combination (expSeriesOneVar β) * key
  have hcoefn : ∀ j : ℕ, a' * c * (lam ^ j * m (coeff (Finsupp.single 0 j) V)) =
      b' * (coeff (Finsupp.single 0 j) V + coeff (Finsupp.single 0 j) (V * q)) := by
    intro j
    have := congrArg (coeff (Finsupp.single 0 j)) keyV
    rwa [coeff_C_mul, coeff_C_mul, map_add, coeff_twF, Finsupp.single_eq_same] at this
  obtain ⟨hWT, hW00, hWle⟩ := unitPartRatio_props hg hk hg0 hk0
  have hV0 : coeff (0 : Fin 1 →₀ ℕ) V = coeff 0 W := coeff_zero_unitRatioExp g0 k0 β
  have hV00 : coeff (0 : Fin 1 →₀ ℕ) V ≠ 0 := by rw [hV0]; exact hW00
  have hq0 : ‖coeff (0 : Fin 1 →₀ ℕ) q‖ ≤ ε' := (norm_coeff_le_polyradiusGaussNorm_one hqT 0).trans hqle
  have hq0lt : ‖coeff (0 : Fin 1 →₀ ℕ) q‖ < 1 := lt_of_le_of_lt hq0 hε'
  have h1q : ‖1 + coeff (0 : Fin 1 →₀ ℕ) q‖ = 1 := by
    have hne : ‖coeff (0 : Fin 1 →₀ ℕ) q‖ ≠ ‖(1 : L)‖ := by rw [norm_one]; exact ne_of_lt hq0lt
    rw [add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one,
      max_eq_right hq0lt.le]
  have h1q0 : 1 + coeff (0 : Fin 1 →₀ ℕ) q ≠ 0 := by
    intro h; rw [h, norm_zero] at h1q; exact zero_ne_one h1q
  have hc0 : a' * c * m (coeff (0 : Fin 1 →₀ ℕ) V) =
      b' * (coeff (0 : Fin 1 →₀ ℕ) V * (1 + coeff (0 : Fin 1 →₀ ℕ) q)) := by
    have := hcoefn 0
    rw [Finsupp.single_zero, pow_zero, one_mul, coeff_zero_mul_oneVar] at this
    rw [this]; ring
  have ha'0 : a' ≠ 0 := pow_ne_zero _ hlam0
  have hb'0 : b' ≠ 0 := pow_ne_zero _ hlam0
  have hmV0 : m (coeff (0 : Fin 1 →₀ ℕ) V) ≠ 0 := by
    intro h; apply hV00; rw [← norm_eq_zero, ← hm, h, norm_zero]
  set Vn := coeff (Finsupp.single 0 n) V with hVn
  set Pn := coeff (Finsupp.single 0 n) (V * q) with hPn
  set V0 := coeff (0 : Fin 1 →₀ ℕ) V with hyp318
  set q0 := coeff (0 : Fin 1 →₀ ℕ) q with hyp470
  have hid : lam ^ n * m (unitRatioExpCoeff g0 k0 β n) - unitRatioExpCoeff g0 k0 β n = (Pn - Vn * q0) / (V0 * (1 + q0)) := by
    have hn := hcoefn n
    rw [← hVn, ← hPn] at hn
    have e1 : lam ^ n * m Vn = b' * (Vn + Pn) / (a' * c) := by
      rw [eq_div_iff (mul_ne_zero ha'0 hc)]; linear_combination hn
    have e0 : m V0 = b' * (V0 * (1 + q0)) / (a' * c) := by
      rw [eq_div_iff (mul_ne_zero ha'0 hc)]; linear_combination hc0
    show lam ^ n * m (Vn / V0) - Vn / V0 = _
    rw [map_div₀, ← mul_div_assoc, e1, e0]
    field_simp
    ring
  rw [hid, norm_div, norm_mul, h1q, mul_one]
  have hWconstPos : 0 < ‖coeff (0 : Fin 1 →₀ ℕ) W‖ := norm_pos_iff.mpr hW00
  rw [show ‖coeff (0 : Fin 1 →₀ ℕ) V‖ = ‖coeff (0 : Fin 1 →₀ ℕ) W‖ from congrArg norm hV0,
    div_le_iff₀ hWconstPos]
  have hVj := unitRatioExp_le hg hk hg0 hk0 hLb1 hLb
  refine (norm_sub_le_max_ultrametric₂ _ _).trans (max_le ?_ ?_)
  · rw [hPn, coeff_mul1]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by
      have : 0 ≤ ε' := (norm_nonneg _).trans hq0
      positivity) fun x hx => ?_
    rw [norm_mul]
    have hx1 : x.1 ≤ n := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega
    calc ‖coeff (Finsupp.single 0 x.1) V‖ * ‖coeff (Finsupp.single 0 x.2) q‖
        ≤ (Lb ^ x.1 * ‖coeff (0 : Fin 1 →₀ ℕ) W‖) * ε' :=
          mul_le_mul (hVj x.1) ((norm_coeff_le_polyradiusGaussNorm_one hqT _).trans hqle) (norm_nonneg _)
            (by positivity)
      _ ≤ (Lb ^ n * ‖coeff (0 : Fin 1 →₀ ℕ) W‖) * ε' := by
          have : 0 ≤ ε' := (norm_nonneg _).trans hq0
          gcongr
      _ = Lb ^ n * ε' * ‖coeff (0 : Fin 1 →₀ ℕ) W‖ := by ring
  · rw [norm_mul]
    calc ‖Vn‖ * ‖q0‖ ≤ (Lb ^ n * ‖coeff (0 : Fin 1 →₀ ℕ) W‖) * ε' :=
          mul_le_mul (hVj n) hq0 (norm_nonneg _) (by positivity)
      _ = Lb ^ n * ε' * ‖coeff (0 : Fin 1 →₀ ℕ) W‖ := by ring

theorem exists_large_unitRatioExpCoeff {g0 k0 : MvPowerSeries (Fin 1) L}
    (hg : g0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hk : k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (hg0 : g0 ≠ 0) (hk0 : k0 ≠ 0) {β : L} {Lb : ℝ} (hLb1 : 1 ≤ Lb)
    (hLb : ∀ b : ℕ, ‖β ^ b / (b.factorial : L)‖ ≤ Lb ^ b) {N : ℕ}
    (hN : 1 < ‖β ^ N / (N.factorial : L)‖) :
    ∃ j, 1 ≤ j ∧ j ≤ N ∧ 1 < ‖unitRatioExpCoeff g0 k0 β j‖ * Lb ^ N := by
  obtain ⟨hWT, hW00, hWle⟩ := unitPartRatio_props hg hk hg0 hk0
  set W := unitPartRatio g0 k0 with hW
  set V := unitRatioExp g0 k0 β with hV
  have hV0 : coeff (0 : Fin 1 →₀ ℕ) V = coeff 0 W := coeff_zero_unitRatioExp g0 k0 β
  have hWV : W = V * expSeriesOneVar (-β) := by
    rw [hV, unitRatioExp, mul_assoc, exp1_neg, mul_one]
  by_contra hcon
  push Not at hcon
  set v := unitRatioExpCoeff g0 k0 β with hvdef
  have hWN : coeff (Finsupp.single 0 N) W / coeff (0 : Fin 1 →₀ ℕ) V =
      ∑ k ∈ Finset.range (N + 1), v k * ((-β) ^ (N - k) / ((N - k).factorial : L)) := by
    conv_lhs => rw [hWV]
    rw [coeff_mul1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [exp1_coeff, hvdef, unitRatioExpCoeff]
    ring
  rw [Finset.sum_range_succ'] at hWN
  have hv0 : v 0 = 1 := by
    rw [hvdef, unitRatioExpCoeff, Finsupp.single_zero, div_self (by rw [hV0]; exact hW00)]
  rw [hv0, one_mul, Nat.sub_zero] at hWN
  have hlhs : ‖coeff (Finsupp.single 0 N) W / coeff (0 : Fin 1 →₀ ℕ) V‖ ≤ 1 := by
    rw [norm_div, hV0, div_le_one (norm_pos_iff.mpr hW00)]; exact hWle _
  have hrest : ‖∑ k ∈ Finset.range N, v (k + 1) * ((-β) ^ (N - (k + 1)) / ((N - (k + 1)).factorial : L))‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k hk => ?_
    have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
    rw [norm_mul]
    have h1 : ‖(-β) ^ (N - (k + 1)) / ((N - (k + 1)).factorial : L)‖ ≤ Lb ^ N := by
      rw [neg_pow, mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact (hLb _).trans (pow_le_pow_right₀ hLb1 (by omega))
    calc ‖v (k + 1)‖ * ‖(-β) ^ (N - (k + 1)) / ((N - (k + 1)).factorial : L)‖ ≤ ‖v (k + 1)‖ * Lb ^ N :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ 1 := hcon (k + 1) (by omega) hkN
  have htop : (-β) ^ N / (N.factorial : L) = coeff (Finsupp.single 0 N) W / coeff (0 : Fin 1 →₀ ℕ) V -
      ∑ k ∈ Finset.range N, v (k + 1) * ((-β) ^ (N - (k + 1)) / ((N - (k + 1)).factorial : L)) := by
    rw [hWN]; ring
  have hnorm : ‖(-β) ^ N / (N.factorial : L)‖ = ‖β ^ N / (N.factorial : L)‖ := by
    rw [neg_pow, mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have : ‖(-β) ^ N / (N.factorial : L)‖ ≤ 1 := by
    rw [htop]; exact (norm_sub_le_max_ultrametric₂ _ _).trans (max_le hlhs hrest)
  rw [hnorm] at this; linarith

theorem unitRatioExpCoeff_fix {g0 k0 : MvPowerSeries (Fin 1) L}
    (hg : g0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hk : k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (hg0 : g0 ≠ 0) (hk0 : k0 ≠ 0) (m : L →+* L) (hm : ∀ x, ‖m x‖ = ‖x‖)
    (hmg : twistedSeries 1 m g0 = g0) (hmk : twistedSeries 1 m k0 = k0) {β : L} (hmβ : m β = β) (n : ℕ) :
    m (unitRatioExpCoeff g0 k0 β n) = unitRatioExpCoeff g0 k0 β n := by
  have h1 : ‖(1 : L)‖ = 1 := norm_one
  obtain ⟨Ng, hNg⟩ := weierstrassUnitPart_tw h1 m hm hg hg0
  obtain ⟨Nk, hNk⟩ := weierstrassUnitPart_tw h1 m hm hk hk0
  rw [hmg, one_pow, map_one, one_mul] at hNg
  rw [hmk, one_pow, map_one, one_mul] at hNk
  obtain ⟨-, hBBi⟩ := unitPartInv_spec hk hk0
  have hBi : twistedSeries 1 m (unitPartInv k0) = unitPartInv k0 := by
    have e : twistedSeries 1 m (unitPartInv k0) * weierstrassUnitPart k0 = 1 := by
      conv_lhs => rw [hNk]
      rw [← twistedSeries_mul, hBBi, twistedSeries_one]
    calc twistedSeries 1 m (unitPartInv k0) = twistedSeries 1 m (unitPartInv k0) * (weierstrassUnitPart k0 * unitPartInv k0) := by
          rw [mul_comm (weierstrassUnitPart k0), hBBi, mul_one]
      _ = unitPartInv k0 := by rw [← mul_assoc, e, one_mul]
  have hV : twistedSeries 1 m (unitRatioExp g0 k0 β) = unitRatioExp g0 k0 β := by
    rw [unitRatioExp, unitPartRatio, twistedSeries_mul, twistedSeries_mul, ← hNg, hBi, twF_exp1, one_mul, hmβ]
  have hc : ∀ t, m (coeff t (unitRatioExp g0 k0 β)) = coeff t (unitRatioExp g0 k0 β) := fun t => by
    have := congrArg (coeff t) hV
    rwa [coeff_twF, one_pow, one_mul] at this
  rw [unitRatioExpCoeff, map_div₀, hc, hc]

end

end AbsoluteGrothendieck.UniformSenBounds.Core

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.InvariantStability

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.R MvPowerSeries

noncomputable section

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]

open Classical in
def weierstrassUnitPart (G : MvPowerSeries (Fin 1) L) : MvPowerSeries (Fin 1) L :=
  if h : ∃ x : MvPowerSeries (Fin 1) L × MvPowerSeries (Fin 1) L × ℕ, isWeierstrassPreparation G x.1 x.2.1 x.2.2
  then (Classical.choose h).2.1 else 1

theorem weierstrassUnitPart_eq [CompleteSpace L] {G P w : MvPowerSeries (Fin 1) L} {N : ℕ}
    (h : isWeierstrassPreparation G P w N) : weierstrassUnitPart G = w := by
  have hex : ∃ x : MvPowerSeries (Fin 1) L × MvPowerSeries (Fin 1) L × ℕ,
      isWeierstrassPreparation G x.1 x.2.1 x.2.2 := ⟨(P, w, N), h⟩
  rw [weierstrassUnitPart, dif_pos hex]
  exact (isWeierstrassPreparation_unique (Classical.choose_spec hex) h).2.2

theorem exists_isWeierstrassPreparation_unitPart [CompleteSpace L] {G : MvPowerSeries (Fin 1) L}
    (hG : G ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hG0 : G ≠ 0) :
    ∃ P N, isWeierstrassPreparation G P (weierstrassUnitPart G) N := by
  obtain ⟨N, hN⟩ := hasWeierstrassDegree_exists hG hG0
  obtain ⟨P, w, h⟩ := exists_isWeierstrassPreparation hG hN
  exact ⟨P, N, by rw [weierstrassUnitPart_eq h]; exact h⟩

theorem weierstrassUnitPart_props [CompleteSpace L] {G : MvPowerSeries (Fin 1) L}
    (hG : G ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hG0 : G ≠ 0) :
    weierstrassUnitPart G ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) ∧ hasWeierstrassDegree (weierstrassUnitPart G) 0 ∧
      coeff (0 : Fin 1 →₀ ℕ) (weierstrassUnitPart G) ≠ 0 ∧
      polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (weierstrassUnitPart G) = ‖coeff (0 : Fin 1 →₀ ℕ) (weierstrassUnitPart G)‖ ∧
      polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G = polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (weierstrassUnitPart G) := by
  obtain ⟨P, N, hP, hw, hw0, hGPw⟩ := exists_isWeierstrassPreparation_unitPart hG hG0
  refine ⟨hw, hw0, coeff_zero_ne_zero_of_hasWeierstrassDegree_zero hw hw0, (norm_coeff_zero_of_hasWeierstrassDegree_zero hw0).symm, ?_⟩
  conv_lhs => rw [hGPw]
  rw [polyradiusGaussNorm_mul (fun _ => one_pos) hP.1 hw, dist_gauss hP, one_mul]

theorem weierstrassUnitPart_mul [CompleteSpace L] {G₁ G₂ : MvPowerSeries (Fin 1) L}
    (h1 : G₁ ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (h2 : G₂ ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (h10 : G₁ ≠ 0) (h20 : G₂ ≠ 0) :
    weierstrassUnitPart (G₁ * G₂) = weierstrassUnitPart G₁ * weierstrassUnitPart G₂ := by
  obtain ⟨P₁, N₁, hp1⟩ := exists_isWeierstrassPreparation_unitPart h1 h10
  obtain ⟨P₂, N₂, hp2⟩ := exists_isWeierstrassPreparation_unitPart h2 h20
  apply weierstrassUnitPart_eq (P := P₁ * P₂) (N := N₁ + N₂)
  refine ⟨isDistinguishedSeries_mul hp1.1 hp2.1, mul_mem hp1.2.1 hp2.2.1, ?_, ?_⟩
  · have := hasWeierstrassDegree_mul hp1.2.1 hp2.2.1 hp1.2.2.1 hp2.2.2.1; rwa [add_zero] at this
  · have e1 := hp1.2.2.2
    have e2 := hp2.2.2.2
    calc G₁ * G₂ = (P₁ * weierstrassUnitPart G₁) * (P₂ * weierstrassUnitPart G₂) := by rw [← e1, ← e2]
      _ = P₁ * P₂ * (weierstrassUnitPart G₁ * weierstrassUnitPart G₂) := by ring

theorem weierstrassUnitPart_unit [CompleteSpace L] {w : MvPowerSeries (Fin 1) L}
    (hw : w ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hw0 : hasWeierstrassDegree w 0) : weierstrassUnitPart w = w :=
  weierstrassUnitPart_eq ⟨isDistinguishedSeries_one, hw, hw0, by rw [one_mul]⟩

theorem weierstrassUnitPart_tw [CompleteSpace L] {lam : L} (hlam : ‖lam‖ = 1) (m : L →+* L)
    (hm : ∀ x, ‖m x‖ = ‖x‖) {G : MvPowerSeries (Fin 1) L}
    (hG : G ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hG0 : G ≠ 0) :
    ∃ N : ℕ, weierstrassUnitPart (twistedSeries lam m G) =
      MvPowerSeries.C (lam ^ N) * twistedSeries lam m (weierstrassUnitPart G) := by
  have hlam0 : lam ≠ 0 := by intro h; rw [h, norm_zero] at hlam; exact zero_ne_one hlam
  obtain ⟨P, N, hP, hw, hw0, hGPw⟩ := exists_isWeierstrassPreparation_unitPart hG hG0
  set w := weierstrassUnitPart G with hwdef
  refine ⟨N, ?_⟩
  set c : L := lam ^ N with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ hlam0
  have hcn : ‖c‖ = 1 := by rw [hc, norm_pow, hlam, one_pow]
  have hcin : ‖c⁻¹‖ = 1 := by rw [norm_inv, hcn, inv_one]
  set P' := MvPowerSeries.C c⁻¹ * twistedSeries lam m P with hP'
  set w' := MvPowerSeries.C c * twistedSeries lam m w with hw'
  have hsplit : twistedSeries lam m G = P' * w' := by
    rw [hGPw, twistedSeries_mul, hP', hw']
    have : (MvPowerSeries.C c⁻¹ * MvPowerSeries.C c : MvPowerSeries (Fin 1) L) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    calc twistedSeries lam m P * twistedSeries lam m w
        = (MvPowerSeries.C c⁻¹ * MvPowerSeries.C c) * (twistedSeries lam m P * twistedSeries lam m w) := by
          rw [this, one_mul]
      _ = _ := by ring
  have hP'n : ∀ t, ‖coeff t P'‖ = ‖coeff t P‖ := fun t => by
    rw [hP', coeff_C_mul_oneVar, norm_mul, hcin, one_mul, twF_norm hlam (fun x => hm x)]
  have hw'n : ∀ t, ‖coeff t w'‖ = ‖coeff t w‖ := fun t => by
    rw [hw', coeff_C_mul_oneVar, norm_mul, hcn, one_mul, twF_norm hlam (fun x => hm x)]
  have hdist : IsDistinguishedPolynomial P' N := by
    refine ⟨(weierstrass_degree_of_coeff_norm_eq hP'n hP.1).1, ?_, fun t ht => ?_, fun t => by rw [hP'n]; exact hP.2.2.2 t⟩
    · rw [hP', coeff_C_mul_oneVar, coeff_twF, hP.2.1, m.map_one, mul_one, Finsupp.single_eq_same,
        ← hc, inv_mul_cancel₀ hc0]
    · rw [hP', coeff_C_mul_oneVar, coeff_twF, hP.2.2.1 t ht, m.map_zero, mul_zero, mul_zero]
  have hwe := weierstrass_degree_of_coeff_norm_eq hw'n hw
  exact weierstrassUnitPart_eq ⟨hdist, hwe.1, hwe.2.2 0 hw0, hsplit⟩

theorem weierstrassUnitPart_stable [CompleteSpace L] {G₁ G₂ : MvPowerSeries (Fin 1) L}
    (hG₁ : G₁ ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hG₂ : G₂ ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (h₁0 : G₁ ≠ 0) {ε : ℝ} (hε : ε < 1)
    (h : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (G₂ - G₁) ≤ ε * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G₁) :
    ∃ q ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)), polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) q ≤ ε ∧
      weierstrassUnitPart G₂ = weierstrassUnitPart G₁ * (1 + q) := by
  have hrh : ∀ i : Fin 1, (0 : ℝ) < (fun _ : Fin 1 => (1 : ℝ)) i := fun _ => one_pos
  set g₁ := polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G₁ with hg₁
  have hg₁pos : 0 < g₁ := polyradiusGaussNorm_pos hrh hG₁ h₁0
  set e := G₂ - G₁ with he
  have heT : e ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) := sub_mem hG₂ hG₁
  have hel : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) e < g₁ := by
    calc _ ≤ ε * g₁ := h
      _ < 1 * g₁ := mul_lt_mul_of_pos_right hε hg₁pos
      _ = g₁ := one_mul _
  obtain ⟨N, hN⟩ := hasWeierstrassDegree_exists hG₁ h₁0
  have hG₂eq : G₂ = G₁ + e := by rw [he]; ring
  have hcoef : ∀ t, ‖coeff t e‖ < g₁ := fun t => lt_of_le_of_lt (norm_coeff_le_polyradiusGaussNorm_one heT t) hel
  have hg₂ : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G₂ = g₁ := by
    apply le_antisymm
    · rw [hG₂eq]
      exact (polyradiusGaussNorm_add_le_max hrh hG₁ heT).trans (max_le le_rfl hel.le)
    · have h1 : G₁ = G₂ - e := by rw [he]; ring
      have h2 := polyradiusGaussNorm_add_le_max hrh hG₂ (neg_mem heT)
      rw [← sub_eq_add_neg, ← h1] at h2
      have hne : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (-e) = polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) e :=
        (weierstrass_degree_of_coeff_norm_eq (fun t => by rw [map_neg, norm_neg]) heT).2.1
      rw [hne] at h2
      rcases le_max_iff.mp h2 with h3 | h3
      · exact h3
      · exact absurd h3 (not_le.mpr hel)
  have hN₂ : hasWeierstrassDegree G₂ N := by
    have hne : ‖coeff (Finsupp.single 0 N) e‖ ≠ ‖coeff (Finsupp.single 0 N) G₁‖ := by
      rw [hN.2.1]; exact ne_of_lt (hcoef _)
    refine ⟨fun h0 => ?_, ?_, fun t ht => ?_⟩
    · rw [h0, polyradiusGaussNorm_one_zero] at hg₂; linarith
    · rw [hg₂, hG₂eq, map_add, add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
        hN.2.1, max_eq_right (hcoef _).le]
    · rw [hg₂, hG₂eq, map_add]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hN.2.2 t ht) (hcoef t))
  obtain ⟨P₁, w₁, hP₁, hw₁, hw₁0, hGw₁⟩ := exists_isWeierstrassPreparation hG₁ hN
  obtain ⟨P₂, w₂, hP₂, hw₂, hw₂0, hGw₂⟩ := exists_isWeierstrassPreparation hG₂ hN₂
  obtain ⟨a₁, ha₁, haw₁⟩ := exists_inverse_of_hasWeierstrassDegree_zero hw₁ hw₁0
  have hgw₁ : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) w₁ = g₁ := by
    rw [hg₁, hGw₁, polyradiusGaussNorm_mul hrh hP₁.1 hw₁, dist_gauss hP₁, one_mul]
  have hga₁ : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) a₁ * g₁ = 1 := by
    rw [← hgw₁, ← polyradiusGaussNorm_mul hrh ha₁ hw₁, haw₁]
    have := polyradiusGaussNorm_C (fun _ : Fin 1 => (1 : ℝ)) (1 : L)
    rw [map_one, norm_one] at this; exact this
  obtain ⟨q, hq, r, hr, hrN, hdiv⟩ := tateAlgebra_weierstrass_division hP₂.1 (hasWeierstrassDegree_of_isDistinguishedSeries hP₂) (mul_mem heT ha₁)
  have hid := polyradiusGaussNorm_mul_add_eq_max hP₂.1 (hasWeierstrassDegree_of_isDistinguishedSeries hP₂) hq hr hrN
  rw [← hdiv, polyradiusGaussNorm_mul hrh heT ha₁, dist_gauss hP₂, mul_one] at hid
  have hqle : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) q ≤ ε := by
    have h1 : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) q ≤
        polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) e * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) a₁ :=
      (le_max_left (α := ℝ) _ _).trans hid.ge
    have h2 : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) e * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) a₁ ≤ ε := by
      have ha0 : 0 ≤ polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) a₁ := polyradiusGaussNorm_nonneg _ _
      calc _ ≤ ε * g₁ * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) a₁ := mul_le_mul_of_nonneg_right h ha0
        _ = ε * (polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) a₁ * g₁) := by ring
        _ = ε := by rw [hga₁, mul_one]
    exact h1.trans h2
  have hkey : (w₂ * a₁ - 1 - q) * P₂ + (P₂ - P₁ - r) = 0 := by
    have h1 : P₂ * w₂ * a₁ = P₁ + e * a₁ := by
      rw [← hGw₂, hG₂eq, hGw₁, add_mul, mul_assoc P₁, mul_comm w₁ a₁, haw₁, mul_one]
    have h2 : P₂ * w₂ * a₁ = P₁ + (q * P₂ + r) := by rw [h1, hdiv]
    linear_combination h2
  have hdT : P₂ - P₁ - r ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) := sub_mem (sub_mem hP₂.1 hP₁.1) hr
  have hdN : ∀ t : Fin 1 →₀ ℕ, N ≤ t 0 → coeff t (P₂ - P₁ - r) = 0 := by
    intro t ht
    rw [map_sub, map_sub, hrN t ht, sub_zero]
    rcases eq_or_lt_of_le ht with h | h
    · rw [finsupp_fin_one_eq_single₃ t, ← h, hP₁.2.1, hP₂.2.1, sub_self]
    · rw [hP₁.2.2.1 t h, hP₂.2.2.1 t h, sub_self]
  have hvT : w₂ * a₁ - 1 - q ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) :=
    sub_mem (sub_mem (mul_mem hw₂ ha₁) (one_mem _)) hq
  have hid2 := polyradiusGaussNorm_mul_add_eq_max hP₂.1 (hasWeierstrassDegree_of_isDistinguishedSeries hP₂) hvT hdT hdN
  rw [hkey, polyradiusGaussNorm_one_zero, dist_gauss hP₂, mul_one] at hid2
  have hv0 : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (w₂ * a₁ - 1 - q) = 0 :=
    le_antisymm ((le_max_left (α := ℝ) _ _).trans hid2.ge) (polyradiusGaussNorm_nonneg _ _)
  have hv : w₂ * a₁ = 1 + q := by
    have := (polyradiusGaussNorm_eq_zero_iff hrh hvT).mp hv0
    linear_combination this
  have hw₂eq : w₂ = w₁ * (1 + q) := by
    calc w₂ = w₂ * (a₁ * w₁) := by rw [haw₁, mul_one]
      _ = w₁ * (w₂ * a₁) := by ring
      _ = w₁ * (1 + q) := by rw [hv]
  refine ⟨q, hq, hqle, ?_⟩
  rw [weierstrassUnitPart_eq ⟨hP₂, hw₂, hw₂0, hGw₂⟩, weierstrassUnitPart_eq ⟨hP₁, hw₁, hw₁0, hGw₁⟩, hw₂eq]

theorem coeff_mul1 (f g : MvPowerSeries (Fin 1) L) (n : ℕ) :
    coeff (Finsupp.single 0 n) (f * g) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff (Finsupp.single 0 x.1) f * coeff (Finsupp.single 0 x.2) g := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rfl

def expSeriesOneVar (b : L) : MvPowerSeries (Fin 1) L :=
  fun t => b ^ (t 0) / ((t 0).factorial : L)

theorem exp1_coeff (b : L) (n : ℕ) :
    coeff (Finsupp.single 0 n) (expSeriesOneVar b) = b ^ n / (n.factorial : L) := by
  show b ^ ((Finsupp.single (0 : Fin 1) n) 0) / (((Finsupp.single (0 : Fin 1) n) 0).factorial : L) = _
  rw [Finsupp.single_eq_same]

variable [CharZero L]

theorem exp1_add (b b' : L) : expSeriesOneVar (b + b') = expSeriesOneVar b * expSeriesOneVar b' := by
  refine MvPowerSeries.ext fun t => ?_
  rw [finsupp_fin_one_eq_single₃ t, coeff_mul1, exp1_coeff, add_pow,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ t 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [exp1_coeff, exp1_coeff]
  have h1 : ((t 0).factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (k.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((t 0 - k).factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac0 : ((t 0).choose k : L) * ((k.factorial : L) * ((t 0 - k).factorial : L)) =
      ((t 0).factorial : L) := by
    have := Nat.choose_mul_factorial_mul_factorial hkn
    rw [← mul_assoc]; exact_mod_cast this
  have hfac : ((t 0).choose k : L) =
      ((t 0).factorial : L) / ((k.factorial : L) * ((t 0 - k).factorial : L)) :=
    eq_div_of_mul_eq (mul_ne_zero h2 h3) hfac0
  rw [hfac]
  field_simp

theorem exp1_zero : expSeriesOneVar (0 : L) = 1 := by
  refine MvPowerSeries.ext fun t => ?_
  rw [finsupp_fin_one_eq_single₃ t, exp1_coeff, coeff_one]
  rcases Nat.eq_zero_or_pos (t 0) with h | h
  · rw [h]; simp
  · rw [zero_pow h.ne', zero_div, if_neg]
    intro h'; have := congrArg (fun s : Fin 1 →₀ ℕ => s 0) h'; simp at this; omega

theorem exp1_neg (b : L) : expSeriesOneVar b * expSeriesOneVar (-b) = 1 := by
  rw [← exp1_add, add_neg_cancel, exp1_zero]

theorem twF_exp1 (lam : L) (m : L →+* L) (b : L) :
    twistedSeries lam m (expSeriesOneVar b) = expSeriesOneVar (lam * m b) := by
  refine MvPowerSeries.ext fun t => ?_
  rw [coeff_twF, finsupp_fin_one_eq_single₃ t, exp1_coeff, exp1_coeff, map_div₀, map_pow,
    map_natCast, mul_pow, Finsupp.single_eq_same]
  ring

theorem twistedSeries_one (lam : L) (m : L →+* L) :
    twistedSeries lam m (1 : MvPowerSeries (Fin 1) L) = 1 := by
  classical
  refine MvPowerSeries.ext fun t => ?_
  rw [coeff_twF, coeff_one]
  split_ifs with h
  · rw [h, m.map_one, mul_one]; simp
  · rw [m.map_zero, mul_zero]

theorem twF_C (lam : L) (m : L →+* L) (c : L) :
    twistedSeries lam m (MvPowerSeries.C c) = MvPowerSeries.C (m c) := by
  classical
  refine MvPowerSeries.ext fun t => ?_
  rw [coeff_twF, coeff_C, coeff_C]
  split_ifs with h
  · rw [h]; simp
  · rw [m.map_zero, mul_zero]

theorem twF_add (lam : L) (m : L →+* L) (f g : MvPowerSeries (Fin 1) L) :
    twistedSeries lam m (f + g) = twistedSeries lam m f + twistedSeries lam m g := by
  refine MvPowerSeries.ext fun t => ?_
  rw [map_add, coeff_twF, coeff_twF, coeff_twF, map_add, map_add, mul_add]

end

end AbsoluteGrothendieck.UniformSenBounds.Core

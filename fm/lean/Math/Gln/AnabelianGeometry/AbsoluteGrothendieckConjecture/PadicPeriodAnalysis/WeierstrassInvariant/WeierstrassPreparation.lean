import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.WeierstrassDegree

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter

noncomputable section

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

def IsDistinguishedPolynomial (P : MvPowerSeries (Fin 1) F) (N : ℕ) : Prop :=
  P ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) ∧ coeff (Finsupp.single 0 N) P = 1 ∧
    (∀ t : Fin 1 →₀ ℕ, N < t 0 → coeff t P = 0) ∧ ∀ t, ‖coeff t P‖ ≤ 1

def isWeierstrassPreparation (G P w : MvPowerSeries (Fin 1) F) (N : ℕ) : Prop :=
  IsDistinguishedPolynomial P N ∧ w ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) ∧ hasWeierstrassDegree w 0 ∧ G = P * w

def linearConstCoeffRatio (w : MvPowerSeries (Fin 1) F) : F :=
  coeff (Finsupp.single 0 1) w / coeff (0 : Fin 1 →₀ ℕ) w

open Classical in
def weierstrassUnitRatio (G : MvPowerSeries (Fin 1) F) : F :=
  if h : ∃ x : MvPowerSeries (Fin 1) F × MvPowerSeries (Fin 1) F × ℕ, isWeierstrassPreparation G x.1 x.2.1 x.2.2
  then linearConstCoeffRatio (Classical.choose h).2.1 else 0

theorem polyradiusGaussNorm_one_zero : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (0 : MvPowerSeries (Fin 1) F) = 0 :=
  (polyradiusGaussNorm_eq_zero_iff (fun _ => one_pos) (zero_mem (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))))).mpr rfl

theorem hasWeierstrassDegree_unique {f : MvPowerSeries (Fin 1) F} {n m : ℕ} (hn : hasWeierstrassDegree f n)
    (hm : hasWeierstrassDegree f m) : n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hn.2.2 (Finsupp.single 0 m) (by rw [Finsupp.single_eq_same]; exact h)
    rw [hm.2.1] at this; exact lt_irrefl _ this
  · have := hm.2.2 (Finsupp.single 0 n) (by rw [Finsupp.single_eq_same]; exact h)
    rw [hn.2.1] at this; exact lt_irrefl _ this

theorem dist_gauss {P : MvPowerSeries (Fin 1) F} {N : ℕ} (hP : IsDistinguishedPolynomial P N) :
    polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) P = 1 := by
  apply le_antisymm
  · exact polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => by rw [fin_one_prod_one_pow, mul_one]; exact hP.2.2.2 t
  · have := norm_coeff_le_polyradiusGaussNorm_one hP.1 (Finsupp.single 0 N)
    rwa [hP.2.1, norm_one] at this

theorem hasWeierstrassDegree_of_isDistinguishedSeries {P : MvPowerSeries (Fin 1) F} {N : ℕ} (hP : IsDistinguishedPolynomial P N) :
    hasWeierstrassDegree P N := by
  have hg := dist_gauss hP
  refine ⟨fun h0 => ?_, by rw [hP.2.1, norm_one, hg], fun t ht => ?_⟩
  · have := hP.2.1; rw [h0, map_zero] at this; exact zero_ne_one this
  · rw [hP.2.2.1 t ht, norm_zero, hg]; exact one_pos

theorem hasWeierstrassDegree_one : hasWeierstrassDegree (1 : MvPowerSeries (Fin 1) F) 0 := by
  have hg : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (1 : MvPowerSeries (Fin 1) F) = 1 := by
    have := polyradiusGaussNorm_C (fun _ : Fin 1 => (1 : ℝ)) (1 : F)
    rw [map_one, norm_one] at this; exact this
  refine ⟨one_ne_zero, ?_, fun t ht => ?_⟩
  · rw [Finsupp.single_zero, coeff_one, if_pos rfl, norm_one, hg]
  · rw [coeff_one, if_neg (fun h => by rw [h] at ht; simp at ht), norm_zero, hg]; exact one_pos

theorem isDistinguishedSeries_one : IsDistinguishedPolynomial (1 : MvPowerSeries (Fin 1) F) 0 := by
  refine ⟨one_mem _, ?_, fun t ht => ?_, fun t => ?_⟩
  · rw [Finsupp.single_zero, coeff_one, if_pos rfl]
  · rw [coeff_one, if_neg (fun h => by rw [h] at ht; simp at ht)]
  · rw [coeff_one]; split_ifs <;> simp

theorem coeff_single_one_mul_oneVar (f g : MvPowerSeries (Fin 1) F) :
    coeff (Finsupp.single 0 1) (f * g) =
      coeff 0 f * coeff (Finsupp.single 0 1) g + coeff (Finsupp.single 0 1) f * coeff 0 g := by
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

theorem coeff_zero_mul_oneVar (f g : MvPowerSeries (Fin 1) F) :
    coeff (0 : Fin 1 →₀ ℕ) (f * g) = coeff 0 f * coeff 0 g := by
  simp only [coeff_zero_eq_constantCoeff, map_mul]

theorem norm_coeff_zero_of_hasWeierstrassDegree_zero {w : MvPowerSeries (Fin 1) F} (hw : hasWeierstrassDegree w 0) :
    ‖coeff (0 : Fin 1 →₀ ℕ) w‖ = polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) w := by
  have := hw.2.1; rwa [Finsupp.single_zero] at this

theorem coeff_zero_ne_zero_of_hasWeierstrassDegree_zero {w : MvPowerSeries (Fin 1) F} (hw : w ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))
    (hw0 : hasWeierstrassDegree w 0) : coeff (0 : Fin 1 →₀ ℕ) w ≠ 0 := by
  intro h
  have := norm_coeff_zero_of_hasWeierstrassDegree_zero hw0
  rw [h, norm_zero] at this
  exact (ne_of_lt (polyradiusGaussNorm_pos (fun _ => one_pos) hw hw0.1)) this

theorem norm_linearConstCoeffRatio_le_one {w : MvPowerSeries (Fin 1) F} (hw : w ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))
    (hw0 : hasWeierstrassDegree w 0) : ‖linearConstCoeffRatio w‖ ≤ 1 := by
  rw [linearConstCoeffRatio, norm_div, norm_coeff_zero_of_hasWeierstrassDegree_zero hw0]
  exact div_le_one_of_le₀ (norm_coeff_le_polyradiusGaussNorm_one hw _) (polyradiusGaussNorm_nonneg _ _)

theorem linearConstCoeffRatio_mul {w₁ w₂ : MvPowerSeries (Fin 1) F}
    (h₁ : coeff (0 : Fin 1 →₀ ℕ) w₁ ≠ 0) (h₂ : coeff (0 : Fin 1 →₀ ℕ) w₂ ≠ 0) :
    linearConstCoeffRatio (w₁ * w₂) = linearConstCoeffRatio w₁ + linearConstCoeffRatio w₂ := by
  rw [linearConstCoeffRatio, linearConstCoeffRatio, linearConstCoeffRatio, coeff_single_one_mul_oneVar, coeff_zero_mul_oneVar]
  field_simp
  ring

theorem exists_isWeierstrassPreparation [CompleteSpace F] {G : MvPowerSeries (Fin 1) F}
    (hG : G ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) {N : ℕ} (hGN : hasWeierstrassDegree G N) :
    ∃ P w, isWeierstrassPreparation G P w N := by
  set sN : MvPowerSeries (Fin 1) F := monomial (Finsupp.single 0 N) 1 with hsN
  have hsNT : sN ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := isRestricted_monomial _ _ _
  obtain ⟨q, hq, r, hr, hrN, hdiv⟩ := tateAlgebra_weierstrass_division hG hGN hsNT
  have hcsN : ∀ t : Fin 1 →₀ ℕ, coeff t sN = if t = Finsupp.single 0 N then 1 else 0 := by
    intro t; rw [hsN, coeff_monomial]
  have hgsN : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) sN = 1 := by
    apply le_antisymm
    · refine polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => ?_
      rw [fin_one_prod_one_pow, mul_one, hcsN]; split_ifs <;> simp
    · have := norm_coeff_le_polyradiusGaussNorm_one hsNT (Finsupp.single 0 N)
      rwa [hcsN, if_pos rfl, norm_one] at this
  have hid := polyradiusGaussNorm_mul_add_eq_max hG hGN hq hr hrN
  rw [← hdiv, hgsN] at hid
  have hr1 : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) r ≤ 1 :=
    (le_max_right (α := ℝ) _ _).trans hid.ge
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 : coeff (Finsupp.single 0 N) sN = coeff (Finsupp.single 0 N) r := by
      rw [hdiv, h0, zero_mul, zero_add]
    rw [hcsN, if_pos rfl, hrN _ (by rw [Finsupp.single_eq_same])] at h1
    exact one_ne_zero h1
  obtain ⟨n, hn⟩ := hasWeierstrassDegree_exists hq hq0
  have hn0 : n = 0 := by
    by_contra hne
    have htop := (norm_coeff_mul_weierstrassDegree_add hq hG hn hGN).1
    have hc : coeff (Finsupp.single 0 (n + N)) sN = coeff (Finsupp.single 0 (n + N)) (q * G) := by
      rw [hdiv, map_add, hrN _ (by rw [Finsupp.single_eq_same]; omega), add_zero]
    have hz : coeff (Finsupp.single 0 (n + N)) sN = 0 := by
      rw [hcsN, if_neg]
      intro h
      have := congrArg (fun t : Fin 1 →₀ ℕ => t 0) h
      simp at this; omega
    rw [← hc, hz, norm_zero] at htop
    exact (ne_of_lt (mul_pos (polyradiusGaussNorm_pos (fun _ => one_pos) hq hq0)
      (polyradiusGaussNorm_pos (fun _ => one_pos) hG hGN.1))) htop
  subst hn0
  obtain ⟨a, ha, haq⟩ := exists_inverse_of_hasWeierstrassDegree_zero hq hn
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at haq; exact zero_ne_one haq
  obtain ⟨na, hna⟩ := hasWeierstrassDegree_exists ha ha0
  have hna0 : na = 0 := by
    have h1 := hasWeierstrassDegree_mul ha hq hna hn
    rw [haq, add_zero] at h1
    exact (hasWeierstrassDegree_unique h1 hasWeierstrassDegree_one)
  subst hna0
  refine ⟨sN - r, a, ⟨sub_mem hsNT hr, ?_, fun t ht => ?_, fun t => ?_⟩, ha, hna, ?_⟩
  · rw [map_sub, hcsN, if_pos rfl, hrN _ (by rw [Finsupp.single_eq_same]), sub_zero]
  · rw [map_sub, hcsN, if_neg (fun h => by rw [h, Finsupp.single_eq_same] at ht; omega),
      hrN t ht.le, sub_zero]
  · rw [map_sub, hcsN]
    split_ifs with h
    · rw [h, hrN _ (by rw [Finsupp.single_eq_same]), sub_zero, norm_one]
    · rw [zero_sub, norm_neg]; exact (norm_coeff_le_polyradiusGaussNorm_one hr t).trans hr1
  · have : sN - r = q * G := by rw [hdiv]; ring
    rw [this, mul_comm q G, mul_assoc, mul_comm q a, haq, mul_one]

theorem isWeierstrassPreparation_unique [CompleteSpace F] {G P w P' w' : MvPowerSeries (Fin 1) F} {N N' : ℕ}
    (h : isWeierstrassPreparation G P w N) (h' : isWeierstrassPreparation G P' w' N') : N = N' ∧ P = P' ∧ w = w' := by
  obtain ⟨hP, hw, hw0, hG⟩ := h
  obtain ⟨hP', hw', hw0', hG'⟩ := h'
  have hGT : G ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := by rw [hG]; exact mul_mem hP.1 hw
  have hwd := hasWeierstrassDegree_mul hP.1 hw (hasWeierstrassDegree_of_isDistinguishedSeries hP) hw0
  have hwd' := hasWeierstrassDegree_mul hP'.1 hw' (hasWeierstrassDegree_of_isDistinguishedSeries hP') hw0'
  rw [← hG, add_zero] at hwd
  rw [← hG', add_zero] at hwd'
  have hNN := hasWeierstrassDegree_unique hwd hwd'
  subst hNN
  obtain ⟨a', ha', haw'⟩ := exists_inverse_of_hasWeierstrassDegree_zero hw' hw0'
  set v := w * a' with hv
  have hPv : P * v = P' := by
    rw [hv, ← mul_assoc, ← hG, hG', mul_assoc, mul_comm w' a', haw', mul_one]
  have hvT : v - 1 ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := sub_mem (mul_mem hw ha') (one_mem _)
  have hdT : P - P' ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := sub_mem hP.1 hP'.1
  have hdN : ∀ t : Fin 1 →₀ ℕ, N ≤ t 0 → coeff t (P - P') = 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with h | h
    · rw [finsupp_fin_one_eq_single₃ t, ← h, map_sub, hP.2.1, hP'.2.1, sub_self]
    · rw [map_sub, hP.2.2.1 t h, hP'.2.2.1 t h, sub_self]
  have hid := polyradiusGaussNorm_mul_add_eq_max hP.1 (hasWeierstrassDegree_of_isDistinguishedSeries hP) hvT hdT hdN
  have hzero : (v - 1) * P + (P - P') = 0 := by rw [← hPv]; ring
  rw [hzero, polyradiusGaussNorm_one_zero, dist_gauss hP, mul_one] at hid
  have hv1 : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (v - 1) = 0 :=
    le_antisymm (by rw [hid]; exact le_max_left (α := ℝ) _ _) (polyradiusGaussNorm_nonneg _ _)
  have hv1' : v - 1 = 0 := (polyradiusGaussNorm_eq_zero_iff (fun _ => one_pos) hvT).mp hv1
  have hv' : v = 1 := sub_eq_zero.mp hv1'
  have hww : w = w' := by
    calc w = w * (a' * w') := by rw [haw', mul_one]
      _ = v * w' := by rw [hv, mul_assoc]
      _ = w' := by rw [hv', one_mul]
  subst hww
  refine ⟨rfl, ?_, rfl⟩
  have hw0' : w ≠ 0 := hw0.1
  rw [hG] at hG'
  exact mul_right_cancel₀ hw0' hG'

theorem weierstrassUnitRatio_eq_of_isWeierstrassPreparation [CompleteSpace F] {G P w : MvPowerSeries (Fin 1) F} {N : ℕ}
    (h : isWeierstrassPreparation G P w N) : weierstrassUnitRatio G = linearConstCoeffRatio w := by
  have hex : ∃ x : MvPowerSeries (Fin 1) F × MvPowerSeries (Fin 1) F × ℕ,
      isWeierstrassPreparation G x.1 x.2.1 x.2.2 := ⟨(P, w, N), h⟩
  rw [weierstrassUnitRatio, dif_pos hex]
  have := isWeierstrassPreparation_unique (Classical.choose_spec hex) h
  rw [this.2.2]

theorem norm_weierstrassUnitRatio_le_one [CompleteSpace F] {G : MvPowerSeries (Fin 1) F}
    (hG : G ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (hG0 : G ≠ 0) : ‖weierstrassUnitRatio G‖ ≤ 1 := by
  obtain ⟨N, hN⟩ := hasWeierstrassDegree_exists hG hG0
  obtain ⟨P, w, h⟩ := exists_isWeierstrassPreparation hG hN
  rw [weierstrassUnitRatio_eq_of_isWeierstrassPreparation h]; exact norm_linearConstCoeffRatio_le_one h.2.1 h.2.2.1

theorem isDistinguishedSeries_mul {P₁ P₂ : MvPowerSeries (Fin 1) F} {N₁ N₂ : ℕ} (h₁ : IsDistinguishedPolynomial P₁ N₁)
    (h₂ : IsDistinguishedPolynomial P₂ N₂) : IsDistinguishedPolynomial (P₁ * P₂) (N₁ + N₂) := by
  have hz : ∀ t : Fin 1 →₀ ℕ, N₁ + N₂ ≤ t 0 → ∀ x ∈ Finset.HasAntidiagonal.antidiagonal t,
      x ≠ (Finsupp.single 0 N₁, Finsupp.single 0 N₂) → coeff x.1 P₁ * coeff x.2 P₂ = 0 := by
    intro t ht x hx hne
    have hs := fin_one_add_eq_of_mem_antidiagonal t x hx
    by_cases h1 : N₁ < x.1 0
    · rw [h₁.2.2.1 _ h1, zero_mul]
    by_cases h2 : N₂ < x.2 0
    · rw [h₂.2.2.1 _ h2, mul_zero]
    exfalso; apply hne
    refine Prod.ext ?_ ?_
    · rw [finsupp_fin_one_eq_single₃ x.1]; congr 1; omega
    · rw [finsupp_fin_one_eq_single₃ x.2]; congr 1; omega
  refine ⟨mul_mem h₁.1 h₂.1, ?_, fun t ht => ?_, fun t => ?_⟩
  · rw [coeff_mul, Finset.sum_eq_single (Finsupp.single 0 N₁, Finsupp.single 0 N₂)
      (fun x hx hne => hz _ (by rw [Finsupp.single_eq_same]) x hx hne)
      (fun h => absurd (by rw [Finset.HasAntidiagonal.mem_antidiagonal, Finsupp.single_add]) h)]
    rw [h₁.2.1, h₂.2.1, mul_one]
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hne : x = (Finsupp.single 0 N₁, Finsupp.single 0 N₂)
    · exfalso
      have hs := fin_one_add_eq_of_mem_antidiagonal t x hx
      rw [hne] at hs; simp at hs; omega
    · exact hz t ht.le x hx hne
  · rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (h₁.2.2.2 _) (norm_nonneg _) (h₂.2.2.2 _)

theorem weierstrassUnitRatio_mul [CompleteSpace F] {G₁ G₂ : MvPowerSeries (Fin 1) F}
    (hG₁ : G₁ ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (hG₂ : G₂ ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))
    (h₁0 : G₁ ≠ 0) (h₂0 : G₂ ≠ 0) : weierstrassUnitRatio (G₁ * G₂) = weierstrassUnitRatio G₁ + weierstrassUnitRatio G₂ := by
  obtain ⟨N₁, hN₁⟩ := hasWeierstrassDegree_exists hG₁ h₁0
  obtain ⟨N₂, hN₂⟩ := hasWeierstrassDegree_exists hG₂ h₂0
  obtain ⟨P₁, w₁, h₁⟩ := exists_isWeierstrassPreparation hG₁ hN₁
  obtain ⟨P₂, w₂, h₂⟩ := exists_isWeierstrassPreparation hG₂ hN₂
  have h12 : isWeierstrassPreparation (G₁ * G₂) (P₁ * P₂) (w₁ * w₂) (N₁ + N₂) := by
    refine ⟨isDistinguishedSeries_mul h₁.1 h₂.1, mul_mem h₁.2.1 h₂.2.1, ?_, ?_⟩
    · have := hasWeierstrassDegree_mul h₁.2.1 h₂.2.1 h₁.2.2.1 h₂.2.2.1
      rwa [add_zero] at this
    · rw [h₁.2.2.2, h₂.2.2.2]; ring
  rw [weierstrassUnitRatio_eq_of_isWeierstrassPreparation h12, weierstrassUnitRatio_eq_of_isWeierstrassPreparation h₁, weierstrassUnitRatio_eq_of_isWeierstrassPreparation h₂]
  exact linearConstCoeffRatio_mul (coeff_zero_ne_zero_of_hasWeierstrassDegree_zero h₁.2.1 h₁.2.2.1) (coeff_zero_ne_zero_of_hasWeierstrassDegree_zero h₂.2.1 h₂.2.2.1)

theorem weierstrassUnitRatio_eq_of_hasWeierstrassDegree_zero [CompleteSpace F] {w : MvPowerSeries (Fin 1) F}
    (hw : w ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (hw0 : hasWeierstrassDegree w 0) :
    weierstrassUnitRatio w = linearConstCoeffRatio w :=
  weierstrassUnitRatio_eq_of_isWeierstrassPreparation ⟨isDistinguishedSeries_one, hw, hw0, by rw [one_mul]⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R

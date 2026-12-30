import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.Specialisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Collected

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
noncomputable section

section Gen
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem polydiscBound_specialize (hr : ∀ i, 0 ≤ r i) (a : Fin m → ℕ∞) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) : HasGaussNormLe r (sp a g) K := by
  have hc : ∀ I, ‖MvPowerSeries.coeff I (sp a g)‖ ≤ ‖MvPowerSeries.coeff I g‖ := fun I => by
    change ‖sp a g I‖ ≤ _
    unfold sp
    split_ifs <;> simp
  refine ⟨?_, fun I => (mul_le_mul_of_nonneg_right (hc I) (prod_pow_multiIndex_nonneg hr I)).trans (hg.2 I)⟩
  have h1 := hg.1
  unfold MvPowerSeries.IsRestricted at h1 ⊢
  simp only [finsupp_prod_pow_eq_prod] at h1 ⊢
  exact squeeze_zero (fun I => mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hr I))
    (fun I => mul_le_mul_of_nonneg_right (hc I) (prod_pow_multiIndex_nonneg hr I)) h1

theorem m1_gauss_le {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) : polyradiusGaussNorm r g ≤ K := by
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  exact ciSup_le fun I => by rw [finsupp_prod_pow_eq_prod]; exact hg.2 I

theorem m1_Le_gauss {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) : HasGaussNormLe r g (polyradiusGaussNorm r g) := by
  refine ⟨hg.1, fun I => ?_⟩
  rw [← finsupp_prod_pow_eq_prod]
  refine MvPowerSeries.le_gaussNorm (fun a : CC => ‖a‖) r g ⟨K, ?_⟩ I
  rintro _ ⟨J, rfl⟩
  simp only [finsupp_prod_pow_eq_prod]
  exact hg.2 J

theorem specialize_specialize (a : Fin m → ℕ∞) (g : PS m CC) : sp a (sp a g) = sp a g := by
  funext I
  conv_lhs => unfold sp
  split_ifs with hI
  · rfl
  · unfold sp; rw [if_neg hI]

theorem specialize_exp [CharZero CC] (a : Fin m → ℕ∞) (y : Fin (m + 1) → CC) :
    sp a (ex y : PS m CC) = ex fun i => specializationFactors a i * y i := by
  rw [specialize_eq_twist, twist_expSeries]; rfl

theorem specialisation_bracket_eq_bracket_zb [CharZero CC] (a : Fin m → ℕ∞) (x : Fin h → ℤ_[p]) :
    sp a (br β x : PS m CC) = br (zb a β) x := by
  rw [br, br, specialize_eq_twist, twist_expSeries, specializationFactors_mul_eq_zb]

theorem specialisation_zero_eq_self (g : PS m CC) : sp (0 : Fin m → ℕ∞) g = g := by
  funext I
  unfold sp
  rw [if_pos fun i hi => absurd hi (by simp)]
  rfl

theorem zb_zero_eq_self : zb (0 : Fin m → ℕ∞) β = β := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [zb]

variable [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

theorem m1_sep (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) {ι κ : Type} [DecidableEq κ] (s : Finset ι)
    (c : ι → Fin (m + 1) → Fin h → ℤ_[p]) (g : ι → PS m CC) (lab : ι → κ)
    (hg : ∀ a ∈ s, MvPowerSeries.IsRestricted r (g a))
    (hl : ∀ a ∈ s, ∀ b ∈ s, r 0 * ‖β 0 (c a 0 - c b 0)‖ < expConvergenceRadius p → lab a = lab b)
    (h0 : ∑ a ∈ s, ex (fun i => β i (c a i)) * g a = 0) (k : κ) :
    ∑ a ∈ s.filter (fun a => lab a = k), ex (fun i => β i (c a i)) * g a = 0 := by
  classical
  choose π hπ _ using S.rep
  let y : ι → Fin (m + 1) → CC := fun a i => β i (π i (c a i))
  let g' : ι → PS m CC := fun a => ex (fun i => β i (c a i - π i (c a i))) * g a
  have e : ∀ a, ex (fun i => β i (c a i)) * g a = ex (y a) * g' a := fun a => by
    simp only [y, g']
    rw [← mul_assoc, expSeries_mul_expSeries]
    congr 2
    funext i
    simp [thickLeaf_beta_sub (Set_add S)]
  simp only [e] at h0 ⊢
  have key := sum_filter_expSeries_mul_eq_zero (extendsPadicNorm_of_thickLeaf S) S.pos s y g' (fun a ha => MvPowerSeries.isRestricted.mul r
    (gaussLe_expSeries_one (extendsPadicNorm_of_thickLeaf S) (Set_nn S) fun i => (hπ i (c a i)).2).1 (hg a ha)) 0
    (fun a _ b _ hne => Set_sep S hG 0 (hπ 0 (c a 0)).1 (hπ 0 (c b 0)).1 fun e => hne (by simp only [y, e])) h0
  rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter fun a => lab a = k)
    (t := (s.filter fun a => lab a = k).image fun a => y a 0) (g := fun a => y a 0)
    (fun a ha => Finset.mem_image_of_mem _ ha)]
  refine Finset.sum_eq_zero fun v hv => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  rw [← key (y b 0)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter] at hb ⊢
  refine ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, (hl a x.1 b hb.1 ?_).trans hb.2⟩, x.2⟩⟩
  have e1 : β 0 (c a 0 - c b 0) = β 0 (c a 0 - π 0 (c a 0)) + -β 0 (c b 0 - π 0 (c b 0)) := by
    have := x.2
    simp only [y] at this
    simp only [thickLeaf_beta_sub (Set_add S), this]; ring
  rw [e1]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) (S.pos 0).le) ?_
  rw [norm_neg, mul_max_of_nonneg _ _ (S.pos 0).le]
  exact max_lt (hπ 0 _).2 (hπ 0 _).2
end Gen

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m)

theorem m1_add : ∀ i a b, Z.β i (a + b) = Z.β i a + Z.β i b := tangentForm_add Z.M Z.tan
theorem m1_sub (i : Fin (m + 1)) (a b : Fin Z.M.h → ℤ_[p]) : Z.β i (a - b) = Z.β i a - Z.β i b :=
  thickLeaf_beta_sub (m1_add Z) i a b
theorem beta_prime_pow_smul_level (i : Fin (m + 1)) (k : ℕ) (a : Fin Z.M.h → ℤ_[p]) :
    Z.β i ((p : ℤ_[p]) ^ k • a) = (p : Z.G.CC) ^ k * Z.β i a := by
  refine (tan_smul Z.M Z.tan i ((p : ℤ_[p]) ^ k) a).trans ?_
  simp
theorem sub_mem_powerDivisibleExponents {a b : Fin Z.M.h → ℤ_[p]} (ha : a ∈ PowerDivisibleExponents Z.j Z.β) (hb : b ∈ PowerDivisibleExponents Z.j Z.β) : a - b ∈ PowerDivisibleExponents Z.j Z.β := by
  obtain ⟨a', ha⟩ := ha
  obtain ⟨b', hb⟩ := hb
  exact ⟨a' - b', by rw [m1_sub, m1_sub, ha, hb, mul_sub]⟩
theorem prime_pow_smul_mem_powerDivisibleExponents (a : Fin Z.M.h → ℤ_[p]) : (p : ℤ_[p]) ^ Z.j • a ∈ PowerDivisibleExponents Z.j Z.β := ⟨a, beta_prime_pow_smul_level Z 0 _ a⟩
theorem class_index_eq_of_sub_mem_Aj {k k' : Fin Z.Nx} {a b : Fin Z.M.h → ℤ_[p]} (ha : a - Z.ξ k ∈ PowerDivisibleExponents Z.j Z.β)
    (hb : b - Z.ξ k' ∈ PowerDivisibleExponents Z.j Z.β) (hab : a - b ∈ PowerDivisibleExponents Z.j Z.β) : k = k' := by
  refine (Z.reps a).unique ha ?_
  have := add_mem_powerDivisibleExponents (m1_add Z) Z.j _ hab _ hb
  rwa [sub_add_sub_cancel] at this
theorem m1_set {r : Fin (m + 1) → ℝ} (hG : Gen Z.β r) : ∃ Ξ, thickLeafComponentSetting Z.G.io Z.β r Ξ :=
  Set_exists Z.tan.1 (fun i => (Z.tan.2.2 i).2.1) fun i => (hG i).1

theorem exists_radius_eq_scaled_base_radius (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) :
    ∃ k : ℕ, rd p Z.R Z.δ n a i = pr p k (rd p Z.R Z.δ 0 0) i := by
  refine Fin.cases ⟨n, ?_⟩ (fun i => ⟨n - (a i).toNat, ?_⟩) i
  · simp [rd, pr]
  · simp only [rd, pr, Fin.cons_succ, zpow_natCast]; simp; ring

theorem m1_gen (n : ℕ) (a : Fin m → ℕ∞) : Gen Z.β (rd p Z.R Z.δ n a) := fun i => by
  obtain ⟨k, hk⟩ := exists_radius_eq_scaled_base_radius Z n a i
  rw [hk]; exact Z.gen k i

theorem m1_gen_lev (n : ℕ) (a : Fin m → ℕ∞) : Gen (lev Z.j Z.β) (rd p Z.R Z.δ n a) := fun i => by
  refine ⟨(m1_gen Z n a i).1, (m1_gen Z n a i).2.1, ?_⟩
  refine Fin.cases (fun x => ?_) (fun i => (m1_gen Z n a i.succ).2.2) i
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have := (Z.gen ((n : ℤ) - Z.j) 0).2.2 x
  refine fun e => this (Eq.trans ?_ e)
  simp only [rd, pr, lev, Fin.cons_zero, norm_mul, norm_pow, Z.G.norm_p, zpow_sub₀ hp, zpow_natCast, inv_pow]
  field_simp

theorem m1_big (n : ℕ) (a : Fin m → ℕ∞) (x : Fin Z.M.h → ℤ_[p])
    (hx : rd p Z.R Z.δ n a 0 * ‖Z.β 0 x‖ < expConvergenceRadius p) : x ∈ PowerDivisibleExponents Z.j Z.β := by
  refine Z.big x (lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hx)
  have hR : 0 < Z.R := by simpa [rd] using (m1_gen Z 0 0 0).1
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Fact.out : p.Prime).pos
  simpa [rd] using le_mul_of_one_le_left hR.le (one_le_pow₀ hp (n := n))

theorem m1_uniq (n : ℕ) (a : Fin m → ℕ∞) {ι : Type} (T : Fin Z.Nx → Finset ι)
    (c : Fin Z.Nx → ι → Fin (m + 1) → Fin Z.M.h → ℤ_[p]) (g : Fin Z.Nx → ι → PS m Z.G.CC)
    (hg : ∀ k, ∀ t ∈ T k, MvPowerSeries.IsRestricted (rd p Z.R Z.δ n a) (g k t))
    (hc : ∀ k, ∀ t ∈ T k, c k t 0 - Z.ξ k ∈ PowerDivisibleExponents Z.j Z.β)
    (h0 : ∑ k, ∑ t ∈ T k, ex (fun i => Z.β i (c k t i)) * g k t = 0) (k : Fin Z.Nx) :
    ∑ t ∈ T k, ex (fun i => Z.β i (c k t i)) * g k t = 0 := by
  classical
  obtain ⟨Ξ, S⟩ := m1_set Z (m1_gen Z n a)
  have key := m1_sep S (m1_gen Z n a) (Finset.univ.sigma T) (fun x => c x.1 x.2) (fun x => g x.1 x.2)
    (fun x => x.1) (fun x hx => hg _ _ (Finset.mem_sigma.mp hx).2)
    (fun x hx y hy hxy => class_index_eq_of_sub_mem_Aj Z (hc _ _ (Finset.mem_sigma.mp hx).2) (hc _ _ (Finset.mem_sigma.mp hy).2)
      (m1_big Z n a _ hxy)) (by rw [Finset.sum_sigma]; exact h0) k
  rw [Finset.sum_filter, Finset.sum_sigma, Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)] at key
  simpa using key

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1

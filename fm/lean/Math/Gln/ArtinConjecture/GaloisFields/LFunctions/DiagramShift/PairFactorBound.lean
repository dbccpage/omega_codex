import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.CoupleDenominators
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.IdlePieceBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def mv (W : TowerWithFamilies B) (i : W.Fam) (M : Set B.Form) (κ : Kind B) (t x : ℝ) : KindPoint B := (κ, (pt W i M κ t).2 + x)

lemma mv_zero (M : Set B.Form) (κ : Kind B) (t : ℝ) : mv W i M κ t 0 = pt W i M κ t := by
  simp [mv, pt]

lemma X_one (h : W.Ax c) : 1 ≤ W.X i := one_le_pow₀ (by linarith [h.T1 i])

lemma up {T K K' C C' u : ℝ} (hT : 1 ≤ T) (hK : 0 ≤ K) (h1 : K ≤ K') (h2 : C ≤ C') (hu : u ≤ K * T ^ C) :
    u ≤ K' * T ^ C' :=
  hu.trans (mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hT h2) (by positivity) (hK.trans h1))

lemma near_re (he : Env W c i) {x : ℝ} (hx : 0 ≤ x) (hxy : x ≤ c.y) {a : Ptc B} (ha : Near W c i x a) :
    0 ≤ a.2.re ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ 11 / 10 * c.y ∧ x ≤ a.2.re ∧ a.2.re ≤ 2 * W.ι i + x ∧ |a.2.re| ≤ 1 := by
  obtain ⟨-, h1, h2, -⟩ := ha
  have := he.hi; have := he.hy; have := y_eq (c := c); have := theta_le (c := c); have := y_pos (c := c)
  refine ⟨?_, ?_, ?_, ?_, ?_, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

lemma mv_bdd (h : W.Ax c) (he : Env W c i) {M : Set B.Form} {κ : Kind B} (hk : IsAdmissibleKind W c i M κ) {t : ℝ}
    (ht : t ∈ rng W c i κ) {x : ℝ} (hx : 0 ≤ x) (hxy : x ≤ c.y) : Bdd W c i (mv W i M κ t x) := fun a ha =>
  ⟨(near_of_mem_mems_pt_add h he hk ht x a ha).1, (near_re he hx hxy (near_of_mem_mems_pt_add h he hk ht x a ha)).2.2.2.2.2⟩

lemma wt_le (h : W.Ax c) (hnu : MeanValueSeriesProperties.ComplexMeasureProperties) (hsym : A6.Symm) : ∃ K T₀, 1 ≤ K ∧ ∀ i, T₀ ≤ W.T i → Env W c i →
    ∀ M κ, IsAdmissibleKind W c i M κ → 0 < rho W κ → ∀ t ∈ rng W c i κ, ∀ x, 0 ≤ x → x ≤ c.y →
    ‖wt W c i (mv W i M κ t x)‖ ≤ K * W.T i ^ (2 * (c.C + 3 + 2 * c.C₁ * c.C) + 2 * CoupleDenominatorExponent c + 2) * W.X i ^ (-x) / rho W κ := by
  obtain ⟨Kω, T₁, hKω, hω⟩ := h.a5.ωbd 1 one_pos
  obtain ⟨Kd, hKd, hd⟩ := norm_DL_le_rpow_coupleDenominatorExponent h
  obtain ⟨Kr, hKr, hr⟩ := res_low h
  obtain ⟨T₂, hcl⟩ := couple_low h hsym
  set Q := max 1 (2 * Kω * max Kr 1)
  refine ⟨Q ^ 2 * Kd ^ 2, max T₁ T₂, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left _ _)) (one_le_pow₀ hKd),
    fun i hT he M κ hk hρ t ht x hx hxy => ?_⟩
  simp only [max_le_iff] at hT
  have hT1 : 1 ≤ W.T i := by linarith [he.hT]
  have hT0 : 0 < W.T i := by linarith
  have hC := h.A1.2.2.1
  have hC1 := h.A1.2.1
  have hiy := he.hy; have hy := y_pos (c := c); have hty := y_eq (c := c); have hth := theta_le (c := c)
  have hX := X_one (i := i) h
  set C₂ := c.C + 3 + 2 * c.C₁ * c.C with hC₂
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; nlinarith
  obtain ⟨-, -, hnu1, -⟩ := hnu B c W h i
  have one : ∀ a : Ptc B, Near W c i x a →
      ‖W.ω i a.1 a.2 * W.χ c i a.2‖ ≤ 2 * Kω * W.T i ^ (c.C + 3) * W.X i ^ (-x) / W.Res a.1 := by
    intro a ha
    obtain ⟨r0, r1, r2, r3, -⟩ := near_re he hx hxy ha
    obtain ⟨hp, -, -, him⟩ := ha
    have h1 := hω i hT.1 a.1 hp.1 (hp.2.trans (by linarith [H_one (i := i) h])) a.2 (by linarith [he.hi]) (by linarith) him
    have h2 := (hnu1 a.2 (by rw [abs_of_nonneg r0]; linarith)).1
    have hR := (hr i a.1 hp).1
    have hrk : (1 : ℝ) ≤ (B.rank a.1 : ℝ) := by exact_mod_cast (h.a4.rank a.1).1
    have e1 : W.T i ^ (c.C * a.2.re) ≤ W.T i ^ c.C :=
      Real.rpow_le_rpow_of_exponent_le hT1 (mul_le_of_le_one_right (by linarith) (by linarith))
    have e2 : W.X i ^ (-(B.rank a.1 : ℝ) * a.2.re) ≤ W.X i ^ (-x) :=
      Real.rpow_le_rpow_of_exponent_le hX (by nlinarith)
    have e3 : (a.2.re ^ 2)⁻¹ ≤ W.T i ^ 2 := by
      refine (inv_anti₀ (pow_pos he.hi 2) (pow_le_pow_left₀ he.hi.le r1 2)).trans ?_
      rw [TowerWithFamilies.ι, one_div, inv_pow, inv_inv]
      exact pow_le_pow_left₀ (by linarith [he.hL]) (by linarith [L_le (i := i) h]) 2
    rw [norm_mul]
    calc ‖W.ω i a.1 a.2‖ * ‖W.χ c i a.2‖
        ≤ (Kω * W.T i ^ (1 : ℝ) * W.T i ^ (c.C * a.2.re) * W.X i ^ (-(B.rank a.1 : ℝ) * a.2.re) / (W.Res a.1 * a.2.re ^ 2)) * 2 :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = 2 * Kω * W.T i * W.T i ^ (c.C * a.2.re) * W.X i ^ (-(B.rank a.1 : ℝ) * a.2.re) * (a.2.re ^ 2)⁻¹ / W.Res a.1 := by
          rw [Real.rpow_one]; field_simp
      _ ≤ 2 * Kω * W.T i * W.T i ^ c.C * W.X i ^ (-x) * W.T i ^ 2 / W.Res a.1 := by gcongr
      _ = _ := by
          rw [Real.rpow_add hT0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
  have one' : ∀ a : Ptc B, Near W c i x a → ‖W.ω i a.1 a.2 * W.χ c i a.2‖ ≤ Q * W.T i ^ C₂ * W.X i ^ (-x) := by
    intro a ha
    refine (one a ha).trans ?_
    rw [div_eq_mul_inv]
    have h3 := (hr i a.1 ha.1).2
    calc 2 * Kω * W.T i ^ (c.C + 3) * W.X i ^ (-x) * (W.Res a.1)⁻¹
        ≤ 2 * Kω * W.T i ^ (c.C + 3) * W.X i ^ (-x) * (max Kr 1 * W.T i ^ (2 * c.C₁ * c.C)) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = 2 * Kω * max Kr 1 * W.T i ^ C₂ * W.X i ^ (-x) := by rw [hC₂, Real.rpow_add hT0 (c.C + 3)]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have near := near_of_mem_mems_pt_add h he hk ht x
  clear_value C₂
  rcases κ with π | ⟨π, π', z⟩
  · have h1 := one _ (near _ (by simp [kindPointMembers]; rfl))
    refine h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hρ.le)
    refine up hT1 (by positivity) ?_ ?_ le_rfl
    · have e1 : 2 * Kω ≤ Q := (le_mul_of_one_le_right (by positivity) (le_max_right Kr 1)).trans (le_max_right _ _)
      have e2 : 1 ≤ Q := le_max_left _ _
      nlinarith [one_le_pow₀ (n := 2) hKd]
    · nlinarith [Cn_nonneg₂ h]
  · obtain ⟨hc, -⟩ := hk
    have hz := couple_re h hc
    simp only [rho] at hρ
    obtain ⟨h1, h2⟩ := hcl i hT.2 he π π' z hc (by linarith)
    simp only [kindPointMembers] at near
    have a1 := near (π, ((pt W i M (Sum.inr (π, π', z)) t).2 + x)) (by simp)
    have a2 := near (π', ((pt W i M (Sum.inr (π, π', z)) t).2 + x - z)) (by simp)
    have o1 := one' _ a1
    have o2 := one' _ a2
    obtain ⟨p0, p1, p2, -, -⟩ := near_re he hx hxy a1
    obtain ⟨q0, q1, q2, -, -⟩ := near_re he hx hxy a2
    obtain ⟨hp, -, -, pim⟩ := a1
    obtain ⟨hp', -, -, qim⟩ := a2
    simp only [mv, wt]
    set s := (pt W i M (Sum.inr (π, π', z)) t).2 + (x : ℂ)
    have hH := H_one (i := i) h
    have d1 := hd i he _ _ (pool_star h hp) hp' (-s - (s - z))
      (by rw [Complex.sub_re, Complex.neg_re, abs_of_nonpos (by linarith)]; linarith [he.hi])
      (by rw [Complex.sub_re, Complex.neg_re]; linarith)
      (by rw [Complex.sub_re, Complex.neg_re, abs_of_nonpos (by linarith)]; linarith)
      (by rw [abs_le] at pim qim ⊢; rw [Complex.sub_im, Complex.neg_im]; constructor <;> linarith)
    have d2 := hd i he _ _ hp (pool_star h hp') (s + (s - z))
      (by rw [Complex.add_re, abs_of_nonneg (by linarith)]; linarith [he.hi])
      (by rw [Complex.add_re]; linarith)
      (by rw [Complex.add_re, abs_of_nonneg (by linarith)]; linarith)
      (by rw [abs_le] at pim qim ⊢; rw [Complex.add_im]; constructor <;> linarith)
    have hx1 : W.X i ^ (-x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
    have hd' : W.DL π' π (-z) = W.DD π' π (-z) := by rw [TowerWithFamilies.DL, if_neg hc.1.symm]
    rw [hd', norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    calc _ ≤ (Q * W.T i ^ C₂ * W.X i ^ (-x)) * (Q * W.T i ^ C₂ * 1) *
          (Kd * W.T i ^ CoupleDenominatorExponent c) * (Kd * W.T i ^ CoupleDenominatorExponent c) * (W.T i / (-z.re)) * W.T i := by
          gcongr
          exact o2.trans (mul_le_mul_of_nonneg_left hx1 (by positivity))
      _ = _ := by
        simp only [rho]
        rw [show 2 * C₂ + 2 * CoupleDenominatorExponent c + 2 = C₂ + C₂ + CoupleDenominatorExponent c + CoupleDenominatorExponent c + 1 + 1 by ring, Real.rpow_add hT0, Real.rpow_add hT0,
          Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_one]
        ring

lemma norm_pairFactor_le_mul_rpow (h : W.Ax c) (hm : MeanValueSeriesProperties.Mono) (h61 : A6.ContourWeightEstimate) : ∃ K T₀, 1 ≤ K ∧ ∀ i, T₀ ≤ W.T i → Env W c i →
    ∀ M, Choice W c i M → ∀ κ κ₁, IsAdmissibleKind W c i M κ → IsAdmissibleKind W c i M κ₁ → ∀ t ∈ rng W c i κ, ∀ t₁ ∈ rng W c i κ₁,
    ∀ x x₁ : ℝ, 0 ≤ x → x ≤ c.y → 0 ≤ x₁ → x₁ ≤ c.y → ∀ γ : ℂ, (3 * c.y ≤ γ.re ∨ (γ = 0 ∧ x = x₁)) →
    ‖pfG W γ (mv W i M κ t x) (mv W i M κ₁ t₁ x₁)‖ ≤ K * W.T i ^ (8 * CoupleDenominatorExponent c + 16) := by
  obtain ⟨_, hw⟩ := h61 c
  obtain ⟨K₂, T₂, hK₂, h2⟩ := (hw B W h).2 1 one_pos
  obtain ⟨Kd, hKd, hd⟩ := norm_DL_le_rpow_coupleDenominatorExponent h
  refine ⟨max 1 (Kd ^ 8 * K₂ ^ 2), T₂, le_max_left _ _, fun i hT he M hM κ κ₁ hk hk₁ t ht t₁ ht₁ x x₁ hx hxy hx₁ hxy₁ γ hγ => ?_⟩
  have hT1 : 1 ≤ W.T i := by linarith [he.hT]
  have hT0 : 0 < W.T i := by linarith
  have hiy := he.hy; have hy := y_pos (c := c); have hty := y_eq (c := c); have hth := theta_le (c := c)
  have hi := he.hi
  have n1 := near_of_mem_mems_pt_add h he hk ht x
  have n2 := near_of_mem_mems_pt_add h he hk₁ ht₁ x₁
  rcases hγ with hγ | ⟨rfl, rfl⟩
  · refine up hT1 zero_le_one (le_max_left _ _) (show (16 : ℝ) ≤ 8 * CoupleDenominatorExponent c + 16 by linarith [Cn_nonneg₂ h]) ?_
    rw [one_mul]
    calc _ ≤ (W.T i ^ 4) ^ 4 := by
          refine norm_list_prod_prod_le_pow_four _ _ _ (length_mems_le_two _) (length_mems_le_two _) (one_le_pow₀ hT1) fun a ha b hb => ?_
          obtain ⟨a0, -, a2, -, -⟩ := near_re he hx hxy (n1 a ha)
          obtain ⟨b0, -, b2, -, -⟩ := near_re he hx₁ hxy₁ (n2 b hb)
          have pa := (n1 a ha).1
          have pb := (n2 b hb).1
          have u1 := (norm_DL_le_and_norm_inv_DL_le h hm he (pool_star h pa) pb (z := γ - a.2 - b.2) (by simp; linarith)).1
          have u2 := (norm_DL_le_and_norm_inv_DL_le h hm he pa (pool_star h pb) (z := γ + a.2 + b.2) (by simp; linarith)).1
          have u3 := (norm_DL_le_and_norm_inv_DL_le h hm he pa pb (z := γ + a.2 - b.2) (by simp; linarith)).2
          have u4 := (norm_DL_le_and_norm_inv_DL_le h hm he pb pa (z := γ + b.2 - a.2) (by simp; linarith)).2
          rw [TowerWithFamilies.pf, norm_mul, norm_mul, norm_mul]
          calc _ ≤ W.T i * W.T i * W.T i * W.T i := by gcongr
            _ = _ := by ring
      _ = _ := by rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  · refine up hT1 (by positivity) (le_max_right 1 _) (show 8 * CoupleDenominatorExponent c + 2 ≤ 8 * CoupleDenominatorExponent c + 16 by linarith) ?_
    have e : ∀ (ξ η : KindPoint B), pfG W 0 ξ η =
        ((kindPointMembers ξ).map fun a => ((kindPointMembers η).map fun b => W.DL (B.star a.1) b.1 (0 - a.2 - b.2)).prod).prod *
        ((kindPointMembers ξ).map fun a => ((kindPointMembers η).map fun b => W.DL a.1 (B.star b.1) (0 + a.2 + b.2)).prod).prod *
        (((kindPointMembers ξ).map fun a => ((kindPointMembers η).map fun b => W.DL a.1 b.1 (0 + a.2 - b.2)).prod).prod)⁻¹ *
        (((kindPointMembers η).map fun b => ((kindPointMembers ξ).map fun a => W.DL b.1 a.1 (0 + b.2 - a.2)).prod).prod)⁻¹ := by
      intro ξ η
      rw [lprod_swap (kindPointMembers η) (kindPointMembers ξ)]
      simp only [pfG, TowerWithFamilies.pf, List.prod_map_mul, lprod_inv]
    have num : ∀ (f : Ptc B → Ptc B → ℂ), (∀ a ∈ kindPointMembers (mv W i M κ t x), ∀ b ∈ kindPointMembers (mv W i M κ₁ t₁ x),
        ‖f a b‖ ≤ Kd * W.T i ^ CoupleDenominatorExponent c) → ‖((kindPointMembers (mv W i M κ t x)).map fun a => ((kindPointMembers (mv W i M κ₁ t₁ x)).map (f a)).prod).prod‖
          ≤ (Kd * W.T i ^ CoupleDenominatorExponent c) ^ 4 := fun f hf =>
      norm_list_prod_prod_le_pow_four _ _ _ (length_mems_le_two _) (length_mems_le_two _) (one_le_mul_of_one_le_of_one_le hKd (Real.one_le_rpow hT1 (Cn_nonneg₂ h))) hf
    have hH := H_one (i := i) h
    have N1 := num (fun a b => W.DL (B.star a.1) b.1 (0 - a.2 - b.2)) fun a ha b hb => by
      obtain ⟨a0, a1, a2, -, -⟩ := near_re he hx hxy (n1 a ha)
      obtain ⟨b0, b1, b2, -, -⟩ := near_re he hx₁ hxy₁ (n2 b hb)
      obtain ⟨pa, -, -, ia⟩ := n1 a ha
      obtain ⟨pb, -, -, ib⟩ := n2 b hb
      rw [abs_le] at ia ib
      refine hd i he _ _ (pool_star h pa) pb _ ?_ ?_ ?_ ?_
      · refine le_trans ?_ (neg_le_abs _); simp; linarith
      · simp; linarith
      · rw [abs_le]; simp; constructor <;> linarith
      · rw [abs_le]; simp; constructor <;> linarith
    have N2 := num (fun a b => W.DL a.1 (B.star b.1) (0 + a.2 + b.2)) fun a ha b hb => by
      obtain ⟨a0, a1, a2, -, -⟩ := near_re he hx hxy (n1 a ha)
      obtain ⟨b0, b1, b2, -, -⟩ := near_re he hx₁ hxy₁ (n2 b hb)
      obtain ⟨pa, -, -, ia⟩ := n1 a ha
      obtain ⟨pb, -, -, ib⟩ := n2 b hb
      rw [abs_le] at ia ib
      refine hd i he _ _ pa (pool_star h pb) _ ?_ ?_ ?_ ?_
      · refine le_trans ?_ (le_abs_self _); simp; linarith
      · simp; linarith
      · rw [abs_le]; simp; constructor <;> linarith
      · rw [abs_le]; simp; constructor <;> linarith
    have hstar : ∀ π, B.star (B.star π) = π := fun π => (h.a4.star π).1
    have den : ∀ (κ κ₁ : Kind B) (t t₁ : ℝ), IsAdmissibleKind W c i M κ → IsAdmissibleKind W c i M κ₁ → t ∈ rng W c i κ → t₁ ∈ rng W c i κ₁ →
        ‖(((kindPointMembers (mv W i M κ t x)).map fun a => ((kindPointMembers (mv W i M κ₁ t₁ x)).map fun b => W.DL a.1 b.1 (0 + a.2 - b.2)).prod).prod)⁻¹‖
          ≤ K₂ * W.T i ^ (1 : ℝ) := by
      intro κ κ₁ t t₁ hk hk₁ ht ht₁
      have := ((h2 i hT M hM (pt W i M κ t) ⟨hk, t, ht, rfl⟩).2 (pt W i M κ₁ t₁) ⟨hk₁, t₁, ht₁, rfl⟩).2.2
      simp only [mv, mems_pt_add_eq_map, List.map_map, Function.comp_def]
      simpa [ContinuedListDirichletProduct, hmL, List.map_map, Function.comp_def, hstar, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    rw [e, norm_mul, norm_mul, norm_mul]
    calc _ ≤ (Kd * W.T i ^ CoupleDenominatorExponent c) ^ 4 * (Kd * W.T i ^ CoupleDenominatorExponent c) ^ 4 * (K₂ * W.T i ^ (1 : ℝ)) * (K₂ * W.T i ^ (1 : ℝ)) := by
          gcongr
          · exact den κ κ₁ t t₁ hk hk₁ ht ht₁
          · exact den κ₁ κ t₁ t hk₁ hk ht₁ ht
      _ = _ := by
          rw [Real.rpow_add hT0, mul_comm (8 : ℝ), Real.rpow_mul hT0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, Real.rpow_one, Real.rpow_two]
          ring

end ArtinGaloisProofs.IdlePieceBound

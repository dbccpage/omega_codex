import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField Finset ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem c5_R (pt : DiscPointsLemma) : O.ForAllDiscData fun p _ _ T v D x _ _ => ∀ W s, O.DiscAuxiliaryCondition T v x W s → ∃ R : Subring T.KK, (∀ a, a ∈ DiscRegularFunctions₂ T x W ↔ a ∈ R) ∧ (∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, a ∈ R) ∧ (∀ d, ∀ a ∈ R, T.af d a ∈ R) ∧
    (∀ a ∈ R, D a / D s ∈ R) ∧ ∀ z, IsDiscPoint₂ T x W z → c3H v R z := by
  intro p _ Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  obtain ⟨p1, -, p2, p3⟩ := pt p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  obtain ⟨R, e⟩ : ∃ R : Subring T.KK, ∀ a, a ∈ DiscRegularFunctions₂ T x W ↔ a ∈ R := ⟨⨅ V ∈ {V | PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V}, V.toSubring, fun a => by simp [p2, Subring.mem_iInf]⟩
  refine ⟨R, e, fun a m => (e a).1 ⟨1, one_ne_zero, by rw [one_smul]; exact isIntegral_algebraMap (x := (⟨a, Subring.subset_closure m⟩ : Subring.closure _))⟩, fun d a m => ?_, by simpa only [e] using p1,
    fun z n => ⟨fun c => (e _).1 ((p2 _).2 fun V h => h.1.2 _ (isAlgebraic_algebraMap c)), n.1, fun a b => (n.2.1 _ ((e _).2 a) _ ((e _).2 b)).1, fun a b => (n.2.1 _ ((e _).2 a) _ ((e _).2 b)).2,
      fun a => (p3 z n).1 _ ((e _).2 a)⟩⟩
  obtain ⟨c, c0, i⟩ := (e a).2 m
  have l : Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W) ≤ (fx (Qb p) T.af ⊤).toSubring := Subring.closure_le.2 fun a m => (a1_lr co.1 m).1
  exact (e _).1 ⟨c, c0, fieldAction_smul T d c a ▸ i.map (AlgEquiv.ofRingEquiv (R := Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W)) (f := T.af d) fun y => (tower_mem_fixedField_top_iff T _).1 (l y.2) d).toAlgHom⟩
theorem c5_ax (mx : PoleRemovalLemma) (ky : KummerRootsExist₂) : O.ForAllDiscData fun p _ _ T v D x ζ H => ∀ W s, O.DiscAuxiliaryCondition T v x W s → ∀ (l : H →* Multiplicative ℤ_[p]), Continuous l → ∀ r > 0, ∃ a, IsFormApproximation T v D x ζ W s l a r := by
  intro p hp Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co l cl r r0
  obtain ⟨_, -, C, mx⟩ := mx p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (C / r) (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
  obtain ⟨y, km⟩ := (ky p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz n).1 l cl
  obtain ⟨a, ⟨a1, a2, a3, a4⟩, -⟩ := mx l n y cl km
  have := hp.out.pos
  exact ⟨a, a1, a2, a3, a4.mono fun m k y o => (k y o).trans ((div_lt_comm₀ r0 (by positivity)).1 h)⟩
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {a b : F} {r : ℝ}
include na
theorem c5_ad (h : v a ≤ r) (k : v b ≤ r) : v (a + b) ≤ r := (na a b).trans (max_le h k)
theorem val_sub_le_of_le (h : v a ≤ r) (k : v b ≤ r) : v (a - b) ≤ r := by rw [sub_eq_add_neg]; exact c5_ad na h (by rwa [v.map_neg])
theorem val_add_lt_of_lt (h : v a < r) (k : v b < r) : v (a + b) < r := (na a b).trans_lt (max_lt h k)
theorem c5_v1 {n : ℕ} (n0 : n ≠ 0) (h : v (a ^ n - b) ≤ 1) (o : v b ≤ 1) : v a ≤ 1 := by
  have := c5_ad na h o
  rwa [sub_add_cancel, map_pow, pow_le_one_iff_of_nonneg (v.nonneg _) n0] at this
omit na
theorem c5_w1 [Algebra (Qb p) F] (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {W} (P : IsSpecialFibrePoint₂ p v W) {n : ℕ} (n0 : n ≠ 0) (h : v (a ^ n - b) < 1) (o : W.valuation b = 1) {c : Qb p}
    (k : W.valuation (a - algebraMap _ _ c) < 1) : ‖c‖ = 1 := by
  have := W.valuation.map_eq_of_sub_lt (o ▸ a1_small P h)
  rw [o, map_pow, pow_eq_one_iff_left n0] at this
  rw [← vc, a1_unit P ((W.valuation.map_eq_of_sub_lt (by rwa [this, Valuation.map_sub_swap])).trans this)]
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) {O H : Subgroup Y.Q}
  {e : O →* Multiplicative ℤ_[p]} {ξ ξ₀ η : T.KK} {r : ℝ} (ky : ∀ m, ∃ y, Km T ζ e m y)
include na ky
theorem val_sub_lt_of_lead_of_lead (h : IsLeadApproximation T v D ζ e ξ r) (k : IsLeadApproximation T v D ζ e η r) : v (ξ - η) < r := by
  obtain ⟨m, h, k⟩ := (h.2.and k.2).exists
  obtain ⟨y, o⟩ := ky m
  convert val_add_lt_of_lt na ((v.map_sub _ _).trans_lt (h y o)) (k y o) using 2
  ring
theorem val_lead_twisted_class_sub_le (hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) (dc : ∀ d a, D (T.af d a) = T.af d (D a)) (iv : ∀ d a, v (T.af d a) = v a) {e₀ : H →* Multiplicative ℤ_[p]} (ky₀ : ∀ m, ∃ y, Km T ζ e₀ m y)
    [n : O.Normal] {l : ↥(H ⊓ O) →* Multiplicative ℤ_[p]} {t : Y.Q} {q : ℕ} (hl : ∀ d (d₀ : H) (d₁ d₂ : O), d₀.1 = d.1 → d₁.1 = d.1 → d₂.1 = t⁻¹ * d.1 * t → l d = e₀ d₀ * (e d₂ / e d₁) ^ q)
    (vq : v q ≤ r) (h₀ : IsLeadApproximation T v D ζ e₀ ξ₀ r) (h : IsLeadApproximation T v D ζ e ξ 1) (k : IsLeadApproximation T v D ζ l η r) : v (η - ξ₀ - q * (T.af t ξ - ξ)) ≤ r := by
  obtain ⟨m, h₀, h, k⟩ := (h₀.2.and (h.2.and k.2)).exists
  obtain ⟨y, o⟩ := ky m
  obtain ⟨w, o₀⟩ := ky₀ m
  let χ : Multiplicative ℤ_[p] →* Qb p := ⟨⟨fun a => ζ m ^ a.toAdd.appr m, by rw [pow_appr_eq_pow_of_toZModPow_eq (a := 0) (hz m).pow_eq_one (by simp), pow_zero]⟩, fun a b => xa_appr (hz m).pow_eq_one _ _⟩
  have y0 := o.1
  have w0 := o₀.1
  have t0 : T.af t y ≠ 0 := (map_ne_zero _).2 y0
  replace k := k (w * (T.af t y / y) ^ q) ⟨by simp [y0, w0], fun d => by
    have a : T.af d w = χ _ • w := o₀.2 ⟨d, d.2.1⟩
    have b : T.af d y = χ _ • y := o.2 ⟨d, d.2.2⟩
    have c : T.af (t⁻¹ * d * t) y = χ _ • y := o.2 ⟨_, n.conj_mem' _ d.2.2 t⟩
    replace c := congrArg (T.af t) c
    rw [fieldAction_smul, ← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply] at c
    change _ = χ _ • _
    rw [hl d ⟨d, d.2.1⟩ ⟨d, d.2.2⟩ ⟨_, n.conj_mem' _ d.2.2 t⟩ rfl rfl rfl]
    simp only [map_mul, map_pow, map_div₀, map_div χ, a, b, c, Algebra.smul_def]
    ring⟩
  have b := h y o
  have c : v (q * (T.af t (p ^ m * D y / y - ξ) - (p ^ m * D y / y - ξ))) ≤ r := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (val_sub_le_of_le na ((iv _ _).trans_le b.le) b.le)).trans vq
  convert val_sub_le_of_le na (c5_ad na (h₀ w o₀).le c) k.le using 2
  have : D ((T.af t y / y) ^ q) = q * (T.af t (D y) / T.af t y - D y / y) * (T.af t y / y) ^ q := by
    cases q with
    | zero => simp
    | succ q =>
      rw [D.leibniz_pow, D.leibniz_div, dc]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]
      field_simp
  simp only [map_sub, map_div₀, map_mul, map_pow, map_natCast, D.leibniz, smul_eq_mul, this]
  field_simp
  ring
end
theorem c5_s (pt : DiscPointsLemma) (c3 : C3) : ForAllCyclicDiscData fun p _ _ T v _ x ζ τ _ _ W s => ∀ j u, ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, IsLevelParameter T x ζ τ W j u → W.valuation a = W.valuation s → ∃ κ < (1 : ℝ), ∃ g : ℕ → Qb p,
    (∀ b, ∃ t : ℕ → Qb p, (∀ n, PadicElementCondition (t n) ∧ ‖t n ^ p ^ b - g n‖ ≤ κ) ∧ t 0 = 0 ∧ t 1 ≠ 0) ∧ ∀ z, IsPointOverUnramifiedPoint T v x W z → ‖z u ^ p ^ j - 1‖ ≤ max κ ‖z a‖ ∧
      ∀ M, ‖z a - ∑ n ∈ range M, g n * (z u ^ p ^ j - 1) ^ n‖ ≤ max (p : ℝ)⁻¹ (‖z u ^ p ^ j - 1‖ ^ M) := by
  intro p hp Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm j u a ma uk wa
  obtain ⟨R, eR, r1, -, -, r4⟩ := c5_R pt p Y T v D x h1 na vc h4 h5 ζ O gd iv hz W s co
  obtain ⟨c0, c3⟩ := c3 p Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm
  obtain ⟨-, -, -, c1, c2, c3⟩ := (c3 j uk.1).2 u uk
  obtain ⟨aL, aW⟩ := a1_lr co.1 ma
  have a0 : a ≠ 0 := by
    rintro rfl
    simp [show s = 0 by simpa using wa.symm] at wm
  obtain ⟨b, mb, hb⟩ := gd.2.2 W co.1 (s / a) (div_mem co.2.2.1 aL) (by rw [← W.valuation_le_one_iff, map_div₀, ← wa, div_self (by simpa using a0)])
  have k1 : v (s - b * a) < 1 := by
    rw [← div_mul_cancel₀ s a0, ← sub_mul, map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (co.1.1 a aW)).trans_lt hb
  obtain ⟨o, po, o1⟩ := (c1 1).1 (by simp)
  have k2 := po.1.2.2 s co.2.1 co.2.2.2.1
  obtain ⟨c, fd, ig, -, c3⟩ := c3 a ((eR a).2 (r1 a ma)) fun d _ => (tower_mem_fixedField_top_iff T a).1 aL d
  have cn : ∀ n, ‖c n‖ ≤ 1 := fun n => (ig.2 ⟨n, rfl⟩).trans (co.1.1 a aW)
  obtain ⟨κ, k3, ut⟩ := exists_uniform_teichmuller_pow_approx (adjoin ℚ_[p] (Set.range c))
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Qb p, ∀ n, g n = ∑ i ∈ range (p ^ j), (-1) ^ i * c (p ^ j * n + i) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ n, ‖g n‖ ≤ 1 := fun n => hg n ▸ IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by simpa using cn _
  have w1 : ∀ z, IsPointOverUnramifiedPoint T v x W z → ‖z u - 1‖ < 1 := fun z h => (c1 _).2 ⟨z, h, rfl⟩
  have u1 : ∀ z, IsPointOverUnramifiedPoint T v x W z → ‖z u‖ ≤ 1 := fun z h => by simpa using ultrametric_norm_add_le₃ (w1 z h).le norm_one.le
  have av : ∀ z, IsPointOverUnramifiedPoint T v x W z → ∀ M, ‖z a - ∑ n ∈ range M, g n * (z u ^ p ^ j - 1) ^ n‖ ≤ max (p : ℝ)⁻¹ (‖z u ^ p ^ j - 1‖ ^ M) := fun z h M => by
    have it : ∀ k : ℕ, ∃ y, IsPointOverUnramifiedPoint T v x W y ∧ y u = algebraMap _ ℂ_[p] (ζ j) ^ k * z u ∧ y a = z a := fun k => by
      induction k with
      | zero => exact ⟨z, h, by simp, rfl⟩
      | succ k i =>
        obtain ⟨y, i1, i2, i3⟩ := i
        refine ⟨_, ((c0 y i1.1).2 i1 T₀).2 t0, (congrArg y (uk.2.1.2 ⟨T₀, trivial⟩)).trans ?_, (congrArg y ((tower_mem_fixedField_top_iff T a).1 aL T₀)).trans i3⟩
        rw [pow_appr_eq_pow_of_toZModPow_eq (a := 1) (hz j).1.pow_eq_one (by simp [t1]), pow_one, Algebra.smul_def, (r4 y i1.1).mu ((r4 y i1.1).cm _) ((eR u).1 uk.2.2.1), i1.1.1, i2, pow_succ', mul_assoc]; rfl
    simpa [hg, PadicComplex.coe_eq] using invariant_series_eq_series_in_pow Y.odd ((hz j).1.map_of_injective (algebraMap _ ℂ_[p]).injective) (u1 z h) (c := fun n => c n) (fun n => (PadicComplex.norm_extends ..).trans_le (cn n))
      (fun k => let ⟨y, i1, i2, i3⟩ := it k; i2 ▸ i3 ▸ (c3 y i1).1) M
  have k4 : ‖(g 0 : ℂ_[p])‖ < 1 := by
    simpa using ultrametric_norm_sub_lt₄ (po.1.2.2 a ma (wa ▸ co.2.2.2.1)) ((av o po 1).trans_lt (by simp [o1, inv_prime_lt_one₄]))
  obtain ⟨ι, i0, i1, i2, i3, i4, i5⟩ : ∃ ι < (1 : ℝ), v (s - b * a) ≤ ι ∧ ‖o s‖ ≤ ι ∧ κ ≤ ι ∧ ‖(g 0 : ℂ_[p])‖ ≤ ι ∧ (p : ℝ)⁻¹ ≤ ι :=
    ⟨_, max_lt k1 (max_lt k2 (max_lt k3 (max_lt k4 (inv_prime_lt_one₄ (p := p))))), by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  have lo : ∀ z, IsPointOverUnramifiedPoint T v x W z → ‖z u ^ p ^ j - 1‖ ≤ max ι ‖z a‖ := fun z h => by
    have H := r4 z h.1
    have n := mul_mem (r1 b mb) (r1 a ma)
    have := ultrametric_norm_add_le₃ (((H.le (sub_mem (r1 s co.2.1) n)).trans i1).trans (le_max_left _ ‖z a‖)) ((norm_mul_le_right_of_norm_le_one ((H.le (r1 b mb)).trans (co.1.1 b (a1_lr co.1 mb).2))).trans (le_max_right _ _))
    rw [H.sub (r1 s co.2.1) n, H.mu (r1 b mb) (r1 a ma), sub_add_cancel] at this
    simpa only [(c2 z o h po).1, o1, one_pow] using norm_sub_le_of_norm_le_of_norm_le this (i2.trans (le_max_left _ _))
  have k5 : ¬ ‖g 1‖ < 1 := fun l => by
    obtain ⟨y, y1, y2⟩ := c5_y (p := p) i0 j
    obtain ⟨z, h, rfl⟩ := (c1 y).1 y1
    have y3 : ‖z u ^ p ^ j - 1‖ < 1 := by simpa using (norm_pow_sub_pow_le_norm_sub₇ (u1 z h) norm_one.le (p ^ j)).trans_lt y1
    have y4 := ((norm_nonneg _).trans i4).trans_lt y2
    have := ultrametric_norm_add_lt₇ ((av z h 2).trans_lt (max_lt (i5.trans_lt y2) (pow_lt_self_of_lt_one₀ y4 y3 one_lt_two))) (ultrametric_norm_add_lt₇ (i4.trans_lt y2) (show ‖(g 1 : ℂ_[p]) * (z u ^ p ^ j - 1)‖ < _ by
      rw [norm_mul, PadicComplex.norm_extends]; exact mul_lt_of_lt_one_left y4 l))
    exact (lo z h).not_gt (max_lt y2 (by simpa [sum_range_succ] using this))
  refine ⟨ι, i0, g, fun b => ?_, fun z h => ⟨lo z h, av z h⟩⟩
  choose t s1 s2 using fun n => ut (g n) (hg n ▸ sum_mem fun i _ => mul_mem (pow_mem (neg_mem (one_mem _)) _) (subset_adjoin _ _ ⟨_, rfl⟩)) (g1 n) b
  refine ⟨fun n => if n = 0 then 0 else t n, fun n => ?_, rfl, fun (e : t 1 = 0) => k5 (lt_of_le_of_lt (by simpa [e, hp.out.ne_zero] using s2 1) k3)⟩
  beta_reduce
  split_ifs with e
  · exact ⟨⟨1, one_ne_zero, by simp [hp.out.ne_zero]⟩, by simpa [e, hp.out.ne_zero] using PadicComplex.norm_extends p (g 0) ▸ i4⟩
  · exact ⟨s1 n, (s2 n).trans i3⟩
end ProPGrothendieck.CurveTowers.C

import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.CellwiseFlags
import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.DoubleTransposition

noncomputable section
namespace FiniteCoverTheory.Plane
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules MeasureTheory Set Real Probes Probes.Layers Cost.Exchange

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {w₁ : ℕ} (p : 0 < w₁)
include p

theorem nearBdl_tiled {ι : Type} [Fintype ι] {U : ι → Set Z} {A : ι → L.SubspaceFlag} {y : Z → L.SubspaceFlag} {ℓ R δ t : ℝ} (l : ℓ ∈ Icc 0 (1 / 2)) (pδ : 0 ≤ δ)
    (hy : CellIn (P.Sloped (1 / 2)) y) (c : IsPartition 1 .univ U) (a : ∀ i, ∀ z ∈ U i, y z = A i)
    (near : NearBoundedHeightSubbundle R (cork (P.K w₁ (strip 1 0 ℓ)) * δ) (P.onStrip w₁ 1 0 ℓ y t).1) : NearBoundedHeightSubbundle R (δ / w₁) (cellwiseSubspace P false w₁ U (A · t) (strip 1 0 ℓ)) := by
  have o := open_strip (Z := Z) zero_le_one 0 ℓ
  have m : mass (strip 1 0 ℓ : Z → ℝ) < 1 := by rw [mass_strip l.1]; linarith [l.2]
  have lt := m.trans_le (Nat.one_le_cast.2 p)
  rw [(P.fibred o lt).jetCorank_eq_mass_div₂, div_mul_eq_mul_div, val_eq_cellwiseSubspace (F := fun X => X) (τ := y) o lt (by linarith) hy.1
    (fun z t => (value_of_sloped (hy.2 z t)).base le_rfl) (fun _ _ => rfl) c a] at near
  exact near.mono le_rfl (by gcongr; exact mul_le_of_le_one_left pδ m.le)

theorem isTest_twisted : ∃ C : ℕ, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ ℓ ∈ Icc ε (1 / 2), ∀ R ≥ 1, ∀ y : Z → L.SubspaceFlag, CellIn (P.Sloped (1 / 2)) y →
    (∀ z, ‖y z‖ ≤ ε⁻¹) → NearBoundedHeightFlag R (ε ^ C) (P.onStrip w₁ 1 0 ℓ y) → ∀ ξ, ∀ h > 0, ∀ w : ℕ, R * ε⁻¹ ^ C * h ≤ w → ∀ τ : Z → L.SubspaceFlag,
      (∀ z t, τ z t = P.Γ w (P.c.tr (Z.real (log h)) (y (z⁻¹ * Z.real (ξ + ℓ)) t))) → P.IsTest w h ξ ℓ ε τ := by
  obtain ⟨C, pC, steps⟩ := exists_steps P
  obtain ⟨k, -, num⟩ := exists_numbers (C := 2 * C) (by linarith)
  refine ⟨w₁ + k, fun ε hε ℓ l R lR y hy norm ⟨y', dy, hy'⟩ ξ h ph w big τ e => ?_⟩
  obtain ⟨n, N, η, pn, pN, pη, eℓ, lη, sum, price, nη, -, uη⟩ := num ε hε ℓ l
  obtain ⟨pε, uε⟩ := hε
  have pℓ := pε.trans_le l.1
  have big : w₁ * R * h ≤ η ^ 2 * w := calc
    _ = w₁ * ε ^ w₁ * ε ^ k * (R * ε⁻¹ ^ (w₁ + k) * h) := by rw [inv_pow, pow_add]; field_simp
    _ ≤ 2 ^ w₁ * (1 / 2) ^ w₁ * η ^ 2 * w := by
      gcongr ?_ * ?_ ^ _ * ?_ * ?_
      exacts [mod_cast w₁.lt_two_pow_self.le, lη.trans (pow_le_pow_of_le_one pη.le (by linarith) (by omega))]
    _ = _ := by simp
  have hw := (le_mul_of_one_le_left ph.le (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 p) lR)).trans big
  obtain ⟨Good, bot, sup, bound, ex⟩ := steps ξ pN pη eℓ l.2 ph hw
  have hw : h ≤ w := hw.trans (mul_le_of_le_one_left w.cast_nonneg (pow_le_one₀ pη.le (by linarith)))
  have pw := ph.trans_le hw
  have o := open_strip (Z := Z) ph.le ξ ℓ
  have μ := mass_strip (Z := Z) (h := h) (ξ := ξ) pℓ.le
  have m : mass (strip h ξ ℓ : Z → ℝ) + h * (1 / 2) ≤ w := by linarith [mul_le_mul_of_nonneg_left l.2 ph.le]
  have co := (P.fibred (w := w) o (by linarith)).jetCorank_eq_mass_div₂
  rw [μ] at co
  have st := hy.1.inv.mul_left (Z.real (-(ξ + ℓ)))
  simp only [mul_inv_rev, Z.real_neg, inv_inv] at st
  have val z t := value_of_sloped (hy.2 z t)
  obtain ⟨ι, _, U, pt, c, a⟩ := exists_tiling hy.1
  obtain ⟨τ', d, good⟩ := exists_flag (δ := η ^ 5) (η := 2 * C * η) (P.onStrip w h ξ ℓ τ) (by rw [co]; positivity) pn
    ⟨y', dy.trans ((pow_le_pow_of_le_one pε.le (by linarith) le_add_self).trans (lη.trans ((le_div_iff₀ (by positivity)).2
      (by linarith [mul_le_mul_of_nonneg_left nη (pow_pos pη 5).le])))), hy'⟩ Good bot sup fun t near => by
      obtain ⟨X, g, d⟩ := ex c (fun i => val (pt i) t) p lR big (P.nearBdl_tiled p ⟨pℓ.le, l.2⟩ (by positivity) hy c a near)
      refine ⟨X, g, ?_⟩
      rw [val_eq_cellwiseSubspace (F := moved P false (log h)) o (by linarith) m st (fun z t => (val _ t).turned ph false) e
        (part_preimage c (continuous_mirror (ξ + ℓ)) (preserving_mirror _)) fun i z => a i _, co, div_mul_eq_mul_div, le_div_iff₀' pw, dist_comm]
      exact d.trans (by linarith [(by positivity : 0 ≤ C * η * (h * ℓ))])
  refine ⟨τ', d.trans (le_trans ?_ sum), fun t => ?_⟩
  · gcongr (2 * ?_ ^ 2 + 2) / _ + _
    exacts [sqrt_nonneg _, Cost.Exchange.norm_le (F := moved P false (log h)) o (by linarith) m st (fun z t => (val _ t).turned ph false) e
      (by rw [μ]; positivity) (fun z t => (val _ t).base le_rfl) (fun _ => rk_moved) fun _ => norm _]
  have ν := comass_nonneg o.profile
  have r := sub_nonneg.2 (Jets.rk_le_one (τ' t))
  obtain e | ⟨j, uj, g⟩ := good t
  · exact ⟨e ▸ Bdl.top, le_trans (b := 0) (by rw [e]; exact Degrees.ht_top.le) (by positivity)⟩
  obtain ⟨bd, -, le⟩ := bound _ _ g
  have ck : w * cork (τ' t).1 = (1 - rk (τ' t)) * (h * ℓ) := by
    rw [show cork (τ' t).1 = cork (P.K w (strip h ξ ℓ)) * (1 - rk (τ' t)) by rw [mul_sub, Jets.corank_mul_rank]; simp [cork], co]; field_simp
  refine ⟨bd, le.trans ?_⟩
  rw [ck]
  calc
    _ = exp (ξ + ℓ) * (h * ℓ) * (1 - rk (τ' t) + j * (C * η)) := by ring
    _ ≤ comass (strip h ξ ℓ : Z → ℝ) * (1 + ℓ) * (1 - rk (τ' t) + ε / 2) := by
      gcongr ?_ * (_ + ?_)
      · rw [comass_strip pℓ.le, exp_add]; linarith [mul_le_mul_of_nonneg_left (add_one_le_exp ℓ) (by positivity : 0 ≤ exp ξ * h)]
      · linarith [mul_le_mul_of_nonneg_right uj (by positivity : 0 ≤ C * η)]
    _ ≤ _ := by rw [mul_assoc]; gcongr; linarith [mul_nonneg pℓ.le (rk_nonneg (τ' t)), mul_le_mul_of_nonneg_left l.2 pε.le]

theorem thick_twisted : ∃ C : ℕ, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ ℓ ∈ Icc ε (1 / 2), ∀ R ≥ 1, ∀ y : Z → L.SubspaceFlag, CellIn (P.Sloped (1 / 2)) y →
    (∀ z, ‖y z‖ ≤ ε⁻¹) → NearBoundedHeightFlag R (ε ^ C) (P.onStrip w₁ 1 0 ℓ y) → ∀ ξ, ∀ h > 0, ∀ w : ℕ, h * ℓ < w → ∀ m : Z → L.SubspaceFlag,
      (∀ z t, m z t = P.c.tr (Z.real (ξ + ℓ + log h)) (y (z * Z.real (-ξ)) t)) →
        NearBoundedHeightFlag (R * ε⁻¹ ^ C * h * exp ξ) ε (P.onStrip w h ξ ℓ m) := by
  obtain ⟨j, twice⟩ := twice P
  obtain ⟨k, -, num⟩ := exists_numbers le_rfl
  obtain ⟨B, pB, energy⟩ := exists_energy P
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (3 * (12 * w₁ + (1 + B))) one_lt_two
  refine ⟨i + k * (j + 3), fun ε hε ℓ l R lR y hy norm ⟨y', dy, hy'⟩ ξ h ph w lt τ e => ?_⟩
  obtain ⟨n, _, η, pn, -, pη, -, lη, sum, -, nη, -, uη⟩ := num ε hε ℓ l
  obtain ⟨pε, uε⟩ := hε
  have pℓ := pε.trans_le l.1
  have pw := (mul_pos ph pℓ).trans lt
  have η1 : η ≤ 1 := by linarith
  have lη := lη.trans (pow_le_of_le_one pη.le η1 (by omega))
  have Q := (one_le_inv₀ pη).2 η1
  have o := open_strip (Z := Z) ph.le ξ ℓ
  have μ := mass_strip (Z := Z) (h := h) (ξ := ξ) pℓ.le
  have m := μ.trans_lt lt
  have co := (P.fibred o m).jetCorank_eq_mass_div₂
  rw [μ] at co
  have st := hy.1.mul_right (Z.real (-ξ))
  have val z t := value_of_sloped (hy.2 z t)
  have val' z t := ((val z t).base le_rfl).moved (ξ + ℓ + log h)
  have kernel : ht (P.K w (strip h ξ ℓ)) ≤ (1 + B) * 1 * η⁻¹ ^ 1 * (h * exp ξ) := by
    have k := ht_sup_K (fin_strip P ph.le ξ ℓ) m Bdl.bot
    have c := comass_strip_le (Z := Z) (ξ := ξ) ph.le pℓ.le
    have a : h ≤ η⁻¹ * w := by rw [le_inv_mul_iff₀ pη]; nlinarith [l.1]
    have b : exp ℓ * ℓ ≤ η⁻¹ := by nlinarith [exp_le_two_mul pℓ.le l.2, l.2]
    have e : P.E (strip h ξ ℓ) / w ≤ h * (B * exp ξ) * η⁻¹ := (div_le_iff₀ pw).2 (by
      linarith [energy h ph.le ξ ℓ ⟨pℓ.le, l.2⟩, mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ h * (B * exp ξ))])
    rw [bot_sup_eq, jetCorank_unit_eq_one_sub_rk, ht_bot, rk_bot] at k; rw [exp_add] at c
    linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ h * exp ξ)]
  obtain ⟨ι, _, U, pt, c, a⟩ := exists_tiling hy.1
  obtain ⟨τ', d, good⟩ := exists_flag (δ := η ^ j) (η := 1 * η) (P.onStrip w h ξ ℓ τ) (by rw [co]; positivity) pn
    ⟨y', dy.trans ((le_div_iff₀ (by positivity)).2 (calc
      _ = ε ^ i * (ε ^ k) ^ j * (ε ^ k) ^ 2 * (n * ε ^ k) := by ring
      _ ≤ 1 ^ i * η ^ j * 1 ^ 2 * (n * η) := by gcongr <;> linarith
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left nη (pow_pos pη j).le)), hy'⟩
    (fun m X => Bdl X ∧ ht X ≤ m * ((12 * w₁ + (1 + B)) * R * η⁻¹ ^ (j + 1) * (h * exp ξ)))
    ⟨P.isBundle_K w (fin_strip P ph.le ξ ℓ), kernel.trans (by
      rw [Nat.cast_one, one_mul]; gcongr ?_ * ?_ * ?_ * _
      exacts [le_add_of_nonneg_left (by positivity), pow_le_pow_right₀ Q (by omega)])⟩
    (fun _ _ _ _ x y => ⟨Bdl.sup x.1 y.1, by push_cast; linarith [ht_sup_le x.1 y.1, x.2, y.2]⟩) fun t near => by
      obtain ⟨X, bd, hX, d⟩ := twice η ⟨pη, uη.trans uε⟩ ℓ ⟨uη.trans l.1, l.2⟩ c (fun i => val (pt i) t) p lR ph lt
        (P.nearBdl_tiled p ⟨pℓ.le, l.2⟩ (by positivity) hy c a near) ξ
      refine ⟨X, ⟨bd, hX.trans ?_⟩, ?_⟩
      · rw [Nat.cast_one, one_mul, div_eq_mul_inv, ← inv_pow]; gcongr ?_ * _ * ?_ * _
        exacts [by linarith, pow_le_pow_right₀ Q (by omega)]
      rw [val_eq_cellwiseSubspace (F := moved P false (ξ + ℓ + log h)) o m (by linarith) st (fun z => val' _) e
        (part_preimage c (continuous_mul_const (Z.real (-ξ))) (measurePreserving_mul_right _ _)) fun i z => a i _, co]
      exact d.trans_eq (by ring)
  refine ⟨τ', d.trans (le_trans ?_ sum), fun t => ?_⟩
  · gcongr (2 * ?_ ^ 2 + 2) / _ + _
    exacts [sqrt_nonneg _, Cost.Exchange.norm_le (F := moved P false (ξ + ℓ + log h)) o m (by linarith) st (fun z => val' _) e
      (by rw [μ]; positivity) (fun z t => (val _ t).base le_rfl) (fun _ => rk_moved) fun _ => norm _]
  obtain e | ⟨r, ur, bd, le⟩ := good t
  · exact ⟨e ▸ Bdl.top, le_trans (b := 0) (by rw [e]; exact Degrees.ht_top.le) (by positivity)⟩
  have : n ≤ η⁻¹ := by rwa [← one_div, le_div_iff₀ pη]
  refine ⟨bd, le.trans ?_⟩
  calc
    _ ≤ 3 * η⁻¹ ^ 2 * ((12 * w₁ + (1 + B)) * R * η⁻¹ ^ (j + 1) * (h * exp ξ)) := by gcongr; exact ur.trans (by gcongr)
    _ = R * (3 * (12 * w₁ + (1 + B)) * η⁻¹ ^ (j + 3)) * h * exp ξ := by ring
    _ ≤ _ := by
      rw [pow_add ε⁻¹, pow_mul]; gcongr _ * (?_ * ?_ ^ _) * _ * _
      exacts [hi.le.trans (pow_le_pow_left₀ zero_le_two ((le_inv_comm₀ two_pos pε).2 (by linarith)) i),
        (inv_anti₀ (pow_pos pε k) lη).trans_eq (inv_pow ε k).symm]

theorem isTest_transpose : ∃ C : ℕ, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ ℓ ∈ Icc ε (1 / 2), ∀ R ≥ 1, ∀ (ξ) (y : Z → L.SubspaceFlag), CellIn P.ConstW y → (∀ z, ‖y z‖ ≤ ε⁻¹) →
    NearBoundedHeightFlag R (ε ^ C) (P.onStrip w₁ 1 0 ℓ fun z => y (z⁻¹ * Z.real (ξ + ℓ))) → ∀ h > 0, ∀ w : ℕ, R * ε⁻¹ ^ C * h ≤ w →
      P.IsTest w h ξ ℓ ε y := (P.isTest_twisted p).imp fun C k ε hε ℓ l R lR ξ y hy norm near h ph w big =>
  k ε hε ℓ l R lR _ ⟨(hy.1.mul_right _).inv, fun _ t => sloped_of_const (hy.2 _ t) (by norm_num)⟩ (fun _ => norm _) near ξ h ph w big y fun z t => by
    rw [show (z⁻¹ * Z.real (ξ + ℓ))⁻¹ * Z.real (ξ + ℓ) = z by simp [← Z.real_comm _ z⁻¹], P.c.tr_const (hy.2 z t).1, P.Γ_const w (hy.2 z t).1 (hy.2 z t).2]

theorem nearBoundedHeightFlag_thick : ∃ C : ℕ, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ ℓ ∈ Icc ε (1 / 2), ∀ R ≥ 1, ∀ (ξ) (y : Z → L.SubspaceFlag), CellIn P.ConstW y → (∀ z, ‖y z‖ ≤ ε⁻¹) →
    NearBoundedHeightFlag R (ε ^ C) (P.onStrip w₁ 1 0 ℓ fun z => y (z * Z.real ξ)) → ∀ h > 0, ∀ w : ℕ, h * ℓ < w →
      NearBoundedHeightFlag (R * ε⁻¹ ^ C * h * exp ξ) ε (P.onStrip w h ξ ℓ y) := (P.thick_twisted p).imp fun C k ε hε ℓ l R lR ξ y hy norm near h ph w big =>
  k ε hε ℓ l R lR _ ⟨hy.1.mul_right _, fun _ t => sloped_of_const (hy.2 _ t) (by norm_num)⟩ (fun _ => norm _) near ξ h ph w big y fun z t => by
    rw [Z.real_neg, inv_mul_cancel_right, P.c.tr_const (hy.2 z t).1]

end FiniteCoverTheory.Plane

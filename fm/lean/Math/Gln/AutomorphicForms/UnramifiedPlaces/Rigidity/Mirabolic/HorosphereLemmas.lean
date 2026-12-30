import Mathlib

open Filter Topology Matrix MeasureTheory
open scoped Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Horo
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def oneAddRow {R : Type} [CommRing R] (i : ι) (w : ι → R) (c : Rˣ) (h : 1 + w i = c) : GL ι R :=
  have e : vecMulVec (Pi.single i 1) w * vecMulVec (Pi.single i 1) (-(c⁻¹).val • w) =
      -(vecMulVec (Pi.single i (1 : R)) w + vecMulVec (Pi.single i 1) (-(c⁻¹).val • w)) := by
    rw [vecMulVec_mul_vecMulVec]
    ext a b
    have : (c⁻¹).val * (1 + w i) = 1 := by rw [h]; simp
    simp only [vecMulVec_apply, dotProduct_single, mul_one, Pi.smul_apply, smul_eq_mul, Matrix.neg_apply, Matrix.add_apply]
    linear_combination (-(Pi.single i (1 : R) : ι → R) a * w b) * this
  have e' : (1 + vecMulVec (Pi.single i (1 : R)) w) * (1 + vecMulVec (Pi.single i 1) (-(c⁻¹).val • w)) = 1 := by
    rw [add_mul, mul_add, mul_add, e]; simp
  ⟨1 + vecMulVec (Pi.single i 1) w, 1 + vecMulVec (Pi.single i 1) (-(c⁻¹).val • w), e', mul_eq_one_comm.1 e'⟩

section
variable {R : Type} [CommRing R] (i : ι) (w : ι → R) (c : Rˣ) (h : 1 + w i = c)
theorem oneAddRow_val (a b : ι) : (oneAddRow i w c h).val a b = (if a = b then 1 else 0) + if a = i then w b else 0 := by
  simp [oneAddRow, vecMulVec_apply, one_apply, Pi.single_apply]
theorem oneAddRow_inv (a b : ι) : (oneAddRow i w c h).inv a b = (if a = b then 1 else 0) + if a = i then -(c⁻¹).val * w b else 0 := by
  simp [oneAddRow, vecMulVec_apply, one_apply, Pi.single_apply]
  split_ifs <;> simp
theorem oneAddRow_sub_one (a b : ι) : ((oneAddRow i w c h).val - 1) a b = if a = i then w b else 0 := by
  simp [oneAddRow_val, one_apply]
theorem oneAddRow_row : (oneAddRow i w c h).val i = Pi.single i 1 + w := by
  funext b; simp [oneAddRow_val, Pi.single_apply, eq_comm]
theorem det_oneAddRow : (oneAddRow i w c h).val.det = c := by
  change (1 + vecMulVec (Pi.single i 1) w).det = _
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_single, mul_one, h]
end

theorem norm_le {R : Type} [SeminormedAddCommGroup R] (A : Matrix ι ι R) (μ : ℝ) (h0 : 0 ≤ μ) (h : ∀ a b, ‖A a b‖ ≤ μ) :
    ‖A‖ ≤ Fintype.card ι * μ := by
  lift μ to NNReal using h0
  have : ‖A‖₊ ≤ Fintype.card ι * μ := by
    rw [linfty_opNNNorm_def]
    refine Finset.sup_le fun a _ => (Finset.sum_le_card_nsmul _ _ μ fun b _ => h a b).trans ?_
    simp
  exact_mod_cast this

theorem row_inf {R : Type} [NormedCommRing R] [CompleteSpace R] {o l : ι} (hne : l ≠ o) (w : ι → R) {ε : ℝ} (hw : ‖w‖ ≤ ε) (hε : ε ≤ 1 / 2) :
    ∃ a b : GL ι R, (a * b).val.det = 1 ∧ (a * b).val l = Pi.single l 1 + w ∧ ‖a.val - 1‖ + ‖b.val - 1‖ ≤ 3 * Fintype.card ι * ε := by
  have h0 : 0 ≤ ε := (norm_nonneg _).trans hw
  have hl : ‖-w l‖ ≤ ε := by rw [norm_neg]; exact (norm_le_pi_norm w l).trans hw
  obtain ⟨c, hc⟩ : IsUnit (1 - -w l) := isUnit_one_sub_of_norm_lt_one (by linarith)
  have hc' : 1 + w l = c := by rw [hc]; ring
  have h1 : ‖(c⁻¹).val - 1‖ ≤ 2 * ε := by
    have e : (c⁻¹).val - 1 = ((c⁻¹).val - 1) * -w l + -w l := by
      have : (c⁻¹).val * (1 + w l) = 1 := by rw [hc']; simp
      linear_combination this
    have : ‖(c⁻¹).val - 1‖ ≤ ‖(c⁻¹).val - 1‖ * ‖-w l‖ + ‖-w l‖ := by
      conv_lhs => rw [e]
      exact (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    nlinarith [norm_nonneg ((c⁻¹).val - 1)]
  refine ⟨oneAddRow o (Pi.single o ((c⁻¹).val - 1)) c⁻¹ (by simp), oneAddRow l w c hc', ?_, ?_, ?_⟩
  · rw [Units.val_mul, det_mul, det_oneAddRow, det_oneAddRow]; simp
  · rw [← oneAddRow_row l w c hc']
    funext j
    simp [mul_apply, oneAddRow_val o, hne]
  · have a1 := norm_le ((oneAddRow o (Pi.single o ((c⁻¹).val - 1)) c⁻¹ (by simp)).val - 1) (2 * ε) (by linarith) fun a b => by
      rw [oneAddRow_sub_one, Pi.single_apply]; split_ifs <;> simp [h1, h0]
    have a2 := norm_le ((oneAddRow l w c hc').val - 1) ε h0 fun a b => by
      rw [oneAddRow_sub_one]; split_ifs
      · exact (norm_le_pi_norm w b).trans hw
      · simpa
    linarith

section
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem sub_le {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
theorem add_le {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
theorem eq_one {x : K} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have : x = 1 + (x - 1) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hx.ne'), norm_one, max_eq_left hx.le]
theorem single_le (i j : ι) : ‖(Pi.single i 1 : ι → K) j‖ ≤ 1 := by rw [Pi.single_apply]; split_ifs <;> simp

theorem row_fin0 (i : ι) (u : ι → K) (hu : ∀ j, ‖u j‖ ≤ 1) (hi : ‖u i‖ = 1) : ∃ k : GL ι K, (∀ a b, ‖k.val a b‖ ≤ 1 ∧ ‖k.inv a b‖ ≤ 1) ∧
    (∀ a b, (k.val - 1) a b = if a = i then u b - (Pi.single i 1 : ι → K) b else 0) ∧ k.val i = u := by
  have h0 : u i ≠ 0 := by intro h; simp [h] at hi
  have hw : ∀ j, ‖(u - Pi.single i 1 : ι → K) j‖ ≤ 1 := fun j => sub_le (hu j) (single_le i j)
  have hc : 1 + (u - Pi.single i 1 : ι → K) i = (Units.mk0 _ h0).val := by simp
  refine ⟨oneAddRow i (u - Pi.single i 1) (Units.mk0 _ h0) hc, fun a b => ⟨?_, ?_⟩, fun a b => ?_, ?_⟩
  · rw [oneAddRow_val]
    refine add_le (by split_ifs <;> simp) ?_
    split_ifs
    · exact hw b
    · simp
  · rw [oneAddRow_inv]
    refine add_le (by split_ifs <;> simp) ?_
    split_ifs
    · simpa [hi] using hw b
    · simp
  · rw [oneAddRow_sub_one]; rfl
  · rw [oneAddRow_row]; simp

theorem row_fin (l i : ι) (u : ι → K) (hu : ∀ j, ‖u j‖ ≤ 1) (hi : ‖u i‖ = 1) {μ : ℝ} (hμ : ∀ j, ‖u j - (Pi.single l 1 : ι → K) j‖ ≤ μ) :
    ∃ k : GL ι K, (∀ a b, ‖k.val a b‖ ≤ 1 ∧ ‖k.inv a b‖ ≤ 1) ∧ (∀ a b, ‖(k.val - 1) a b‖ ≤ μ) ∧ k.val l = u := by
  rcases lt_or_ge μ 1 with h | h
  · obtain ⟨k, h1, h2, h3⟩ := row_fin0 l u hu (eq_one (lt_of_le_of_lt (by simpa using hμ l) h))
    refine ⟨k, h1, fun a b => ?_, h3⟩
    rw [h2]; split_ifs
    · exact hμ b
    · simpa using (norm_nonneg _).trans (hμ l)
  · obtain ⟨k, h1, -, h3⟩ := row_fin0 i u hu hi
    have e1 : ∀ a b, (GeneralLinearGroup.swap K l i * k).val a b = k.val (Equiv.swap l i a) b := fun a b => by
      change (Matrix.swap K l i * k.val) a b = _
      simp [Matrix.swap, PEquiv.toMatrix_toPEquiv_mul]
    have e2 : ∀ a b, (GeneralLinearGroup.swap K l i * k).inv a b = k.inv a (Equiv.swap l i b) := fun a b => by
      change (k.inv * Matrix.swap K l i) a b = _
      simp [Matrix.swap, PEquiv.mul_toMatrix_toPEquiv]
    refine ⟨GeneralLinearGroup.swap K l i * k, fun a b => ?_, fun a b => le_trans ?_ h, ?_⟩
    · rw [e1, e2]; exact ⟨(h1 _ _).1, (h1 _ _).2⟩
    · rw [Matrix.sub_apply, e1, one_apply]; exact sub_le (h1 _ _).1 (by split_ifs <;> simp)
    · funext b; rw [e1, Equiv.swap_apply_left, h3]

omit [IsUltrametricDist K] in
theorem row_ne (g : GL ι K) (l : ι) : g.val l ≠ 0 := fun h => by
  have := congrFun (congrFun g.val_inv l) l
  simp [mul_apply, h] at this

theorem row_unit (g : GL ι K) (l : ι) (hg : ∀ a b, ‖g.inv a b‖ ≤ 1) {μ : ℝ} (hμ : ∀ j, ‖g.val l j‖ ≤ μ) : 1 ≤ μ := by
  have := congrFun (congrFun g.val_inv l) l
  rw [mul_apply, one_apply_eq] at this
  rw [← norm_one (α := K), ← this]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hμ l)) fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hg _ _)).trans (hμ j)
end

theorem int_le {X J : Type} [MeasurableSpace X] [Countable J] (μ : Measure X) (f : X → ℂ) (Ψ : X → ℝ) (Φ : J → X → ℝ)
    (hΨ : Integrable Ψ μ) (h0 : 0 ≤ Ψ) (hΦ : ∀ j, Integrable (Φ j) μ) (h0' : ∀ j, 0 ≤ Φ j) (hs : Summable fun j => ∫ x, Φ j x ∂μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ Ψ x ∨ ∃ j, ‖f x‖ ≤ Ψ x + Φ j x) : ‖∫ x, f x ∂μ‖ ≤ ∫ x, Ψ x ∂μ + ∑' j, ∫ x, Φ j x ∂μ := by
  have p1 : 0 ≤ ∫ x, Ψ x ∂μ := integral_nonneg h0
  have p2 : ∀ j, 0 ≤ ∫ x, Φ j x ∂μ := fun j => integral_nonneg (h0' j)
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg p1 (tsum_nonneg p2)), ofReal_norm, ENNReal.ofReal_add p1 (tsum_nonneg p2),
    ENNReal.ofReal_tsum_of_nonneg p2 hs, ofReal_integral_eq_lintegral_ofReal hΨ (.of_forall h0)]
  simp_rw [fun j => ofReal_integral_eq_lintegral_ofReal (hΦ j) (.of_forall (h0' j))]
  rw [← lintegral_tsum fun j => (hΦ j).aemeasurable.ennreal_ofReal, ← lintegral_add_left' hΨ.aemeasurable.ennreal_ofReal]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [h] with x hx
  rw [← ofReal_norm]
  rcases hx with hx | ⟨j, hx⟩
  · exact (ENNReal.ofReal_le_ofReal hx).trans le_self_add
  · refine (ENNReal.ofReal_le_ofReal hx).trans (ENNReal.ofReal_add_le.trans ?_)
    gcongr
    exact ENNReal.le_tsum (f := fun j => ENNReal.ofReal (Φ j x)) j

theorem exp_decay_of_contraction (E : ℝ → ℝ) {K A δ : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A) (h0 : ∀ u, 0 ≤ E u) (hK : ∀ u, E u ≤ K)
    (h : ∀ t ≥ (0 : ℝ), ∀ B ≥ (0 : ℝ), (∀ u ≤ t, E u ≤ B * Real.exp (-(δ * u))) → E t ≤ (A + B / 2) * Real.exp (-(δ * t))) (T : ℝ) :
    E T ≤ (K + 2 * A) * Real.exp (-(δ * T)) := by
  have hK0 : 0 ≤ K := (h0 0).trans (hK 0)
  have key : ∀ u c : ℝ, E u ≤ c * Real.exp (-(δ * u)) ↔ E u * Real.exp (δ * u) ≤ c := fun u c => by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  set s : Set ℝ := (fun u => E u * Real.exp (δ * u)) '' Set.Iic T
  have hb : BddAbove s := ⟨K * Real.exp (δ * T), by
    rintro _ ⟨u, hu, rfl⟩
    exact mul_le_mul (hK u) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu hδ)) (Real.exp_pos _).le hK0⟩
  have hB : ∀ u ≤ T, E u * Real.exp (δ * u) ≤ sSup s := fun u hu => le_csSup hb ⟨u, hu, rfl⟩
  have hB0 : 0 ≤ sSup s := (mul_nonneg (h0 T) (Real.exp_pos _).le).trans (hB T le_rfl)
  have : sSup s ≤ max K (A + sSup s / 2) := by
    refine csSup_le ⟨_, T, le_refl T, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases le_total 0 u with h1 | h1
    · exact le_max_of_le_right ((key _ _).1 (h u h1 _ hB0 fun u' hu' => (key _ _).2 (hB u' (hu'.trans hu))))
    · exact le_max_of_le_left ((mul_le_of_le_one_right (h0 u) (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hδ h1))).trans (hK u))
  refine (key _ _).2 ((hB T le_rfl).trans ?_)
  rcases le_max_iff.1 this with h1 | h1 <;> linarith

theorem tail {P : Type} (f : (P →₀ ℤ) → ℝ) (hf : Summable f) : ∃ S : Finset P, ∀ t : Set (P →₀ ℤ), (∀ n ∈ t, n ≠ 0 ∧ ∀ v ∈ S, n v = 0) → ∑' n : t, f n ≤ 1 / 4 := by
  classical
  obtain ⟨s, hs⟩ := hf.tsum_vanishing (Iic_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨s.biUnion Finsupp.support, fun t ht => hs t (Set.disjoint_left.2 fun n hn hn' => (ht n hn).1 ?_)⟩
  ext v
  by_contra hv
  exact hv ((ht n hn).2 v (Finset.mem_biUnion.2 ⟨n, hn', Finsupp.mem_support_iff.2 hv⟩))

theorem one_step {X J : Type} [MeasurableSpace X] [Countable J] (μ : Measure X) {Ψ : X → ℝ} {m : X → ℂ} {h c : ℂ} {L P B K : ℝ}
    (Φ : J → X → ℝ) (a w : J → ℝ) (hΨ : Integrable Ψ μ) (h0 : 0 ≤ Ψ) (h1 : ∫ x, Ψ x ∂μ = 1) (hm : Measurable m) (hK : ∀ᵐ x ∂μ, ‖m x‖ ≤ K)
    (hP : ‖∫ x, Ψ x * m x ∂μ - c‖ ≤ P) (hL : 0 ≤ L) (hB : 0 ≤ B) (hΦ : ∀ j, Integrable (Φ j) μ) (h0' : ∀ j, 0 ≤ Φ j) (ha : ∀ j, 0 ≤ a j)
    (hw : ∀ j, a j * ∫ x, Φ j x ∂μ = w j) (hs : Summable w) (hs' : ∑' j, w j ≤ 1 / 4)
    (hx : ∀ᵐ x ∂μ, Ψ x ≠ 0 → ‖m x - h‖ ≤ L ∨ ∃ j, Φ j x = Ψ x ∧ ‖m x - h‖ ≤ L + 2 * B * a j) : ‖h - c‖ ≤ P + L + B / 2 := by
  have i0 : Integrable (fun x => (Ψ x : ℂ)) μ := hΨ.ofReal
  have i1 : Integrable (fun x => (Ψ x : ℂ) * m x) μ := i0.mul_bdd hm.aestronglyMeasurable hK
  have e1 : ∫ x, (Ψ x : ℂ) * (m x - h) ∂μ = ∫ x, Ψ x * m x ∂μ - h := by
    simp_rw [mul_sub]
    rw [integral_sub i1 (i0.mul_const h), integral_mul_const, integral_complex_ofReal, h1]
    simp
  have e2 : ∀ j, ∫ x, 2 * B * a j * Φ j x ∂μ = 2 * B * w j := fun j => by rw [integral_const_mul, ← hw, mul_assoc]
  have key := int_le μ (fun x => (Ψ x : ℂ) * (m x - h)) (fun x => L * Ψ x) (fun j x => 2 * B * a j * Φ j x) (hΨ.const_mul L)
    (fun x => mul_nonneg hL (h0 x)) (fun j => (hΦ j).const_mul _) (fun j x => mul_nonneg (mul_nonneg (by linarith) (ha j)) (h0' j x))
    (by simp_rw [e2]; exact hs.mul_left _) (by
      filter_upwards [hx] with x hx
      have p : 0 ≤ Ψ x := h0 x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p]
      by_cases hz : Ψ x = 0
      · left; simp [hz]
      · rcases hx hz with hx | ⟨j, e, hx⟩
        · left; nlinarith
        · right; exact ⟨j, by rw [e]; nlinarith⟩)
  simp_rw [e2] at key
  rw [e1, integral_const_mul, h1, tsum_mul_left] at key
  have e3 : h - c = (∫ x, Ψ x * m x ∂μ - c) - (∫ x, Ψ x * m x ∂μ - h) := by ring
  have := norm_sub_le (∫ x, Ψ x * m x ∂μ - c) (∫ x, Ψ x * m x ∂μ - h)
  rw [← e3] at this
  nlinarith

theorem twist_le {η a b h c : ℂ} {L x y : ℝ} (h1 : ‖η‖ = 1) (h2 : η * c = c) (h3 : ‖a - b‖ ≤ L) (h4 : ‖b - c‖ ≤ x) (h5 : ‖h - c‖ ≤ y) :
    ‖η * a - h‖ ≤ L + (x + y) := by
  have e : η * a - h = η * (a - b) + (η * (b - c) - (h - c)) := by linear_combination h2
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add ?_ h5))) <;> rwa [norm_mul, h1, one_mul]

theorem div_le {κ P : ℝ} (hκ : 0 < κ) {a b c : ℂ} (h : a = κ * b) (h' : ‖a - c‖ ≤ P) : ‖b - (κ⁻¹ : ℝ) * c‖ ≤ κ⁻¹ * P := by
  have h0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have e : b - (κ⁻¹ : ℝ) * c = (κ⁻¹ : ℝ) * (a - c) := by rw [h]; push_cast; field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hκ.le)]
  gcongr

theorem exps {C : ℕ} (hC : 0 < C) : ∃ δ > (0 : ℝ), δ ≤ 1 / 3 ∧ ∀ x y t : ℝ, 0 ≤ x → x ≤ y → 0 ≤ t →
    C * (x / (Real.exp (-(δ * t)) / 2)) ^ C * Real.exp (-t / C) ≤ C * (2 * y) ^ C * Real.exp (-(δ * t)) := by
  have h1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  refine ⟨1 / (C * (C + 2)), by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith), fun x y t hx hy ht => ?_⟩
  set δ : ℝ := 1 / (C * (C + 2)) with hδ
  have e : x / (Real.exp (-(δ * t)) / 2) = 2 * x * Real.exp (δ * t) := by rw [Real.exp_neg]; field_simp
  have h2 : C * (δ * t) + -t / C ≤ -(δ * t) := by
    have : -t / C = -((C + 2) * (δ * t)) := by rw [hδ]; field_simp
    have h3 : 0 ≤ δ * t := by positivity
    rw [this]; nlinarith
  rw [e, mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add, mul_assoc]
  have : 0 ≤ y := hx.trans hy
  gcongr

theorem final (C : ℕ) {δ : ℝ} (hδ : 0 < δ) {K A A' : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hA' : 0 ≤ A') : ∃ C' : ℕ, 0 < C' ∧ ∀ D T : ℝ, 1 ≤ D → 0 ≤ T →
    (K * D + 2 * (A * D ^ (C + 1) + A' * D)) * Real.exp (-(δ * T)) ≤ C' * D ^ C' * Real.exp (-T / C') := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (K + 2 * (A + A')) δ⁻¹)
  obtain ⟨h1, h2⟩ := max_le_iff.1 hN
  refine ⟨N + (C + 1), by omega, fun D T hD hT => ?_⟩
  have h3 : (N : ℝ) ≤ (N + (C + 1) : ℕ) := by exact_mod_cast Nat.le_add_right _ _
  have h4 : (0 : ℝ) < (N + (C + 1) : ℕ) := by positivity
  have h5 : D ^ (C + 1) ≤ D ^ (N + (C + 1)) := pow_le_pow_right₀ hD (by omega)
  have h6 : D ≤ D ^ (N + (C + 1)) := le_self_pow₀ hD (by omega)
  generalize N + (C + 1) = C' at *
  refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  · calc _ ≤ K * D ^ C' + 2 * (A * D ^ C' + A' * D ^ C') := by gcongr
      _ = (K + 2 * (A + A')) * D ^ C' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)
  · rw [neg_div, neg_le_neg_iff, div_le_iff₀ h4]
    have : 1 ≤ δ * C' := by
      have := mul_le_mul_of_nonneg_left (h2.trans h3) hδ.le
      rwa [mul_inv_cancel₀ hδ.ne'] at this
    nlinarith

theorem eq_zero {C : ℕ} (hC : 0 < C) {a : ℂ} {D A : ℝ} (h : ∀ t ≥ (0 : ℝ), ‖a‖ ≤ D * (A * Real.exp (-t / C))) : a = 0 := by
  have h1 : (0 : ℝ) < C := by exact_mod_cast hC
  have h2 : Tendsto (fun t : ℝ => D * (A * Real.exp (-t / C))) atTop (𝓝 (D * (A * 0))) :=
    ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const h1)).const_mul A).const_mul D
  have := ge_of_tendsto h2 ((eventually_ge_atTop 0).mono h)
  simpa using this

theorem two_le {B δ t x : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hx : x ≤ 0) :
    B * Real.exp (-(δ * (t + x))) + B * Real.exp (-(δ * t)) ≤ 2 * (B * Real.exp (-(δ * t))) * Real.exp (-(δ * x)) := by
  have h1 : 1 ≤ Real.exp (-(δ * x)) := Real.one_le_exp (by nlinarith)
  have h2 : 0 ≤ B * Real.exp (-(δ * t)) := by positivity
  rw [mul_add, neg_add, Real.exp_add]
  nlinarith

open scoped Classical in
theorem norm_one_le : ‖(1 : NumberField.mixedEmbedding.mixedSpace ℚ)‖ ≤ 1 := by
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp)

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Horo

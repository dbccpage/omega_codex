import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic

open Matrix
noncomputable section
namespace HeightLimitLattices
variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

theorem sq_le_euclideanForm (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ euc ι x := by
  rw [euclideanForm_apply]; exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem exists_form_le_mul_euclideanForm (F : Form ι) : ∃ C > 0, ∀ x, F x ≤ C * euc ι x := by
  classical
  set Bf := QuadraticMap.associated (R := ℝ) F
  refine ⟨∑ i, ∑ j, |Bf (Pi.single i 1) (Pi.single j 1)| + 1, by positivity, fun x => ?_⟩
  have e : F x = ∑ i, ∑ j, x i * x j * Bf (Pi.single i 1) (Pi.single j 1) := by
    have h1 : F x = Bf x x := (QuadraticMap.associated_eq_self_apply ℝ F x).symm
    have h2 : x = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := pi_eq_sum_univ' x
    rw [h1]
    conv_lhs => rw [h2]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, add_mul, Finset.sum_mul]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => ?_) (by simpa using euclideanForm_nonneg x)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
  · nlinarith [sq_le_euclideanForm x i, sq_le_euclideanForm x j, sq_nonneg (x i + x j)]
  · nlinarith [sq_le_euclideanForm x i, sq_le_euclideanForm x j, sq_nonneg (x i - x j)]

theorem exists_root {Q : Form ι} (h : Q.PosDef) : ∃ g : Matrix ι ι ℝ, ∀ x, Q x = euc ι (g *ᵥ x) := by
  classical
  obtain ⟨w, ⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares Q
  have σ : ι ≃ Fin (Module.finrank ℝ (ι → ℝ)) := Fintype.equivFinOfCardEq (by simp)
  have hQ : ∀ x, Q x = ∑ i, w i * (e x i * e x i) := fun x => by
    rw [← e.map_app x, QuadraticMap.weightedSumSquares_apply]; rfl
  have hw : ∀ i, 0 ≤ w i := fun i => by
    have := h.nonneg (e.symm (Pi.single i 1))
    rw [hQ, e.apply_symm_apply] at this
    simpa [Pi.single_apply] using this
  let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.pi fun i => √(w (σ i)) • (LinearMap.proj (σ i) ∘ₗ e.toLinearEquiv.toLinearMap)
  refine ⟨LinearMap.toMatrix' f, fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, euclideanForm_apply, hQ, ← σ.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (√(w (σ i)) * e x (σ i)) ^ 2
  rw [mul_pow, Real.sq_sqrt (hw _), sq]

theorem form_dom {Q : Form ι} (h : Q.PosDef) (F : Form ι) : ∃ C > 0, ∀ x, F x ≤ C * Q x := by
  classical
  obtain ⟨g, hg⟩ := exists_root h
  have inj : Function.Injective g.mulVec := fun x y e => by
    by_contra hne
    have := h (x - y) (sub_ne_zero.2 hne)
    rw [hg, mulVec_sub, e, sub_self, map_zero] at this
    exact lt_irrefl _ this
  have hu := (isUnit_iff_isUnit_det g).1 (mulVec_injective_iff_isUnit.1 inj)
  obtain ⟨C, hC, b⟩ := exists_form_le_mul_euclideanForm (pull g⁻¹ F)
  refine ⟨C, hC, fun x => ?_⟩
  have := b (g *ᵥ x)
  rwa [pull_apply, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, ← hg] at this

theorem euclideanForm_mulVec_le (d : Matrix κ ι ℝ) {δ : ℝ} (h : ∀ k i, |d k i| ≤ δ) (x) :
    euc κ (d *ᵥ x) ≤ Fintype.card κ * (Fintype.card ι * δ ^ 2) * euc ι x := by
  rw [euclideanForm_apply, mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [← euclideanForm_apply x, ← nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_) (euclideanForm_nonneg x)
  exact sq_le_sq' (abs_le.1 (h k i)).1 (abs_le.1 (h k i)).2

theorem form_small (Q : Form ι) (Q' : Form κ) (ε : ℝ) (h : Q.PosDef) (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : Matrix κ ι ℝ, (∀ k i, |d k i| ≤ δ) → ∀ x, Q' (d *ᵥ x) ≤ ε * Q x := by
  obtain ⟨C, hC, b⟩ := exists_form_le_mul_euclideanForm Q'
  obtain ⟨D, hD, b'⟩ := form_dom h (euc ι)
  set K : ℝ := C * (Fintype.card κ * Fintype.card ι) * D with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨√(ε / (K + 1)), by positivity, fun d hd x => ?_⟩
  have h1 := euclideanForm_mulVec_le d hd x
  rw [Real.sq_sqrt (by positivity)] at h1
  have h2 : K * (ε / (K + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  calc Q' (d *ᵥ x) ≤ C * euc κ (d *ᵥ x) := b _
    _ ≤ C * (Fintype.card κ * (Fintype.card ι * (ε / (K + 1))) * (D * Q x)) := by
      refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (b' x) (by positivity))) hC.le
    _ = K * (ε / (K + 1)) * Q x := by rw [hK]; ring
    _ ≤ ε * Q x := mul_le_mul_of_nonneg_right h2 (h.nonneg x)

theorem form_near (a : Matrix κ ι ℝ) (Q : Form ι) (Q' : Form κ) (ε : ℝ) (h : Q.PosDef) (hε : 0 < ε) :
    ∃ φ : Matrix κ ι ℚ, ∀ x, Q' (a *ᵥ x - re φ *ᵥ x) ≤ ε * Q x := by
  obtain ⟨δ, hδ, b⟩ := form_small Q Q' ε h hε
  choose φ hφ using fun k i => exists_rat_near (a k i) hδ
  refine ⟨Matrix.of φ, fun x => ?_⟩
  rw [← sub_mulVec]
  exact b _ (fun k i => (hφ k i).le) x

theorem gram_unit [DecidableEq ι] {u : Matrix κ ι ℚ} (h : Function.Injective u.mulVec) : IsUnit (uᵀ * u).det := by
  refine (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 ?_)
  have : LinearMap.ker (uᵀ * u).mulVecLin = ⊥ := by
    rw [ker_mulVecLin_transpose_mul_self]; exact LinearMap.ker_eq_bot.2 h
  exact LinearMap.ker_eq_bot.1 this

theorem form_inj (u : Matrix κ ι ℚ) : Function.Injective u.mulVec ↔ Function.Injective (re u).mulVec := by
  classical
  refine ⟨fun h x y e => ?_, fun h x y e => ?_⟩
  · have h1 : re ((uᵀ * u)⁻¹ * uᵀ) * re u = 1 := by
      rw [← re_mul, Matrix.mul_assoc, nonsing_inv_mul _ (gram_unit h), re_one]
    have := congrArg (fun v => re ((uᵀ * u)⁻¹ * uᵀ) *ᵥ v) e
    simpa only [mulVec_mulVec, h1, one_mulVec] using this
  · have c : ∀ x : ι → ℚ, re u *ᵥ (fun i => (x i : ℝ)) = fun k => ((u *ᵥ x) k : ℝ) := fun x => by
      ext k; simp [re, mulVec, dotProduct]
    have : (fun i => (x i : ℝ)) = fun i => (y i : ℝ) := h (by rw [c, c, e])
    ext i; exact_mod_cast congrFun this i

theorem euclideanForm_add_le (x y : ι → ℝ) : euc ι (x + y) ≤ 3 / 2 * euc ι x + 3 * euc ι y := by
  simp only [euclideanForm_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Pi.add_apply]; nlinarith [sq_nonneg (x i - 2 * y i)]

theorem form_approx (Q : Form ι) (h : Q.PosDef) : ∃ g : Matrix ι ι ℚ, Function.Injective g.mulVec ∧
    ∀ x, euc ι (re g *ᵥ x) ≤ Q x ∧ Q x ≤ 4 * euc ι (re g *ᵥ x) := by
  obtain ⟨g, hg⟩ := exists_root h
  obtain ⟨φ, hφ⟩ := form_near ((3 / 4 : ℝ) • g) Q (euc ι) (1 / 32) h (by norm_num)
  have key : ∀ x, euc ι (re φ *ᵥ x) ≤ Q x ∧ Q x ≤ 4 * euc ι (re φ *ᵥ x) := fun x => by
    have e : euc ι (((3 / 4 : ℝ) • g) *ᵥ x) = 9 / 16 * Q x := by
      rw [smul_mulVec, QuadraticMap.map_smul, hg, smul_eq_mul]; ring
    have h0 := hφ x
    have h1 := euclideanForm_add_le (((3 / 4 : ℝ) • g) *ᵥ x) (-(((3 / 4 : ℝ) • g) *ᵥ x - re φ *ᵥ x))
    have h2 := euclideanForm_add_le (re φ *ᵥ x) (((3 / 4 : ℝ) • g) *ᵥ x - re φ *ᵥ x)
    rw [QuadraticMap.map_neg, ← sub_eq_add_neg, sub_sub_cancel, e] at h1
    rw [add_sub_cancel, e] at h2
    have := h.nonneg x
    constructor <;> linarith
  refine ⟨φ, (form_inj φ).2 fun x y e => ?_, key⟩
  by_contra hne
  have := (h (x - y) (sub_ne_zero.2 hne)).trans_le (key _).2
  rw [mulVec_sub, e, sub_self, map_zero, mul_zero] at this
  exact lt_irrefl _ this

theorem euclideanForm_eq_dotProduct (x : ι → ℝ) : euc ι x = x ⬝ᵥ x := by simp [euclideanForm_apply, dotProduct, sq]

theorem form_left [DecidableEq ι] (u : Matrix κ ι ℚ) (Q : Form κ) (h : Q.PosDef)
    (hu : Function.Injective u.mulVec) :
    ∃ p : Matrix ι κ ℚ, p * u = 1 ∧ ∀ y, Q (re u *ᵥ (re p *ᵥ y)) ≤ 4 * Q y := by
  obtain ⟨g, hg, b⟩ := form_approx Q h
  obtain ⟨v, hv⟩ : ∃ v, v = g * u := ⟨_, rfl⟩
  have iv : Function.Injective v.mulVec := fun x y e => by
    rw [hv, ← mulVec_mulVec, ← mulVec_mulVec] at e; exact hu (hg e)
  have un := gram_unit iv
  refine ⟨(vᵀ * v)⁻¹ * vᵀ * g, ?_, fun y => ?_⟩
  · rw [Matrix.mul_assoc, ← hv, Matrix.mul_assoc, nonsing_inv_mul _ un]
  refine (b _).2.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (b y).1) (by norm_num))
  rw [mulVec_mulVec, ← re_mul, ← hv, re_mul _ g, ← mulVec_mulVec]
  generalize re g *ᵥ y = w
  obtain ⟨s, hs⟩ : ∃ s, s = re ((vᵀ * v)⁻¹ * vᵀ) *ᵥ w := ⟨_, rfl⟩
  rw [← hs]
  have o : (re v)ᵀ *ᵥ (w - re v *ᵥ s) = 0 := by
    have t : (re v)ᵀ = re vᵀ := rfl
    rw [mulVec_sub, hs, mulVec_mulVec, mulVec_mulVec, t, ← re_mul, ← re_mul, ← Matrix.mul_assoc,
      mul_nonsing_inv _ un, Matrix.one_mul, sub_self]
  have o' : (w - re v *ᵥ s) ⬝ᵥ (re v *ᵥ s) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, o, zero_dotProduct]
  generalize re v *ᵥ s = z at o'
  have := euclideanForm_nonneg (w - z)
  simp only [euclideanForm_eq_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_comm z w] at *
  linarith

theorem exists_form_le_add_of_le_on_ker (Q F : Form ι) (b : Matrix ρ ι ℝ) (h : Q.PosDef) (hF : ∀ x, b *ᵥ x = 0 → F x ≤ Q x) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, F x ≤ 2 * Q x + R * euc ρ (b *ᵥ x) := by
  obtain ⟨r, hr⟩ := b.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨s, hs⟩ := r.exists_extend
  have sec : ∀ x, b *ᵥ s (b *ᵥ x) = b *ᵥ x := fun x => by
    have h1 := LinearMap.congr_fun hs ⟨b *ᵥ x, x, rfl⟩
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hr ⟨b *ᵥ x, x, rfl⟩)
    exact (congrArg (b *ᵥ ·) h1).trans h2
  obtain ⟨G, hG⟩ : ∃ G : Form ι, ∀ x, G x = 2 * Q x - F x := ⟨(2 : ℝ) • Q - F, fun x => rfl⟩
  obtain ⟨D, hD, bD⟩ := form_dom h G
  obtain ⟨D', hD', bD'⟩ := form_dom h (-G)
  obtain ⟨E, hE, bE⟩ := exists_form_le_mul_euclideanForm (Q.comp s : Form ρ)
  set T : ℝ := D + 2 * D' + 1 with hT
  have T1 : 1 ≤ T := by linarith
  refine ⟨(T * T * T + D') * E, by positivity, fun x => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = s (b *ᵥ x) := ⟨_, rfl⟩
  have hk := hF (x - y) (by rw [mulVec_sub, hy, sec, sub_self])
  have hE' : Q y ≤ E * euc ρ (b *ᵥ x) := hy ▸ bE (b *ᵥ x)
  generalize euc ρ (b *ᵥ x) = β at hE' ⊢
  obtain ⟨k, rfl⟩ : ∃ k, x = k + y := ⟨x - y, by simp⟩
  rw [add_sub_cancel_right] at hk
  have e1 := QuadraticMap.map_add G k y
  have e2 := QuadraticMap.map_add G k (T • y)
  have e3 := add_le_two h.nonneg k (T • y)
  have e4 : -G (k + T • y) ≤ D' * Q (k + T • y) := bD' _
  have e5 : -G y ≤ D' * Q y := bD' _
  have e6 := bD k
  have e7 := bD y
  rw [QuadraticMap.polar_smul_right, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul] at e2
  rw [QuadraticMap.map_smul, smul_eq_mul] at e3
  have qk := h.nonneg k
  have qy := h.nonneg y
  have TT : 0 ≤ T * T := by positivity
  have p : -(T * Q k + T * (T * T * Q y)) ≤ T * QuadraticMap.polar G k y := by
    have a1 := mul_le_mul_of_nonneg_left e3 hD'.le
    have a2 := mul_le_mul_of_nonneg_left e7 TT
    have a3 := mul_nonneg TT qy
    have a4 : T * Q k = D * Q k + 2 * D' * Q k + Q k := by rw [hT]; ring
    have a5 : T * (T * T * Q y) = (D + 2 * D' + 1) * (T * T * Q y) := rfl
    nlinarith
  have p' : -(Q k + T * T * Q y) ≤ QuadraticMap.polar G k y :=
    le_of_mul_le_mul_left (by linarith) (by linarith : 0 < T)
  have a6 : T * T * Q y ≤ T * T * T * Q y := by nlinarith [mul_nonneg TT qy]
  have a7 := mul_le_mul_of_nonneg_left hE' (by positivity : 0 ≤ T * T * T + D')
  have g1 := hG (k + y)
  have g2 := hG k
  nlinarith

theorem formLaws : FormLaws :=
  ⟨form_approx, form_left, exists_form_le_add_of_le_on_ker, form_small, form_near, form_inj⟩

end HeightLimitLattices

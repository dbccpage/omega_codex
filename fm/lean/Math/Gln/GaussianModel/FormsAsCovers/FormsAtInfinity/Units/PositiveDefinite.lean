import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.GaussianSmoothing

noncomputable section

namespace FormsAsCovers.Infinity.Unit

open MeasureTheory Set Filter Topology Real
open scoped ContDiff RealInnerProductSpace ComplexConjugate

variable {n K : ℕ} {p : Vec n} {φ ψ : Vec n → ℝ}

def atomHom : Atom n →+ Vec n := .mk' atomVec fun _ _ => by ext; simp [atomVec]

@[simp] theorem atomHom_apply (t : Atom n) : atomHom t = atomVec t := rfl

theorem atomVec_injective : Function.Injective (atomVec (n := n)) := fun _ _ h => funext fun i => GaussianInt.toComplex_injective (congrFun h i)

theorem one_le_atom {t : Atom n} (h : t ≠ 0) : 1 ≤ ‖atomVec t‖ := by
  obtain ⟨i, h⟩ := Function.ne_iff.1 h
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [← Complex.one_le_normSq_iff, atomVec, ← GaussianInt.intCast_real_norm]
  exact_mod_cast GaussianInt.norm_pos.2 h

theorem exists_summable (n : ℕ) : ∃ N : ℕ, Summable fun t : Atom n => ‖atomVec t‖⁻¹ ^ N := by
  let L := LinearMap.range (atomHom (n := n)).toIntLinearMap
  have : DiscreteTopology L := .of_forall_le_norm one_pos fun ⟨_, t, e⟩ h => by
    subst e; exact one_le_atom fun e => h (by subst e; exact Subtype.ext (map_zero _))
  have := (ZLattice.summable_norm_pow_inv L _ (Nat.lt_succ_self _)).comp_injective (i := fun t : Atom n => (⟨atomVec t, t, rfl⟩ : L))
    fun _ _ h => atomVec_injective (Subtype.mk.inj h)
  simp only [Function.comp_def, Submodule.coe_norm] at this
  exact ⟨_, this⟩

def latticePower (n : ℕ) : ℕ := (exists_summable n).choose

theorem summable_atoms (n : ℕ) : Summable fun t : Atom n => ‖atomVec t‖⁻¹ ^ latticePower n := (exists_summable n).choose_spec

theorem eventually_le_atom (R : ℝ) : ∀ᶠ t : Atom n in cofinite, R ≤ ‖atomVec t‖ := by
  filter_upwards [(summable_atoms n).tendsto_cofinite_zero.eventually_lt_const (u := (|R| + 1)⁻¹ ^ latticePower n) (by positivity),
    eventually_cofinite_ne 0] with t a b
  have := one_le_atom b
  contrapose! a
  gcongr; linarith [le_abs_self R]

theorem summable_blur (h : Bump φ) {g : Atom n → Vec n} {R : ℝ} (r : 0 < R) (hg : ∀ t, ‖atomVec t‖ ≤ R * ‖g t‖) (a : Atom n → ℂ) (v P) :
    Summable fun t => gauss (a t) * blur φ (v + g t) P := by
  obtain ⟨S, C, z, b⟩ := blur_far h (latticePower n)
  refine ((summable_atoms n).mul_left (C * (‖P‖ * (2 * R)) ^ latticePower n)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_le_atom (2 * R * ‖v‖), eventually_le_atom (S * (2 * R)), eventually_le_atom 1] with t l m o
  have : ‖atomVec t‖ / (2 * R) ≤ ‖v + g t‖ := by
    have := norm_sub_le (v + g t) v
    rw [add_sub_cancel_left] at this
    rw [div_le_iff₀ (by positivity)]; nlinarith [hg t]
  rw [Real.norm_eq_abs, abs_mul, abs_gauss]
  refine (mul_le_of_le_one_left (abs_nonneg _) (gauss_le _)).trans ((b _ _ (((le_div_iff₀ (by positivity)).2 m).trans this)).trans ?_)
  rw [mul_assoc, ← mul_pow]; gcongr
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) this).trans_eq (by field_simp)

open Finset in
theorem fejer {f : Atom n → ℝ} (h : ∀ A : Finset (Atom n), 0 ≤ ∑ a ∈ A, ∑ b ∈ A, f (a - b)) : 0 ≤ ∑' t, f t := by
  classical
  by_cases s : Summable f; swap
  · rw [tsum_eq_zero_of_not_summable s]
  let A (N : ℕ) : Finset (Atom n) := Fintype.piFinset fun _ => (Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N).image fun z => ⟨z.1, z.2⟩
  have mem (N : ℕ) (t) : t ∈ A N ↔ ∀ i, |(t i).re| ≤ N ∧ |(t i).im| ≤ N := by
    simp [A, abs_le, Zsqrtd.ext_iff, -Finset.Icc_product_Icc]
  have card (N : ℕ) : ((A N).card : ℝ) = (2 * N + 1) ^ (2 * n) := by
    have : (Finset.Icc (-N : ℤ) N).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
    rw [Fintype.card_piFinset_const, Finset.card_image_of_injective _ fun _ _ e => Prod.ext (congrArg Zsqrtd.re e) (congrArg Zsqrtd.im e), card_product, this]
    push_cast; rw [pow_mul, sq]
  let w (N) (t : Atom n) : ℝ := ((A N).filter (t + · ∈ A N)).card / (A N).card
  have w1 (N t) : w N t ≤ 1 := div_le_one_of_le₀ (mod_cast card_filter_le _ _) (by simp)
  have lim (t) : Tendsto (w · t) atTop (𝓝 1) := by
    obtain ⟨m, hm⟩ : ∃ m, t ∈ A m := by
      simp only [mem]
      exact (eventually_all.2 fun i => (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)).exists
    rw [← tendsto_add_atTop_iff_nat m]
    have := (tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) (2 * m + 1) 2 two_ne_zero).pow (2 * n)
    rw [div_self two_ne_zero, one_pow] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le this tendsto_const_nhds (fun N => ?_) fun N => w1 _ _
    refine le_of_eq_of_le (b := ((A N).card : ℝ) / (A (N + m)).card) (by rw [card, card, ← div_pow]; push_cast; congr 2 <;> ring) ?_
    refine div_le_div_of_nonneg_right (mod_cast card_le_card fun b hb => ?_) (by simp)
    simp only [mem_filter, mem, abs_le, Pi.add_apply, Zsqrtd.re_add, Zsqrtd.im_add] at hb hm ⊢
    constructor <;> intro i <;> have := hb i <;> have := hm i <;> omega
  refine ge_of_tendsto' (tendsto_tsum_of_dominated_convergence (f := fun N t => w N t * f t) s.norm (fun t => by simpa using (lim t).mul_const (f t))
    (.of_forall fun N t => by rw [norm_mul, Real.norm_of_nonneg (by positivity)]; exact mul_le_of_le_one_left (norm_nonneg _) (w1 _ _))) fun N => ?_
  simp only [w, div_mul_eq_mul_div, tsum_div_const]
  refine div_nonneg ((h (A N)).trans_eq ?_) (by simp)
  have this (b : Atom n) : HasSum (fun t => if t + b ∈ A N then f t else 0) (∑ a ∈ A N, f (a - b)) := by
    rw [← (Equiv.subRight b).hasSum_iff]
    convert! hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := A N) (f := fun a => if a ∈ A N then f (a - b) else 0) (fun a h => if_neg h) using 1
    · ext; simp
    · simp
  rw [sum_comm, ← (hasSum_sum fun b _ => this b).tsum_eq]
  simp [← sum_filter]

def Dom (u w : Atom n → ℂ) : Prop := ∀ (A : Finset (Atom n)) (c : Atom n → ℂ),
  ‖∑ z ∈ A ×ˢ A, c z.1 * conj (c z.2) * u (z.1 - z.2)‖ ≤ (∑ z ∈ A ×ˢ A, c z.1 * conj (c z.2) * w (z.1 - z.2)).re

namespace Dom

variable {u w : Atom n → ℂ}

theorem const {F : ℂ} {B : ℝ} (h : ‖F‖ ≤ B) : Dom (n := n) (fun _ => F) fun _ => B := fun A c => by
  simp only [← Finset.sum_mul, Finset.sum_product, ← Finset.mul_sum, ← map_sum, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, norm_mul, Complex.norm_real, norm_pow, norm_norm]
  gcongr

theorem twist (h : Dom u w) (a : ℝ) {θ : Atom n → ℝ} (e : ∀ s t, θ (s - t) = θ s - θ t) :
    Dom (fun t => expMulI (a + θ t) * u t) fun t => expMulI (θ t) * w t := fun A c => by
  have k (x) : conj (expMulI x) = expMulI (-x) := by simp [expMulI, ← Complex.exp_conj]
  convert! h A fun t => c t * expMulI (θ t) using 1
  · rw [eq_comm, ← one_mul ‖_‖, ← norm_expMulI a, ← norm_mul, Finset.mul_sum]
    congr 2; ext z; simp only [e, map_mul, k]; simp only [sub_eq_add_neg (θ _), expMulI_add]; ring
  · congr 2; ext z; simp only [e, map_mul, k]; simp only [sub_eq_add_neg (θ _), expMulI_add]; ring

theorem const_mul (h : Dom u w) {k : ℝ} (z : 0 ≤ k) : Dom (fun t => k * u t) fun t => k * w t := fun A c => by
  simp only [mul_left_comm _ (k : ℂ), ← Finset.mul_sum, norm_mul, Complex.re_ofReal_mul, Complex.norm_real, Real.norm_of_nonneg z]
  exact mul_le_mul_of_nonneg_left (h A c) z

theorem integral {Ω : Type} [MeasureSpace Ω] {u w : Ω → Atom n → ℂ} (h : ∀ x, Dom (u x) (w x)) (a : ∀ t, Integrable (u · t)) (b : ∀ t, Integrable (w · t)) :
    Dom (fun t => ∫ x, u x t) fun t => ∫ x, w x t := fun A c => by
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun _ _ => (a _).const_mul _, ← integral_finsetSum _ fun _ _ => (b _).const_mul _]
  have i := integrable_finsetSum (A ×ˢ A) fun z _ => (b (z.1 - z.2)).const_mul (c z.1 * conj (c z.2))
  exact (norm_integral_le_of_norm_le i.re (.of_forall fun x => h x A c)).trans_eq (integral_re i)

end Dom

theorem abs_sum_le {F} {B : FrequencySpace n → ℝ} (h : HasSpectrum φ F) (k : HasSpectrum ψ (B ·)) (l : ∀ ξ, ‖F ξ‖ ≤ B ξ) (g : Atom n →+ Vec n) (α : Atom n →+ ℂ) (v a)
    (A : Finset (Atom n)) : |∑ s ∈ A, ∑ t ∈ A, gauss (a + α (s - t)) * φ (v + g (s - t))| ≤ ∑ s ∈ A, ∑ t ∈ A, gauss (α (s - t)) * ψ (g (s - t)) := by
  have d := Dom.integral (fun ξ => (Dom.const (l ξ)).twist (angle ξ v) (θ := fun t => angle ξ (g t)) (by simp))
    (fun t => by simpa using h.int (v + g t)) fun t => k.int _
  simp only [← map_add, ← h.2, ← k.2] at d
  have i (w c : ℂ) : Integrable fun ζ => gauss ζ * (expMulI ⟪w, ζ⟫ * c) := integrable_gauss.ofReal.mul_bdd (c := ‖c‖) (by fun_prop) (by simp [-Complex.inner])
  have e (w : ℂ) : ∫ ζ, gauss ζ * expMulI ⟪(2 * π) • w, ζ⟫ = gauss w := by
    rw [integral_gauss_mul_wave_eq_exp, gauss, norm_smul, Real.norm_of_nonneg (by positivity)]; congr 2; field_simp; ring
  have := Dom.integral (fun ζ => (d.twist ⟪(2 * π) • a, ζ⟫ (θ := fun t => ⟪(2 * π) • α t, ζ⟫) (by simp only [map_sub, smul_sub, inner_sub_left, implies_true])).const_mul
    (gauss_pos ζ).le) (fun t => by simpa only [← inner_add_left] using i _ _) (fun t => i _ _) A 1
  simp only [← inner_add_left, ← smul_add, ← mul_assoc, integral_mul_const, e, Pi.one_apply, map_one, one_mul, Finset.sum_product] at this
  exact_mod_cast this

def ballSum (φ : Vec n → ℝ) (g : Atom n →+ Vec n) (α : Atom n →+ ℂ) (v : Vec n) (a : ℂ) (P : Vec n) : ℝ := ∑' t, gauss (a + α t) * blur φ (v + g t) P

def Positive (β : Vec n → ℝ) : Prop := ∀ g α P, 0 ≤ ballSum β g α 0 0 P

theorem Positive.comp (h : Positive φ) (B : Vec n ≃ₗ[ℂ] Vec n) : Positive fun v => φ (B v) := fun g α P => by
  simpa [ballSum, blur_comp] using h (B.toAddMonoidHom.comp g) α (B P)

theorem exists_penalty (hp : p ≠ 0) (h : Regular p (K + 1) φ) : ∃ β, Regular p K β ∧ Positive β ∧ 0 < β 0 ∧ ∃ S > 0, ∃ C ≥ 0,
    ∀ g : Atom n →+ Vec n, (∀ t, S * ‖atomVec t‖ ≤ ‖g t‖) → ∀ α v a q, ∀ r > (0 : ℝ),
      |ballSum φ g α v a (r • q)| ≤ ‖q - p‖ ^ 2 * ballSum β g α 0 0 (r • q) + C * (r ^ (2 * (K + 1)))⁻¹ := by
  obtain ⟨F, rapid, s⟩ := h.exists_spectrum
  obtain ⟨A, a0, hA⟩ := exists_chord_le n
  have : Rapid fun ξ : FrequencySpace n => (A + 1) * (1 + ‖ξ‖) ^ 2 * ‖F ξ‖ + exp (-(1 + ‖ξ‖)) := fun N => by
    obtain ⟨C, c⟩ := rapid (N + 2)
    refine ⟨(A + 1) * C + N.factorial, fun ξ => ?_⟩
    rw [mul_add]; refine add_le_add (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (c ξ) (by positivity))) ?_
    rw [exp_neg, mul_inv_le_iff₀ (exp_pos _), ← div_le_iff₀' (by positivity)]; exact pow_div_factorial_le_exp _ (by positivity) _
  obtain ⟨B, cB, lB, all⟩ := this.exists_majorant (fun _ => by positivity) p
  have B0 (ξ) : 0 < B ξ := lt_of_lt_of_le (by positivity) (lB ξ)
  have B1 (ξ) : A * (1 + ‖ξ‖) ^ 2 * ‖F ξ‖ + ‖F ξ‖ ≤ B ξ := by
    nlinarith [lB ξ, exp_pos (-(1 + ‖ξ‖)), le_mul_of_one_le_left (norm_nonneg (F ξ)) (one_le_pow₀ (a := 1 + ‖ξ‖) (n := 2) (by simp))]
  obtain ⟨β, r, t⟩ := all K
  obtain ⟨γ, r0, t0⟩ := all 0
  obtain ⟨S, s0, hS⟩ := Bump.exists_radius r0
  have nn (ξ) : 0 ≤ (2 - 2 * cos (angle ξ p)) ^ K * B ξ := mul_nonneg (pow_nonneg (chord_nonneg _) _) (B0 ξ).le
  let D : ℝ := (16 * π) ^ (K + 1) * (K + 1).factorial
  refine ⟨β, r, fun g α P => fejer fun A => ?_, ?_, S + 1, by positivity, D * |γ 0|, by positivity, fun g hg α v a q x hx => ?_⟩
  · have b := t.blur P
    simp only [← Complex.ofReal_mul] at b
    simpa only [zero_add] using (abs_nonneg _).trans (abs_sum_le b b (fun ξ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (gaussian_factor_pos _ _).le (nn ξ))]) g α 0 0 A)
  · have e := t.2 0
    simp only [map_zero, expMulI_zero, one_mul, integral_complex_ofReal, Complex.ofReal_inj] at e
    have z : ‖toEuclidean p‖ ≠ 0 := by simpa using hp
    rw [e]
    refine integral_pos_of_integrable_nonneg_nonzero (x := (2 * ‖toEuclidean p‖ ^ 2)⁻¹ • toEuclidean p) (by fun_prop) t.1.re nn (mul_ne_zero ?_ (B0 _).ne')
    have : angle ((2 * ‖toEuclidean p‖ ^ 2)⁻¹ • toEuclidean p) p = π := by
      rw [angle_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
    rw [this]; norm_num
  let η := D * (x ^ (2 * (K + 1)))⁻¹
  have b := ((t.blur (x • q)).const_mul (‖q - p‖ ^ 2)).add (t0.const_mul η)
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, pow_zero, one_mul] at b
  have key := abs_sum_le (s.blur (x • q)) b (fun ξ => by
    have c := chord_nonneg (angle ξ p); have e := gaussian_factor_pos ξ (x • q); have := B0 ξ
    simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg c, Real.norm_of_nonneg e.le]
    obtain l | l := hA ξ p q
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [← mul_assoc, mul_comm (gaussianFactor₂ _ _)]
      exact mul_le_mul (le_trans (by gcongr) (angle_pow_mul_gaussian_factor_le _ ξ q hx)) (le_trans (le_add_of_nonneg_left (by positivity)) (B1 ξ)) (norm_nonneg _) (by positivity)
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have : (2 - 2 * cos (angle ξ p)) * ‖F ξ‖ ≤ ‖q - p‖ ^ 2 * B ξ := (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans (by
        rw [mul_assoc]; gcongr; linarith [B1 ξ, norm_nonneg (F ξ)])
      exact (le_of_eq_of_le (by rw [pow_succ]; ac_rfl) (mul_le_mul_of_nonneg_left this (mul_nonneg e.le (pow_nonneg c K)))).trans_eq (by ac_rfl)) g α v a
  have hg' (t) : ‖atomVec t‖ ≤ (S + 1)⁻¹ * ‖g t‖ := (le_inv_mul_iff₀ (by positivity)).2 (hg t)
  have s1 : HasSum _ (ballSum φ g α v a (x • q)) := (summable_blur h.bump (by positivity) hg' (a + α ·) v (x • q)).hasSum
  have s2 : HasSum _ (ballSum β g α 0 0 (x • q)) := (summable_blur r.bump (by positivity) hg' (0 + α ·) 0 (x • q)).hasSum
  have s3 : HasSum (fun t => gauss (α t) * γ (g t)) (γ 0) := by
    simpa using hasSum_single (f := fun t => gauss (α t) * γ (g t)) 0 fun t ne => mul_eq_zero_of_right _ <| by
      by_contra k; nlinarith [hS _ k, hg t, one_le_atom ne]
  have s4 := ((s2.mul_left (‖q - p‖ ^ 2)).add (s3.mul_left η)).congr_fun (g := fun t => gauss (α t) * (‖q - p‖ ^ 2 * blur β (g t) (x • q) + η * γ (g t)))
    fun t => by simp only [zero_add]; ring
  have u := (fejer fun A => by simp only [Finset.sum_add_distrib]; linarith [(abs_le.1 (key A)).1]).trans_eq (s4.add s1).tsum_eq
  have w := (fejer fun A => by simp only [Finset.sum_sub_distrib]; linarith [(abs_le.1 (key A)).2]).trans_eq (s4.sub s1).tsum_eq
  have : η * γ 0 ≤ D * |γ 0| * (x ^ (2 * (K + 1)))⁻¹ := by rw [mul_right_comm D |_|]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end FormsAsCovers.Infinity.Unit

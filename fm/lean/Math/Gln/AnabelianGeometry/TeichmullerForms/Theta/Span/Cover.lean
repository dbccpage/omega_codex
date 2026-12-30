import Gln.AnabelianGeometry.TeichmullerForms.Theta.Span.PeakSections
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Span.PeakPolynomial

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Span
open Filter Finset ComplexConjugate
open scoped InnerProductSpace

variable {P X H G E : Type} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {π : P → X}

def forms (c : X → Patch π) (κ : P → P → ℂ) (γ : P → P → G) (k : ℕ) : Submodule ℂ (P → G → ℂ) where
  carrier := {f | IsHolomorphic c f ∧ (∃ B, ∀ x g, ‖f x g‖ ≤ B) ∧
    ∀ x y, π x = π y → ∀ g, f x g = κ x y ^ k * f y (γ x y * g)}
  zero_mem' := ⟨fun _ _ => differentiableOn_const 0, ⟨0, by simp⟩, by simp⟩
  add_mem' := fun ⟨a₁, ⟨_, a₂⟩, a₃⟩ ⟨b₁, ⟨_, b₂⟩, b₃⟩ => ⟨fun x g => (a₁ x g).add (b₁ x g),
    ⟨_, fun x g => norm_add_le_of_le (a₂ x g) (b₂ x g)⟩, fun x y h g => by simp [a₃ x y h, b₃ x y h, mul_add]⟩
  smul_mem' := fun t _ ⟨a₁, ⟨_, a₂⟩, a₃⟩ => ⟨fun x g => (a₁ x g).const_mul t,
    ⟨_, fun x g => norm_mul_le_of_le le_rfl (a₂ x g)⟩, fun x y h g => by simp [a₃ x y h, mul_left_comm]⟩

variable {c : X → Patch π} {κ : P → P → ℂ} {γ : P → P → G}

theorem forms_mul_le {k l : ℕ} : forms c κ γ k * forms c κ γ l ≤ forms c κ γ (k + l) :=
  Submodule.mul_le.2 fun _ ⟨a₁, ⟨_, a₂⟩, a₃⟩ _ ⟨b₁, ⟨_, b₂⟩, b₃⟩ => ⟨fun x g => (a₁ x g).mul (b₁ x g),
    ⟨_, fun x g => norm_mul_le_of_le (a₂ x g) (b₂ x g)⟩, fun x y h g => by
      simp only [Pi.mul_apply, a₃ x y h, b₃ x y h]; ring⟩

theorem pow_le_forms {V : Submodule ℂ (P → G → ℂ)} {k : ℕ} (h : V ≤ forms c κ γ k) :
    ∀ l, V ^ l ≤ forms c κ γ (k * l)
  | 0 => Submodule.one_le.2 ⟨fun _ _ => differentiableOn_const 1, ⟨1, by simp⟩, by simp⟩
  | l + 1 => (mul_le_mul' (pow_le_forms h l) h).trans forms_mul_le

structure HasBoundedMoment [Fintype G] (Θ : Submodule ℂ (P → G → ℂ)) (θ : P → G → E) (r : ℕ) (C : ℝ) : Prop where
  mem : ∀ w, (fun x g => ⟪w, θ x g⟫_ℂ) ∈ Θ
  unitary : ∀ x y g g' h, ⟪θ x (g * h), θ y (g' * h)⟫_ℂ = ⟪θ x g, θ y g'⟫_ℂ
  one_le : ∀ x g, 1 ≤ ‖θ x g‖
  moment : ∀ x₀ g₀ x, ∑ g, ‖⟪θ x₀ g₀, θ x g⟫_ℂ‖ ^ r ≤ C
  frame : ∀ x₀, ∃ e : P → ℂ, (fun x _ => e x) ∈ Θ ∧ e x₀ = 1 ∧ ∀ x, ‖e x‖ ≤ 2

theorem exists_fibre_peak (P : Type) {r : ℕ} (hr : r ≠ 0) {C : ℝ} (hC : 1 ≤ C) : ∃ N > 0, ∃ (R : ℕ), ∃ B ≥ 0,
    ∀ (G E : Type) [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (Θ : Submodule ℂ (P → G → ℂ)) (θ : P → G → E), HasBoundedMoment Θ θ r C → ∀ x₀ g₀,
      ∃ k : P → G → ℂ, (∀ h, (fun x g => k x (g * h)) ∈ Θ ^ R) ∧ (∀ x, ∑ g, ‖k x g‖ ≤ B) ∧
        ∀ a : G → ℂ, (∀ g, ‖a g‖ ≤ 2) → (∀ g, g ^ N = 1 → a (g₀ * g) = 1) →
          1 ≤ (∑ g, a g * conj (k x₀ g)).re := by
  obtain ⟨N, hN, m, c, hpeak⟩ := exists_peak_polynomial r (one_pos.trans_le hC)
  refine ⟨N, hN, r + m, C * ∑ j ∈ range m, ‖(c j : ℂ)‖ * (C ^ j * 2 ^ (m - j)), by positivity,
    fun G E _ _ _ _ Θ θ h x₀ g₀ => ?_⟩
  obtain ⟨e, he, he₀, he₂⟩ := h.frame x₀
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖θ x₀ g₀‖⁻¹ := ⟨_, rfl⟩
  let K (x g) : ℂ := t * t * ⟪θ x₀ g₀, θ x g⟫_ℂ
  have hK (x) : ∑ g, ‖K x g‖ ^ r ≤ C := le_trans (sum_le_sum fun g _ => by
    have : ‖(t : ℂ)‖ ≤ 1 := by simpa [ht] using inv_le_one_of_one_le₀ (h.one_le x₀ g₀)
    simp only [K, norm_mul]; grw [this, this]; simp) (h.moment x₀ g₀ x)
  have hK' (x g) : ‖K x g‖ ≤ C := le_of_pow_le_pow_left₀ hr (by positivity)
    (((single_le_sum (f := fun g => ‖K x g‖ ^ r) (fun _ _ => by positivity) (mem_univ g)).trans (hK x)).trans
      (le_self_pow₀ hC hr))
  refine ⟨fun x g => K x g ^ r * ∑ j ∈ range m, c j * (K x g ^ j * e x ^ (m - j)), fun b => ?_, fun x => ?_,
    fun a ha ha₁ => ?_⟩
  · have hb : (fun x g => K x (g * b)) ∈ Θ := by
      convert Θ.smul_mem (t * t : ℂ) (h.mem (θ x₀ (g₀ * b⁻¹))) using 1
      ext x g
      simp [K, ← h.unitary x₀ x _ g b]
    have hj (j) (hj : j ∈ range m) : (fun x g => K x (g * b)) ^ j * (fun x _ => e x) ^ (m - j) ∈ Θ ^ m := by
      rw [← pow_mul_pow_sub Θ (mem_range.1 hj).le]
      exact Submodule.mul_mem_mul (Θ.pow_mem_pow hb _) (Θ.pow_mem_pow he _)
    rw [pow_add]
    convert Submodule.mul_mem_mul (Θ.pow_mem_pow hb r) (Submodule.sum_smul_mem _ (fun j => (c j : ℂ)) hj) using 1
    ext; simp
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (hK x) (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun g _ => norm_mul_le_of_le (norm_pow _ _).le (norm_sum_le_of_le _ fun j _ => ?_)
    simp only [norm_mul, norm_pow]
    grw [hK', he₂]
  · have hu (g) : ⟪(t : ℂ) • θ x₀ (g₀ * 1), (t : ℂ) • θ x₀ (g₀ * g)⟫_ℂ = K x₀ (g₀ * g) := by
      simp only [K, inner_smul_left, inner_smul_right, mul_one, Complex.conj_ofReal, mul_assoc]
    have := hpeak G E (fun g => (t : ℂ) • θ x₀ (g₀ * g)) (fun g => ?_) (fun g b => ?_) ?_ (fun g => a (g₀ * g))
      (fun _ => ha _) ha₁
    · rw [← Equiv.sum_comp (.mulLeft g₀)]
      simp only [hu] at this
      simpa only [he₀, one_pow, mul_one, Equiv.coe_mulLeft] using this
    · rw [norm_smul, norm_eq_sqrt_re_inner (𝕜 := ℂ) (θ _ _), h.unitary, ← norm_eq_sqrt_re_inner]
      simp [ht, (one_pos.trans_le (h.one_le x₀ g₀)).ne']
    · simp only [inner_smul_left, inner_smul_right, ← mul_assoc g₀, h.unitary, mul_one]
    · simp only [hu]
      exact (Equiv.sum_comp (.mulLeft g₀) fun g => ‖K x₀ g‖ ^ r).trans_le (hK x₀)

theorem IsProjectiveEmbedding.exists_mem_mul_pow [CompactSpace X] {v : P → H} (h : IsProjectiveEmbedding c v)
    {r : ℕ} (hr : r ≠ 0) {C : ℝ} (hC : 1 ≤ C) (a : ℕ) : ∃ N > 0, ∃ R : ℕ, ∀ᶠ l in atTop,
    ∀ (G E : Type) [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (κ : P → P → ℂ)
      (γ : P → P → G) (V Θ : Submodule ℂ (P → G → ℂ)) (θ : P → G → E), V.FG → Θ.FG → V ≤ forms c κ γ a →
      Θ ≤ forms c κ γ 1 → (∀ w, (fun x _ => ⟪w, v x⟫_ℂ) ∈ V) → HasBoundedMoment Θ θ r C →
      ∀ f ∈ forms c κ γ (a * l + R), (∀ b, b ^ N = 1 → ∀ x g, f x (g * b) = f x g) → f ∈ V ^ l * Θ ^ R := by
  classical
  obtain ⟨N, hN, R, B, hB, hpeak⟩ := exists_fibre_peak P hr hC
  refine ⟨N, hN, R, (h.eventually_le (C := 4 ^ R * B) (by positivity)).mono ?_⟩
  intro l hl G E _ _ _ _ κ γ V Θ θ hV hΘ hVa hΘ₁ hv hθ f₀ hf₀ hinv
  obtain ⟨S, hS, hS₀⟩ : ∃ S : Subgroup G, (∀ b, b ^ N = 1 → b ∈ S) ∧ ∀ b ∈ S, ∀ x g, f₀ x (g * b) = f₀ x g :=
    ⟨{ carrier := {b | ∀ x g, f₀ x (g * b) = f₀ x g}
       one_mem' := by simp
       mul_mem' := fun h₁ h₂ x g => by rw [← mul_assoc, h₂, h₁]
       inv_mem' := fun h₁ x g => by rw [← h₁, inv_mul_cancel_right] }, hinv, fun _ => id⟩
  let M : Submodule ℂ (P → G → ℂ) := forms c κ γ (a * l + R) ⊓
    { carrier := {f | ∀ (b : S) x g, f x (g * b) = f x g}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun h₁ h₂ b x g => congrArg₂ (· + ·) (h₁ b x g) (h₂ b x g)
      smul_mem' := fun t _ h₁ b x g => congrArg (t * ·) (h₁ b x g) }
  have : FiniteDimensional ℂ ↥(V ^ l * Θ ^ R) := Module.Finite.iff_fg.2 ((hV.pow l).mul (hΘ.pow R))
  refine (hl G (V ^ l * Θ ^ R ⊓ M) M inferInstance inf_le_right (fun f hf => ⟨hf.1.1, hf.1.2.1⟩)
    (fun f hf x₀ g₀ h₁ h₂ => ?_) ⟨hf₀, fun b => hS₀ b b.2⟩).1
  obtain ⟨k₀, hk₀, hkB, hk₁⟩ := hpeak G E Θ θ hθ x₀ g₀
  have hfS : ∀ (b : S) x g, f x (g * b) = f x g := hf.2
  obtain ⟨k, hk, ek⟩ : ∃ k ∈ Θ ^ R, ∀ x g, k x g = 4 ^ R / Fintype.card S * ∑ b : S, k₀ x (g * b) :=
    ⟨_, Submodule.smul_mem _ (4 ^ R / Fintype.card S : ℂ) (sum_mem fun (b : S) (_ : b ∈ univ) => hk₀ b), by simp⟩
  have hkR := one_mul R ▸ pow_le_forms hΘ₁ R hk
  have hvl := V.pow_mem_pow (hv (direction (v x₀))) l
  refine ⟨k, hkR.1, fun x => ?_, ⟨Submodule.mul_mem_mul hvl hk,
    forms_mul_le (Submodule.mul_mem_mul (pow_le_forms hVa l hvl) hkR), fun b x g => ?_⟩, fun x hx => ?_⟩
  · have (b : S) : ∑ g, ‖k₀ x (g * b)‖ ≤ B := (Equiv.sum_comp (.mulRight b.1) fun g => ‖k₀ x g‖).trans_le (hkB x)
    simp only [ek, norm_mul, ← mul_sum]
    grw [sum_le_sum fun g _ => norm_sum_le univ fun b : S => k₀ x (g * b), sum_comm, sum_le_sum fun b _ => this b]
    simp [← mul_assoc]
  · simp only [Pi.mul_apply, Pi.pow_apply, ek, mul_assoc g]
    congr 2
    exact Equiv.sum_comp (.mulLeft b) fun b => k₀ x (g * b)
  have hκ : 1 ≤ ‖κ x x₀‖ * 2 := by
    obtain ⟨e, he, he₀, he₂⟩ := hθ.frame x
    have : e x = _ * e x₀ := (hΘ₁ he).2.2 x x₀ hx 1
    grw [← he₂ x₀, ← norm_mul, ← pow_one (κ x x₀), ← this, he₀, norm_one]
  have hκ₀ : κ x x₀ ≠ 0 := fun e => by norm_num [e] at hκ
  have hv₀ : (‖v x₀‖ : ℂ) ≠ 0 := by simp [h.ne_zero]
  have e₁ : ⟪direction (v x₀), v x⟫_ℂ = κ x x₀ ^ a * ‖v x₀‖ :=
    ((hVa (hv _)).2.2 x x₀ hx 1).trans (by simp [direction, sq, hv₀])
  have e₂ : ∑ g, f x g * conj (k x g) = κ x x₀ ^ (a * l) * (‖κ x x₀‖ ^ 2) ^ R * ∑ g, f x₀ g * conj (k x₀ g) := by
    rw [mul_sum, ← Complex.mul_conj']
    refine Fintype.sum_equiv (.mulLeft (γ x x₀)) _ _ fun g => ?_
    rw [hf.1.2.2 x x₀ hx, hkR.2.2 x x₀ hx, map_mul, map_pow, Equiv.coe_mulLeft]; ring
  have e₃ : ∑ g, f x₀ g * conj (k x₀ g) = 4 ^ R * ∑ g, f x₀ g * conj (k₀ x₀ g) := by
    have (b : S) : ∑ g, f x₀ g * conj (k₀ x₀ (g * b)) = ∑ g, f x₀ g * conj (k₀ x₀ g) :=
      Fintype.sum_equiv (.mulRight b.1) _ _ fun g => by simp [hfS]
    simp only [ek, map_mul, mul_left_comm (f x₀ _), ← mul_sum]
    simp only [map_sum, mul_sum _ _ (f x₀ _)]
    rw [sum_comm]
    simp [this, ← mul_assoc, map_ofNat]
  have := hk₁ (fun g => f x₀ g / ‖v x₀‖ ^ l)
    (fun g => by simpa using div_le_of_le_mul₀ (by positivity) zero_le_two (h₂ x₀ g))
    fun g hg => by simp [hfS ⟨g, hS g hg⟩, h₁, hv₀]
  refine (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := R) (one_le_pow₀ (n := 2) hκ)) this).trans_eq ?_
  rw [← Complex.re_ofReal_mul, e₁, e₂, e₃]
  congr 1
  simp only [div_mul_eq_mul_div, ← sum_div, mul_pow, pow_mul]
  push_cast; field_simp; norm_num; ring

end MainClauses.AnabelianReciprocity.Forms.Theta.Span

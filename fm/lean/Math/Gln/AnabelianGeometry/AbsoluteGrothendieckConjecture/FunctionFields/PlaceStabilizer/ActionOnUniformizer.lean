import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FiniteStabilizer

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

variable {M : Type} [Field M] [Algebra F M] [Algebra k M] [IsScalarTower k F M] (O : ValuationSubring M)

def congruentToConstant (x : M) (c : k) : Prop := O.valuation (x - algebraMap k M c) < 1

def stabilisesValuationRing (σ : M ≃ₐ[F] M) : Prop := ∀ z : M, z ∈ O ↔ σ z ∈ O

def actsByConstant (σ : M ≃ₐ[F] M) (s : M) (c : k) : Prop := congruentToConstant O (σ s / s) c

variable {O}

theorem algEquiv_fixes_constant (σ : M ≃ₐ[F] M) (c : k) : σ (algebraMap k M c) = algebraMap k M c := by
  rw [IsScalarTower.algebraMap_apply k F M, AlgEquiv.commutes]

theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem₂ (z : M) : O.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ O := by
  by_cases hz : z = 0
  · simp [hz]
  have hv : 0 < O.valuation z := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hz
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ hv]
  simp [hz]

theorem valuation_algebraMap_const_eq_one₅ (hk : ∀ c : k, algebraMap k M c ∈ O) {c : k} (hc : c ≠ 0) :
    O.valuation (algebraMap k M c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hk c)
  have h2 := (O.valuation_le_one_iff _).2 (hk c⁻¹)
  have h3 : O.valuation (algebraMap k M c) * O.valuation (algebraMap k M c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : O.ValueGroup) = _ := h3.symm
    _ ≤ O.valuation (algebraMap k M c) * 1 := mul_le_mul' le_rfl h2
    _ = _ := mul_one _

theorem congruentToConstant_valuation_le_one (hk : ∀ c : k, algebraMap k M c ∈ O) {x : M} {c : k} (h : congruentToConstant O x c) :
    O.valuation x ≤ 1 := by
  have : x = (x - algebraMap k M c) + algebraMap k M c := by ring
  rw [this]
  exact Valuation.map_add_le _ (le_of_lt h) ((O.valuation_le_one_iff _).2 (hk c))

theorem congruentToConstant_mul (hk : ∀ c : k, algebraMap k M c ∈ O) {x y : M} {c d : k} (hx : congruentToConstant O x c)
    (hy : congruentToConstant O y d) : congruentToConstant O (x * y) (c * d) := by
  unfold congruentToConstant at *
  have : x * y - algebraMap k M (c * d) =
      (x - algebraMap k M c) * y + algebraMap k M c * (y - algebraMap k M d) := by
    rw [map_mul]; ring
  rw [this]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    calc _ ≤ O.valuation (x - algebraMap k M c) * 1 := mul_le_mul' le_rfl (congruentToConstant_valuation_le_one hk hy)
      _ < 1 := by rw [mul_one]; exact hx
  · rw [map_mul]
    calc _ ≤ 1 * O.valuation (y - algebraMap k M d) :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 (hk c)) le_rfl
      _ < 1 := by rw [one_mul]; exact hy

theorem congruentToConstant_one : congruentToConstant O (1 : M) (1 : k) := by
  unfold congruentToConstant; rw [map_one, sub_self, map_zero]; exact zero_lt_one

theorem congruentToConstant_pow (hk : ∀ c : k, algebraMap k M c ∈ O) {x : M} {c : k} (h : congruentToConstant O x c) (n : ℕ) :
    congruentToConstant O (x ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using (congruentToConstant_one (O := O) (k := k))
  | succ n ih => rw [pow_succ, pow_succ]; exact congruentToConstant_mul hk ih h

theorem congruentToConstant_valuation_eq_one (hk : ∀ c : k, algebraMap k M c ∈ O) {x : M} {c : k} (hc : c ≠ 0) (h : congruentToConstant O x c) :
    O.valuation x = 1 := by
  have : x = algebraMap k M c + (x - algebraMap k M c) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left, valuation_algebraMap_const_eq_one₅ hk hc]
  rw [valuation_algebraMap_const_eq_one₅ hk hc]; exact h

theorem congruentToConstant_inv (hk : ∀ c : k, algebraMap k M c ∈ O) {x : M} {c : k} (hc : c ≠ 0) (h : congruentToConstant O x c) :
    x ≠ 0 ∧ congruentToConstant O x⁻¹ c⁻¹ := by
  have hv := congruentToConstant_valuation_eq_one hk hc h
  have hx : x ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
  refine ⟨hx, ?_⟩
  unfold congruentToConstant at *
  have : x⁻¹ - algebraMap k M c⁻¹ = -(x - algebraMap k M c) * x⁻¹ * algebraMap k M c⁻¹ := by
    have hc' : algebraMap k M c ≠ 0 := (_root_.map_ne_zero _).2 hc
    rw [map_inv₀]; field_simp; ring
  rw [this, map_mul, map_mul, Valuation.map_neg, map_inv₀, hv, inv_one, mul_one, valuation_algebraMap_const_eq_one₅ hk (inv_ne_zero hc),
    mul_one]
  exact h

theorem eq_of_congruentToConstant_algebraMap (hk : ∀ c : k, algebraMap k M c ∈ O) {c d : k} (h : congruentToConstant O (algebraMap k M c) d) :
    c = d := by
  by_contra hne
  unfold congruentToConstant at h
  rw [← map_sub, valuation_algebraMap_const_eq_one₅ hk (sub_ne_zero.2 hne)] at h
  exact lt_irrefl _ h

theorem valuation_lt_one_iff_of_stabilisesValuationRing {σ : M ≃ₐ[F] M} (hσ : stabilisesValuationRing O σ) (z : M) : O.valuation (σ z) < 1 ↔ O.valuation z < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₂, valuation_lt_one_iff_eq_zero_or_inv_not_mem₂]
  have h1 : (σ z)⁻¹ = σ z⁻¹ := (map_inv₀ σ z).symm
  have h0 : σ z = 0 ↔ z = 0 := map_eq_zero_iff σ σ.injective
  rw [h1, ← hσ z⁻¹, h0]

theorem congruentToConstant_map (hk : ∀ c : k, algebraMap k M c ∈ O) {σ : M ≃ₐ[F] M} (hσ : stabilisesValuationRing O σ) {x : M} {c : k}
    (h : congruentToConstant O x c) : congruentToConstant O (σ x) c := by
  unfold congruentToConstant at *
  rw [← algEquiv_fixes_constant σ c, ← map_sub, valuation_lt_one_iff_of_stabilisesValuationRing hσ]; exact h

theorem stabilisesValuationRing_inv {σ : M ≃ₐ[F] M} (hσ : stabilisesValuationRing O σ) : stabilisesValuationRing O σ⁻¹ := by
  intro z
  rw [hσ (σ⁻¹ z)]
  change _ ↔ σ (σ.symm z) ∈ O
  rw [AlgEquiv.apply_symm_apply]

theorem stabilisesValuationRing_mul {σ τ : M ≃ₐ[F] M} (hσ : stabilisesValuationRing O σ) (hτ : stabilisesValuationRing O τ) : stabilisesValuationRing O (σ * τ) := by
  intro z
  rw [hτ z, hσ (τ z)]; rfl

theorem acts_unit (hk : ∀ c : k, algebraMap k M c ∈ O) {σ : M ≃ₐ[F] M} (hσ : stabilisesValuationRing O σ) {u : M} {c : k}
    (hc : c ≠ 0) (hu : congruentToConstant O u c) : actsByConstant O σ u (1 : k) := by
  have h1 := congruentToConstant_map hk hσ hu
  have h2 := (congruentToConstant_inv hk hc hu).2
  have h3 := congruentToConstant_mul hk h1 h2
  rw [mul_inv_cancel₀ hc, ← div_eq_mul_inv] at h3
  unfold actsByConstant
  exact h3

theorem actsByConstant_mul (hk : ∀ c : k, algebraMap k M c ∈ O) {σ : M ≃ₐ[F] M} {s s' : M} {c c' : k}
    (h : actsByConstant O σ s c) (h' : actsByConstant O σ s' c') : actsByConstant O σ (s * s') (c * c') := by
  unfold actsByConstant at *
  rw [map_mul, mul_div_mul_comm]
  exact congruentToConstant_mul hk h h'

theorem actsByConstant_pow (hk : ∀ c : k, algebraMap k M c ∈ O) {σ : M ≃ₐ[F] M} {s : M} {c : k}
    (h : actsByConstant O σ s c) (n : ℕ) : actsByConstant O σ (s ^ n) (c ^ n) := by
  unfold actsByConstant at *
  rw [map_pow, ← div_pow]
  exact congruentToConstant_pow hk h n

theorem acts_comp (hk : ∀ c : k, algebraMap k M c ∈ O) {σ τ : M ≃ₐ[F] M} (hσ : stabilisesValuationRing O σ) {s : M}
    (hs : s ≠ 0) {c c' : k} (h1 : actsByConstant O σ s c) (h2 : actsByConstant O τ s c') : actsByConstant O (σ * τ) s (c * c') := by
  unfold actsByConstant at *
  have hσs : σ s ≠ 0 := (map_ne_zero_iff _ σ.injective).2 hs
  have heq : (σ * τ) s / s = σ (τ s / s) * (σ s / s) := by
    rw [map_div₀]
    change σ (τ s) / s = σ (τ s) / σ s * (σ s / s)
    rw [div_mul_div_comm, mul_comm (σ (τ s)) (σ s), mul_div_mul_left _ _ hσs]
  rw [heq, mul_comm c]
  exact congruentToConstant_mul hk (congruentToConstant_map hk hσ h2) h1

theorem acts_npow (hk : ∀ c : k, algebraMap k M c ∈ O) {σ : M ≃ₐ[F] M} (hσ : stabilisesValuationRing O σ) {s : M}
    (hs : s ≠ 0) {c : k} (h : actsByConstant O σ s c) (n : ℕ) : actsByConstant O (σ ^ n) s (c ^ n) := by
  induction n with
  | zero =>
    show congruentToConstant O ((σ ^ 0) s / s) (c ^ 0)
    rw [pow_zero, pow_zero, AlgEquiv.one_apply, div_self hs]; exact congruentToConstant_one
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact acts_comp hk hσ hs h ih

theorem actsByConstant_inv (hk : ∀ c : k, algebraMap k M c ∈ O) {σ : M ≃ₐ[F] M} (hσ : stabilisesValuationRing O σ) {s : M}
    (hs : s ≠ 0) {c : k} (hc : c ≠ 0) (h : actsByConstant O σ s c) : actsByConstant O σ⁻¹ s c⁻¹ := by
  unfold actsByConstant at *
  have h1 := congruentToConstant_map hk (stabilisesValuationRing_inv hσ) h
  have hinv : σ⁻¹ (σ s / s) = (σ⁻¹ s / s)⁻¹ := by
    rw [map_div₀]
    change σ.symm (σ s) / σ.symm s = _
    rw [AlgEquiv.symm_apply_apply, inv_div]
    rfl
  rw [hinv] at h1
  have h2 := (congruentToConstant_inv hk hc h1).2
  rwa [inv_inv] at h2

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

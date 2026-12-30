import Gln.AbelianVarieties.EllipticCurves.TateBadReductionPoints

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
variable {R A : Type*} [CommRing R] [CommRing A]

section Laws
variable {u r s t : A} {V W : WeierstrassCurve A}

lemma scales_iff : Scales u r s t V W ↔ (⟨1, r, s, t⟩ : VariableChange A) • V =
    ⟨u * W.a₁, u ^ 2 * W.a₂, u ^ 3 * W.a₃, u ^ 4 * W.a₄, u ^ 6 * W.a₆⟩ := by
  simp [Scales, variableChange_def, eq_comm]

lemma Scales.eq (h : Scales u r s t V W) : V = (⟨1, -r, -s, r * s - t⟩ : VariableChange A) •
    ⟨u * W.a₁, u ^ 2 * W.a₂, u ^ 3 * W.a₃, u ^ 4 * W.a₄, u ^ 6 * W.a₆⟩ := by
  rw [← scales_iff.1 h]
  ext <;> simp [variableChange_def] <;> ring

lemma Scales.Δ (h : Scales u r s t V W) : u ^ 12 * W.Δ = V.Δ := by
  rw [h.eq, variableChange_Δ]
  simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

lemma Scales.c₄ (h : Scales u r s t V W) : u ^ 4 * W.c₄ = V.c₄ := by
  rw [h.eq, variableChange_c₄]
  simp [WeierstrassCurve.c₄, b₂, b₄]
  ring

lemma Scales.b (h : Scales u r s t V W) :
    V.b₂ = u ^ 2 * W.b₂ - 12 * r ∧ V.b₄ = u ^ 4 * W.b₄ - r * u ^ 2 * W.b₂ + 6 * r ^ 2 ∧
    V.b₆ = u ^ 6 * W.b₆ - 2 * r * u ^ 4 * W.b₄ + r ^ 2 * u ^ 2 * W.b₂ - 4 * r ^ 3 ∧
    V.b₈ = u ^ 8 * W.b₈ - 3 * r * u ^ 6 * W.b₆ + 3 * r ^ 2 * u ^ 4 * W.b₄ - r ^ 3 * u ^ 2 * W.b₂ +
      3 * r ^ 4 := by
  rw [h.eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [variableChange_def, b₂, b₄, b₆, b₈] <;> ring

lemma Scales.monic (h : Scales u r s t V W) :
    r ^ 4 = V.b₄ * r ^ 2 + (u ^ 6 * W.b₆ + 2 * V.b₆) * r + (V.b₈ - u ^ 8 * W.b₈) := by
  linear_combination -h.b.2.2.2 - 2 * r * h.b.2.2.1 - r ^ 2 * h.b.2.1

lemma Scales.map (h : Scales u r s t V W) (g : A →+* R) :
    Scales (g u) (g r) (g s) (g t) (V.map g) (W.map g) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  apply_fun g at h₁ h₂ h₃ h₄ h₆
  simp_all [Scales, map_ofNat]

variable [IsDomain A] [IsIntegrallyClosed A]

lemma dvd_of_monic {u z : A} (hu : u ≠ 0) (a b c d : A)
    (h : z ^ 4 = a * u * z ^ 3 + b * u ^ 2 * z ^ 2 + c * u ^ 3 * z + d * u ^ 4) : u ∣ z := by
  have hu' : algebraMap A (FractionRing A) u ≠ 0 := by simpa using hu
  have : IsIntegral A (algebraMap A (FractionRing A) z / algebraMap A _ u) := by
    refine ⟨X ^ 4 - (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d), by monicity!, ?_⟩
    have := congrArg (algebraMap A (FractionRing A)) h
    simp [field] at this ⊢
    linear_combination this
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨y, IsFractionRing.injective A (FractionRing A) (by rw [map_mul, hy]; field_simp)⟩

lemma Scales.cancel {ς : A} (hς : ς ≠ 0) (h : Scales (ς * u) r s t
    ⟨ς * V.a₁, ς ^ 2 * V.a₂, ς ^ 3 * V.a₃, ς ^ 4 * V.a₄, ς ^ 6 * V.a₆⟩ W) :
    ∃ r₁ s₁ t₁, r = ς ^ 2 * r₁ ∧ s = ς * s₁ ∧ t = ς ^ 3 * t₁ ∧ Scales u r₁ s₁ t₁ V W := by
  obtain ⟨r, rfl⟩ := dvd_of_monic (pow_ne_zero 2 hς) (z := r) 0 V.b₄ (2 * V.b₆ + u ^ 6 * W.b₆)
    (V.b₈ - u ^ 8 * W.b₈) (by rw [h.monic]; simp only [b₄, b₆, b₈]; ring)
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  obtain ⟨s, rfl⟩ := dvd_of_monic hς (z := s) (-V.a₁) (V.a₂ + 3 * r - u ^ 2 * W.a₂) 0 0
    (by linear_combination s ^ 2 * h₂)
  obtain ⟨t, rfl⟩ := dvd_of_monic (pow_ne_zero 3 hς) (z := t) (-V.a₃ - r * V.a₁)
    (V.a₆ + r * V.a₄ + r ^ 2 * V.a₂ + r ^ 3 - u ^ 6 * W.a₆) 0 0 (by linear_combination t ^ 2 * h₆)
  exact ⟨r, s, t, rfl, rfl, rfl, mul_left_cancel₀ hς (by linear_combination h₁),
    mul_left_cancel₀ (pow_ne_zero 2 hς) (by linear_combination h₂),
    mul_left_cancel₀ (pow_ne_zero 3 hς) (by linear_combination h₃),
    mul_left_cancel₀ (pow_ne_zero 4 hς) (by linear_combination h₄),
    mul_left_cancel₀ (pow_ne_zero 6 hς) (by linear_combination h₆)⟩

lemma Scales.semistable_model_of_scaled {ς a₁ a₂ a₃ a₄ a₆ : A} (hς : ς ≠ 0)
    (h : Scales u r s t ⟨ς * a₁, ς ^ 2 * a₂, ς ^ 3 * a₃, ς ^ 4 * a₄, ς ^ 6 * a₆⟩ W)
    (hW : IsUnit W.Δ ∨ IsUnit W.c₄) : ∃ u₁ r₁ s₁ t₁, u = ς * u₁ ∧ r = ς ^ 2 * r₁ ∧ s = ς * s₁ ∧
      t = ς ^ 3 * t₁ ∧ Scales u₁ r₁ s₁ t₁ ⟨a₁, a₂, a₃, a₄, a₆⟩ W := by
  have e : Scales ς 0 0 0 ⟨ς * a₁, ς ^ 2 * a₂, ς ^ 3 * a₃, ς ^ 4 * a₄, ς ^ 6 * a₆⟩
    ⟨a₁, a₂, a₃, a₄, a₆⟩ := by simp [Scales]
  obtain ⟨u, rfl⟩ : ς ∣ u := hW.elim
    (fun h' => (IsIntegrallyClosed.pow_dvd_pow_iff (n := 12) (by simp)).1
      (h'.dvd_mul_right.1 ⟨_, h.Δ.trans e.Δ.symm⟩))
    fun h' => (IsIntegrallyClosed.pow_dvd_pow_iff (n := 4) (by simp)).1
      (h'.dvd_mul_right.1 ⟨_, h.c₄.trans e.c₄.symm⟩)
  obtain ⟨r, s, t, h⟩ := Scales.cancel (V := ⟨a₁, a₂, a₃, a₄, a₆⟩) hς h
  exact ⟨u, r, s, t, rfl, h⟩
end Laws

def Frame (f : R →+* A) (π : R) (V : WeierstrassCurve R) (u r s t ξ ς h : A) : Prop :=
  ς ^ 2 ∣ ξ ∧ ξ ∣ u ^ 2 ∧ ξ ∣ r ∧ ς ∣ s ∧ ξ * ς ∣ t ∧ ∃ i j k l m : ℕ,
    (π ^ i ∣ V.a₁ ∧ π ^ j ∣ V.a₂ ∧ π ^ k ∣ V.a₃ ∧ π ^ l ∣ V.a₄ ∧ π ^ m ∣ V.a₆) ∧
    (ς ∣ f π ^ i ∧ ς ^ 2 ∣ f π ^ j ∧ ξ * ς ∣ f π ^ k ∧ ξ * ς ^ 2 ∣ f π ^ l ∧ (ξ * ς) ^ 2 ∣ f π ^ m) ∧
    (ξ * ς) ^ 2 * h = m * f V.a₆ + l * r * f V.a₄ + j * r ^ 2 * f V.a₂ - k * t * f V.a₃ -
      i * r * t * f V.a₁

structure Disc [IsLocalRing A] (f : R →+* A) (π : R) (Φ : A) (θ : A[X])
    (J : A → AddSubgroup A[X]) : Prop where
  mul {c d p q} : p ∈ J c → q ∈ J d → p * q ∈ J (c * d)
  mono {c d} : c ∣ d → J d ≤ J c
  const (a) : C (f a) ∈ J 1
  pi : C (f π) * (1 - C Φ * θ) ∈ J (f π)
  zero : θ.coeff 0 = 0
  small : Φ ∈ maximalIdeal A
  approx {c p} : p ∈ J c → ∃ q q', q.map (residue A) = 0 ∧ q'.map (residue A) = 0 ∧
    p = C (p.coeff 0) * (1 + q) + C (c * Φ) * q'

end Map

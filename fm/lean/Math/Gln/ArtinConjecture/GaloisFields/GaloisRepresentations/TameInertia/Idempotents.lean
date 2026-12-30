import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.TameInertia.SmallElements
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.TameGeneratorCongruence₂
variable {p : ℕ} [Fact p.Prime]

section ring
variable {R : Type} [Ring R]

theorem k1 (M N e g : R) (hEM : e * M = M * e) (hGN : g * N = N * g) :
    M * (e * g) - e * g * N = e * (M - N) * g := by
  have h1 : M * (e * g) = e * M * g := by rw [← mul_assoc, ← hEM]
  have h2 : e * g * N = e * N * g := by rw [mul_assoc, hGN, ← mul_assoc]
  rw [h1, h2, mul_sub, sub_mul]

theorem k2 (e D X : R) (hE : e * e = e) : (1 - (e + e) + D) * (e * X) = -(e * X) + D * (e * X) := by
  have : (1 - (e + e) + D) * e = -e + D * e := by
    rw [add_mul, sub_mul, add_mul, hE, one_mul]; abel
  rw [← mul_assoc, this, add_mul, neg_mul, mul_assoc]

theorem k3 (f D X : R) (hF : f * f = f) : X * (1 - f) * (1 - (f + f) + D) = X * (1 - f) + X * (1 - f) * D := by
  have : (1 - f) * (1 - (f + f) + D) = (1 - f) + (1 - f) * D := by
    have h0 : (1 - f) * f = 0 := by rw [sub_mul, one_mul, hF, sub_self]
    rw [mul_add, mul_sub, mul_one, mul_add, h0, add_zero]; abel
  rw [mul_assoc, this, mul_add, mul_assoc]

theorem k4 (e D X : R) (hE : e * e = e) : (1 - (e + e) + D) * ((1 - e) * X) = (1 - e) * X + D * ((1 - e) * X) := by
  have : (1 - (e + e) + D) * (1 - e) = (1 - e) + D * (1 - e) := by
    have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hE, sub_self]
    rw [add_mul, sub_mul, add_mul, one_mul, h0, add_zero]; abel
  rw [← mul_assoc, this, add_mul, mul_assoc]

theorem k5 (f D X : R) (hF : f * f = f) : X * f * (1 - (f + f) + D) = -(X * f) + X * f * D := by
  have : f * (1 - (f + f) + D) = -f + f * D := by
    rw [mul_add, mul_sub, mul_one, mul_add, hF]; abel
  rw [mul_assoc, this, mul_add, mul_neg, mul_assoc]

end ring

section mat
variable {A : Type} [CommRing A] {k : ℕ}

def EntriesMemIdeal₄ (I : Ideal A) (X : Matrix (Fin k) (Fin k) A) : Prop := ∀ a b, X a b ∈ I

variable {I : Ideal A}
theorem im_mul_left (L : Matrix (Fin k) (Fin k) A) {X : Matrix (Fin k) (Fin k) A} (h : EntriesMemIdeal₄ I X) : EntriesMemIdeal₄ I (L * X) :=
  fun a b => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ (h c b)
theorem im_mul_right {X : Matrix (Fin k) (Fin k) A} (L : Matrix (Fin k) (Fin k) A) (h : EntriesMemIdeal₄ I X) : EntriesMemIdeal₄ I (X * L) :=
  fun a b => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_right _ _ (h a c)
theorem im_sub {X Z : Matrix (Fin k) (Fin k) A} (h : EntriesMemIdeal₄ I X) (h' : EntriesMemIdeal₄ I Z) : EntriesMemIdeal₄ I (X - Z) :=
  fun a b => by rw [Matrix.sub_apply]; exact sub_mem (h a b) (h' a b)
theorem im_neg {X : Matrix (Fin k) (Fin k) A} (h : EntriesMemIdeal₄ I X) : EntriesMemIdeal₄ I (-X) :=
  fun a b => by rw [Matrix.neg_apply]; exact neg_mem (h a b)
theorem im_congr {X Z : Matrix (Fin k) (Fin k) A} (e : X = Z) (h : EntriesMemIdeal₄ I X) : EntriesMemIdeal₄ I Z := e ▸ h
end mat

section
variable {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A] {k : ℕ}

theorem small_matrix_neg {D : Matrix (Fin k) (Fin k) A} (h : ∀ a b, HasSmallResidue E (D a b)) : ∀ a b, HasSmallResidue E ((-D) a b) :=
  fun a b => by rw [Matrix.neg_apply]; exact small_neg₃ (h a b)

theorem proj_eta (h2 : ‖(2 : Ql p)‖ = 1) (η : A) (M N₀ E₁ F₀ D₁ D₂ : Matrix (Fin k) (Fin k) A)
    (Y : GL (Fin k) A) (hE : E₁ * E₁ = E₁) (hEM : E₁ * M = M * E₁) (hM : M = 1 - (E₁ + E₁) + D₁)
    (hD₁ : ∀ a b, HasSmallResidue E (D₁ a b)) (hF : F₀ * F₀ = F₀) (hFN : F₀ * N₀ = N₀ * F₀)
    (hN : N₀ = 1 - (F₀ + F₀) + D₂) (hD₂ : ∀ a b, HasSmallResidue E (D₂ a b))
    (hMN : EntriesMemIdeal₄ (Ideal.span {η}) (M - Y.val * N₀ * (Y⁻¹).val)) :
    EntriesMemIdeal₄ (Ideal.span {η}) (E₁ - Y.val * F₀ * (Y⁻¹).val) := by
  set Yv := Y.val
  set Yi := (Y⁻¹).val
  have hYi : Yi * Yv = 1 := Units.inv_mul Y
  have hYv : Yv * Yi = 1 := Units.mul_inv Y
  set F := Yv * F₀ * Yi with hFdef
  set N := Yv * N₀ * Yi with hNdef
  set D₃ := Yv * D₂ * Yi with hD₃
  have hFF : F * F = F := by
    rw [hFdef, show Yv * F₀ * Yi * (Yv * F₀ * Yi) = Yv * F₀ * (Yi * Yv) * F₀ * Yi by noncomm_ring, hYi,
      mul_one, mul_assoc Yv F₀ F₀, hF]
  have hFN' : F * N = N * F := by
    rw [hFdef, hNdef, show Yv * F₀ * Yi * (Yv * N₀ * Yi) = Yv * F₀ * (Yi * Yv) * N₀ * Yi by noncomm_ring,
      show Yv * N₀ * Yi * (Yv * F₀ * Yi) = Yv * N₀ * (Yi * Yv) * F₀ * Yi by noncomm_ring, hYi, mul_one, mul_one,
      mul_assoc Yv F₀ N₀, hFN, ← mul_assoc]
  have hN' : N = 1 - (F + F) + D₃ := by
    rw [hNdef, hN, hFdef, hD₃]
    rw [show Yv * (1 - (F₀ + F₀) + D₂) * Yi = Yv * Yi - (Yv * F₀ * Yi + Yv * F₀ * Yi) + Yv * D₂ * Yi by noncomm_ring, hYv]
  have hMN' : EntriesMemIdeal₄ (Ideal.span {η}) (M - N) := hMN
  have hD₃Y : D₃ * Yv = Yv * D₂ := by rw [hD₃, mul_assoc, hYi, mul_one]
  have hu : EntriesMemIdeal₄ (Ideal.span {η}) (E₁ * (1 - F)) := by
    set u := E₁ * (1 - F) with hudef
    have e1 : M * u - u * N = E₁ * (M - N) * (1 - F) := k1 M N E₁ (1 - F) hEM (by rw [mul_sub, sub_mul, mul_one, one_mul, hFN'])
    have e2 : M * u = -u + D₁ * u := by rw [hM]; exact k2 E₁ D₁ _ hE
    have e3 : u * N = u + u * D₃ := by rw [hN', hudef]; exact k3 F D₃ E₁ hFF
    set w := u * Yv with hw
    have hwI : EntriesMemIdeal₄ (Ideal.span {η}) (w + w - D₁ * w - w * (-D₂)) := by
      have : w + w - D₁ * w - w * (-D₂) = -((M * u - u * N) * Yv) := by
        rw [e2, e3, hw, mul_neg, mul_assoc u Yv D₂, ← hD₃Y, ← mul_assoc]; noncomm_ring
      rw [this, e1]
      exact im_neg (im_mul_right _ (im_mul_right _ (im_mul_left _ hMN')))
    have hw0 := mem_span_of_nakayama h2 η w D₁ (-D₂) hD₁ (small_matrix_neg hD₂) hwI
    have : u = w * Yi := by rw [hw, mul_assoc, hYv, mul_one]
    rw [this]
    exact im_mul_right _ hw0
  have hv : EntriesMemIdeal₄ (Ideal.span {η}) ((1 - E₁) * F) := by
    set v := (1 - E₁) * F with hvdef
    have e1 : M * v - v * N = (1 - E₁) * (M - N) * F :=
      k1 M N (1 - E₁) F (by rw [sub_mul, mul_sub, one_mul, mul_one, hEM]) hFN'
    have e2 : M * v = v + D₁ * v := by rw [hM]; exact k4 E₁ D₁ _ hE
    have e3 : v * N = -v + v * D₃ := by rw [hN', hvdef]; exact k5 F D₃ (1 - E₁) hFF
    set w := v * Yv with hw
    have hwI : EntriesMemIdeal₄ (Ideal.span {η}) (w + w - (-D₁) * w - w * D₂) := by
      have : w + w - (-D₁) * w - w * D₂ = (M * v - v * N) * Yv := by
        rw [e2, e3, hw, mul_assoc v Yv D₂, ← hD₃Y, ← mul_assoc]; noncomm_ring
      rw [this, e1]
      exact im_mul_right _ (im_mul_right _ (im_mul_left _ hMN'))
    have hw0 := mem_span_of_nakayama h2 η w (-D₁) D₂ (small_matrix_neg hD₁) hD₂ hwI
    have : v = w * Yi := by rw [hw, mul_assoc, hYv, mul_one]
    rw [this]
    exact im_mul_right _ hw0
  have : E₁ - F = E₁ * (1 - F) - (1 - E₁) * F := by noncomm_ring
  show EntriesMemIdeal₄ _ (E₁ - F)
  rw [this]
  exact im_sub hu hv

end
end ArtinGaloisProofs.TameGeneratorCongruence₂

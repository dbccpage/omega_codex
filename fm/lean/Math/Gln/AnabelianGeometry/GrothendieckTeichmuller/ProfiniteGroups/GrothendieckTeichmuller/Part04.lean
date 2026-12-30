import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
variable {G : Type} [Group G] {φ : G → G → G} {μ : G → G}

namespace IsAssociatorOperation
variable (o : IsAssociatorOperation φ μ)
include o
theorem sf {g a b a' b' : G} (h : g * a = a' * g) (k : g * b = b' * g) :
    g * φ a b = φ a' b' * g := by
  have := o.cf g a b
  rw [h, k, mul_inv_cancel_right, mul_inv_cancel_right] at this
  rw [this]; group
theorem sm {g a a' : G} (h : g * a = a' * g) : g * μ a = μ a' * g := by
  have := o.cm g a
  rw [h, mul_inv_cancel_right] at this
  rw [this]; group
theorem kf {g a b : G} (h : Commute g a) (k : Commute g b) : Commute g (φ a b) := o.sf h k
theorem km {g a : G} (h : Commute g a) : Commute g (μ a) := o.sm h
theorem sl {g a a' : G} (h : g * a = a' * g) : g * lm μ a = lm μ a' * g := by
  have := o.sm h
  unfold lm
  calc _ = (g * μ a) * μ a * a := by group
    _ = μ a' * (g * μ a) * a := by nth_rw 1 [this]; group
    _ = μ a' * μ a' * (g * a) := by rw [this]; group
    _ = _ := by rw [h]; group
theorem m1 : μ 1 = 1 := by
  have := o.mul 1 1 (Commute.refl _)
  rw [mul_one] at this
  exact left_eq_mul.1 this
theorem mi (a : G) : μ a⁻¹ = (μ a)⁻¹ := by
  have := o.mul a⁻¹ a (Commute.refl a).inv_left
  rw [inv_mul_cancel, o.m1] at this
  exact eq_inv_of_mul_eq_one_left this.symm
theorem swap_eq_inv (a b : G) : φ b a = (φ a b)⁻¹ := eq_inv_of_mul_eq_one_right (o.two a b)
theorem l1 (s : G) : lm μ s = μ (s ^ 2) * s := by rw [pow_two, o.mul s s (Commute.refl _)]; rfl
theorem l2 (s : G) : lm μ s = s * μ (s ^ 2) := by
  rw [o.l1]; exact (o.km ((Commute.refl s).pow_right 2)).symm
theorem hex {x y w c : G} (h : x * y * w = c) (hx : Commute c x) (hy : Commute c y) :
    μ y * φ x y * μ x = φ w y * (μ w)⁻¹ * μ c * φ x w := by
  have hz : w = (x * y)⁻¹ * c := by rw [← h]; group
  have cz : Commute c (x * y)⁻¹ := (hx.mul_right hy).inv_right
  have e1 : φ w y = φ (x * y)⁻¹ y := by
    simpa [hz] using o.drop (x * y)⁻¹ y c 1 cz hy (.one_left _) (.one_left _) (.one_right _)
  have e2 : φ x w = φ x (x * y)⁻¹ := by
    simpa [hz] using o.drop x (x * y)⁻¹ 1 c (.one_left _) (.one_left _) hx cz (.one_left _)
  have e3 : μ w = μ c * μ (x * y)⁻¹ := by rw [hz, ← cz.eq, o.mul _ _ cz]
  have := o.three x y
  rw [e1, e2, e3, o.swap_eq_inv y (x * y)⁻¹, o.swap_eq_inv (x * y)⁻¹ x]
  generalize (x * y)⁻¹ = z at *
  calc _ = (φ z x * μ z * φ y z)⁻¹ * (φ z x * μ z * φ y z * μ y * φ x y * μ x) := by group
    _ = _ := by rw [this]; group
theorem half {v s : G} (hv : Commute (v * s * v * s) v) (hs : Commute (v * s * v * s) s) :
    tA φ μ v s * μ v = (μ v)⁻¹ * μ (v * s * v * s) * s * φ v (s⁻¹ * v * s) := by
  have h := o.hex (x := v) (y := s ^ 2) (w := s⁻¹ * v * s) (c := v * s * v * s)
    (by rw [pow_two]; group) hv (hs.pow_right 2)
  have a : s * (s⁻¹ * v * s) = v * s := by group
  have e1 := o.sf a ((Commute.refl s).pow_right 2).eq
  have e2 := o.sm a
  have e3 := (o.km hs.symm).eq
  unfold tA
  rw [o.l2]
  generalize s⁻¹ * v * s = w at *
  generalize v * s * v * s = c at *
  generalize s ^ 2 = y at *
  calc _ = (φ v y)⁻¹ * s * (μ y * φ v y * μ v) := by group
    _ = (φ v y)⁻¹ * (s * φ w y) * (μ w)⁻¹ * μ c * φ v w := by rw [h]; group
    _ = (μ v)⁻¹ * (μ v * s) * (μ w)⁻¹ * μ c * φ v w := by rw [e1]; group
    _ = (μ v)⁻¹ * (s * μ c) * φ v w := by rw [← e2]; group
    _ = _ := by rw [e3]; group
end IsAssociatorOperation

theorem dy : BraidActionFact1 := by
  intro G _ φ μ o v s r
  have hv : Commute (v * s * v * s) v := by
    show _ = v * (v * s * v * s)
    nth_rw 2 [r]; group
  have hs : Commute (v * s * v * s) s := by
    show _ = s * (v * s * v * s)
    nth_rw 1 [r]; group
  have h1 := o.half hv hs
  have hw : s ^ 2 * v * (s * v * s⁻¹) = v * s * v * s := by
    calc _ = s * (s * v * s * v) * s⁻¹ := by rw [pow_two]; group
      _ = _ := by rw [← r, ← hs.eq]; group
  have h := o.hex hw (hs.pow_right 2) hv
  have a : s * v = (s * v * s⁻¹) * s := by group
  have e1 := o.sf ((Commute.refl s).pow_right 2).eq a
  have e2 := o.sm a
  have e3 := (o.km hs.symm).eq
  have b : v * (s * v * s⁻¹) = (s⁻¹ * v * s) * v := by
    calc _ = s⁻¹ * (s * v * s * v) * s⁻¹ := by group
      _ = _ := by rw [← r]; group
  have e4 := o.sf (rfl : v * v = v * v) b
  have e5 : μ (s * v * s) = (μ v)⁻¹ * μ (v * s * v * s) := by
    rw [← o.mi, ← o.mul _ _ hv.symm.inv_left]; congr 1; group
  have e6 := (o.km (Commute.refl (s * v * s))).eq
  have e7 := (o.km (Commute.refl v)).eq
  have h2 : μ v * tA φ μ v s = φ (s * v * s⁻¹) v * s * μ (s * v * s) := by
    unfold tA
    rw [o.l1, ← o.swap_eq_inv, e5]
    generalize s * v * s⁻¹ = w at *
    generalize v * s * v * s = c at *
    generalize s ^ 2 = y at *
    calc _ = (μ v * φ y v * μ y) * s * φ v y := by group
      _ = φ w v * (μ w)⁻¹ * μ c * (φ y w * s) * φ v y := by rw [h]; group
      _ = φ w v * (μ w)⁻¹ * (μ c * s) := by rw [← e1, o.swap_eq_inv y v]; group
      _ = φ w v * (μ w)⁻¹ * (s * μ v) * (μ v)⁻¹ * μ c := by rw [← e3]; group
      _ = _ := by rw [e2]; group
  rw [← e5] at h1
  unfold lm
  calc _ = (tA φ μ v s * μ v) * (μ v * v) * tA φ μ v s := by group
    _ = (tA φ μ v s * μ v) * v * (μ v * tA φ μ v s) := by rw [← e7]; group
    _ = μ (s * v * s) * s * (φ v (s⁻¹ * v * s) * v) * φ (s * v * s⁻¹) v * s * μ (s * v * s) := by
      rw [h1, h2]; simp only [mul_assoc]
    _ = μ (s * v * s) * (s * v * s * μ (s * v * s)) := by
      rw [← e4, o.swap_eq_inv v]; simp only [mul_assoc, mul_inv_cancel_left]
    _ = _ := by rw [e6]; simp only [mul_assoc]

theorem commute_mul_sq_mul_of_braid {s t : G} (r : s * t * s = t * s * t) : Commute s (t * s ^ 2 * t) := by
  show s * _ = _ * s
  calc _ = (s * t * s) * s * t := by rw [pow_two]; group
    _ = t * s * (t * s * t) := by rw [r]; group
    _ = _ := by rw [← r, pow_two]; group

theorem d1 : D1 := by
  intro G _ φ μ o s t r
  have c1 := commute_mul_sq_mul_of_braid r
  have e0 : s ^ 2 * t * s ^ 2 * t = (s * t * s) * (s * t * s) := by
    calc _ = s * (s * (t * s ^ 2 * t)) := by rw [pow_two]; group
      _ = _ := by rw [c1.eq, pow_two]; group
  have a1 : s * t * s * s = t * (s * t * s) := by nth_rw 1 [r]; group
  have a2 : s * t * s * t = s * (s * t * s) := by nth_rw 2 [r]; group
  have hs : Commute (s ^ 2 * t * s ^ 2 * t) s := by
    show _ * s = s * _
    rw [e0, mul_assoc, a1, ← mul_assoc, a2]; group
  have ht : Commute (s ^ 2 * t * s ^ 2 * t) t := by
    show _ * t = t * _
    rw [e0, mul_assoc, a2, ← mul_assoc, a1]; group
  have h := o.half (hs.pow_right 2) ht
  have b1 : s * t * s ^ 2 = t ^ 2 * (s * t) := by
    calc _ = s * t * s * s := by rw [pow_two]; group
      _ = _ := by rw [a1, r, pow_two]; group
  have b2 : s * t * (t⁻¹ * s ^ 2 * t) = s ^ 2 * (s * t) := by group
  have e1 := o.sf b1 b2
  have k : Commute (μ (s ^ 2 * t * s ^ 2 * t)) s := (o.km hs.symm).symm
  have k' : Commute (μ (s ^ 2 * t * s ^ 2 * t)) t := (o.km ht.symm).symm
  have kB : Commute (μ (s ^ 2 * t * s ^ 2 * t)) (tA φ μ (s ^ 2) t) := by
    have := o.kf (k.pow_right 2) (k'.pow_right 2)
    exact (this.inv_right.mul_right (o.sl k'.eq)).mul_right this
  have e2 := o.sl a1
  have e3 : tA φ μ (s ^ 2) t * φ (t ^ 2) (s ^ 2) = φ (t ^ 2) (s ^ 2) * lm μ t := by
    unfold tA; rw [o.swap_eq_inv (s ^ 2)]; simp only [mul_inv_cancel_right]
  have l1 := o.l1 s
  have l2 := o.l2 s
  generalize μ (s ^ 2 * t * s ^ 2 * t) = c at *
  generalize tA φ μ (s ^ 2) t = B at *
  generalize φ (t ^ 2) (s ^ 2) = f at *
  generalize φ (s ^ 2) (t⁻¹ * s ^ 2 * t) = g at *
  generalize μ (s ^ 2) = x at *
  have E : lm μ s * B * lm μ s = c * f * (s * t * s) := by
    calc _ = s * x * (B * x) * s := by nth_rw 1 [l2]; rw [l1]; group
      _ = (s * c) * t * g * s := by rw [h]; group
      _ = c * (s * t * g) * s := by rw [← k.eq]; group
      _ = _ := by rw [e1]; group
  apply mul_right_cancel (b := lm μ s)
  calc _ = c * f * (s * t * s * lm μ s) := by rw [E]; group
    _ = c * (f * lm μ t) * (s * t * s) := by rw [e2]; group
    _ = (c * B) * f * (s * t * s) := by rw [← e3]; group
    _ = B * (c * f * (s * t * s)) := by rw [kB.eq]; group
    _ = _ := by rw [← E]; group

theorem d2 : BraidActionImplication1 := by
  intro d G _ φ μ o v s t ⟨r, c, b⟩ p
  have h := d G φ μ o s t b
  have hs : Commute s (v * s * v * s) := by
    show s * (v * s * v * s) = _
    nth_rw 2 [r]; group
  have kA := (o.sl (o.kf c.symm (commute_mul_sq_mul_of_braid b.symm)).symm.eq)
  have kD := (o.sl (o.kf (hs.mul_right ((Commute.refl s).pow_right 2).inv_right) (commute_mul_sq_mul_of_braid b)).symm.eq)
  unfold PentagonRelation at p
  unfold tA at *
  generalize φ v (s * t ^ 2 * s) = A at *
  generalize φ (s * v * s) (t ^ 2) = B at *
  generalize φ (s ^ 2) (t ^ 2) = C at *
  generalize φ (v * s * v * s * (s ^ 2)⁻¹) (t * s ^ 2 * t) = D at *
  generalize φ v (s ^ 2) = H at *
  generalize lm μ s = S at *
  generalize lm μ t = T at *
  have e1 : H⁻¹ * S * H = (D * H)⁻¹ * S * (D * H) := by
    calc _ = (D * H)⁻¹ * (D * S) * H := by group
      _ = _ := by rw [kD]; group
  have e2 : B⁻¹ * T * B = (D * H)⁻¹ * (C⁻¹ * T * C) * (D * H) := by
    calc _ = (A * B)⁻¹ * (A * T) * B := by group
      _ = (A * B)⁻¹ * T * (A * B) := by rw [kA]; group
      _ = _ := by rw [p]; group
  rw [e1, e2]
  generalize C⁻¹ * T * C = U at *
  calc _ = (D * H)⁻¹ * (S * U * S) * (D * H) := by group
    _ = _ := by rw [h]; group

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

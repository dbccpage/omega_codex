import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.Defs

noncomputable section
namespace FormsAsCovers.Summit.Height
open scoped PowerSeries Ring TensorProduct
open PowerSeries (X coeff)
open Finset
open MvPolynomial (aeval pderiv)
variable {C A C' A' ι σ : Type} [CommRing C] [CommRing A] [CommRing C'] [CommRing A'] [Fintype ι] {j : ℕ}

theorem map_inverse (π : A →+* A') {x : A} (h : IsUnit x) : π x⁻¹ʳ = (π x)⁻¹ʳ :=
  (h.map π).mul_left_cancel (by rw [← map_mul, Ring.mul_inverse_cancel _ h, Ring.mul_inverse_cancel _ (h.map π), map_one])

theorem isUnit_series {F : A⟦X⟧} (h : F.constantCoeff = 1) : IsUnit F := PowerSeries.isUnit_iff_constantCoeff.2 (h ▸ isUnit_one)

@[simp] theorem constantCoeff_lin (x : A) : (lin x).constantCoeff = 1 := by simp [lin]
@[simp] theorem lin_zero : lin (0 : A) = 1 := by simp [lin]
@[simp] theorem isUnit_lin (x : A) : IsUnit (lin x) := isUnit_series (by simp)
@[simp] theorem map_lin (π : A →+* A') (x : A) : (lin x).map π = lin (π x) := by simp [lin]

theorem lin_mul (x : A) : lin x * (lin x)⁻¹ʳ = 1 := Ring.mul_inverse_cancel _ (isUnit_lin x)

section
variable {F : Type} [FunLike F C C'] [RingHomClass F C C'] (m : Monad C ι) (φ : F)

@[simp] theorem Monad.map_a : (m.map φ).a = φ m.a := by simp [a, Matrix.trace]
@[simp] theorem Monad.map_b : (m.map φ).b = φ m.b := by simp [b, Matrix.trace]

end

section
variable {φ : C →+* C'} {π : A →+* A'} {c : C → A} {c' : C' → A'} (comm : ∀ f, π (c f) = c' (φ f))
include comm

theorem map_lift (n F) : (lift c n F).map π = lift c' (π n) (F.map φ) := by ext; simp [lift, comm]

theorem Monad.map_green (m : Monad C ι) (ξ n g k) : π (m.green c ξ n g k) = (m.map φ).green c' (π ξ) (π n) (φ g) (φ k) := by simp [green, mixed, comm]

end

variable [Algebra ℂ C] [Algebra ℂ A] [Algebra ℂ C'] [Algebra ℂ A']

@[simp] theorem logLin_zero : logLin (0 : A) = 0 := by ext (_ | _) <;> simp [logLin]
@[simp] theorem map_logLin (π : A →ₐ[ℂ] A') (x : A) : (logLin x).map π = logLin (π x) := by ext; simp [logLin]
@[simp] theorem map_harmonic (π : A →ₐ[ℂ] A') (z ξ η : A) : (harmonic z ξ η).map π = harmonic (π z) (π ξ) (π η) := by simp [harmonic, map_inverse]

theorem map_chern (π : A →ₐ[ℂ] A') (z ξ η σ : A) : (chern z ξ η σ).map π = chern (π z) (π ξ) (π η) (π σ) := by
  rw [chern, map_mul, map_inverse _ (isUnit_series (by simp))]; simp [chern]

theorem Monad.isUnit_denominator (m : Monad C ι) (c : C → A) (ξ η n) : IsUnit (m.denominator c ξ η n) := isUnit_series (by simp [denominator])

theorem Monad.map_chern (m : Monad C ι) (φ : C →ₐ[ℂ] C') (π : A →ₐ[ℂ] A') {c : C → A} (c' : C' → A') (comm : ∀ f, π (c f) = c' (φ f)) (ξ η n) :
    (m.chern c ξ η n).map π = (m.map φ).chern c' (π ξ) (π η) (π n) := by
  have lifts := map_lift (φ := φ) (π := π) (c := c) (c' := c') comm n
  have e : (m.map PowerSeries.C).map (PowerSeries.map (φ : C →+* C')) = (m.map φ).map PowerSeries.C := by simp [map, Function.comp_def]
  rw [chern, map_mul, map_inverse _ (m.isUnit_denominator ..)]
  simp [chern, denominator, comm, lifts, map_green lifts, e, map_inverse]

omit [Fintype ι] in
@[simp] theorem Monad.map_eval (m : Monad C ι) : free.map m.eval = m := by cases m; simp only [map, free, eval]; congr <;> (try ext) <;> simp

theorem Monad.aeval_poly (m : Monad C ι) (c : C → A) (ξ η n : A) : aeval (Sum.elim (c ∘ m.eval) ![ξ, η, n]) (poly ι j) = coeff j (m.chern c ξ η n) := by
  simpa [poly] using congr(coeff j $(free.map_chern m.eval (aeval (Sum.elim (c ∘ m.eval) ![ξ, η, n])) (c := fun f => .X (.inl f)) c (by simp) (.X (.inr 0)) (.X (.inr 1)) (.X (.inr 2))))

theorem aeval_chern (u : Fin 4 ⊕ Bool × ι × ι → A) : aeval u (chernPoly ι j) =
    coeff j (lin (u (.inl 3)) * chern (u (.inl 0)) (u (.inl 1)) (u (.inl 2)) (∑ i, ∑ j, u (.inr (false, i, j)) * u (.inr (true, j, i)))) := by
  refine (PowerSeries.coeff_map (RingHomClass.toRingHom (aeval (R := ℂ) u)) ..).symm.trans ?_
  rw [map_mul, map_chern]; simp

omit [CommRing C] [Algebra ℂ C] in
theorem aeval_chernPoly (c : C → A) (z ξ η ν : A) (M N : Matrix ι ι C) :
    aeval (Sum.elim ![z, ξ, η, ν] fun v => c (cond v.1 N M v.2.1 v.2.2)) (chernPoly ι j) = coeff j (lin ν * chern z ξ η (mixed c M N)) := aeval_chern _

section
variable (u v : σ → A)

theorem fst_aeval (Φ : MvPolynomial σ ℂ) : (aeval (fun i => (.inl (u i) + .inr (v i) : DualNumber A)) Φ).fst = aeval u Φ :=
  (MvPolynomial.comp_aeval_apply _ (TrivSqZeroExt.fstHom ℂ A A) Φ).trans (by simp)

theorem tangent_eq (Φ : MvPolynomial σ ℂ) {s : Finset σ} (h : Φ.vars ⊆ s) : tangent u v Φ = ∑ i ∈ s, v i * aeval u (pderiv i Φ) := by
  classical
  replace h : Φ ∈ MvPolynomial.supported ℂ (s : Set σ) := MvPolynomial.mem_supported.2 h
  unfold tangent
  induction h using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨i, m : i ∈ s, rfl⟩ := h; simp [Pi.single_apply, apply_ite (aeval u), m]
  | algebraMap => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add _ _ _ _ x y => simp only [map_add, TrivSqZeroExt.snd_add, x, y, mul_add, sum_add_distrib]
  | mul _ _ _ _ x y =>
    rw [map_mul, DualNumber.snd_mul, x, y, fst_aeval, fst_aeval, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp; ring

end

section
variable (c : C →ₗ[ℂ] A) (n : A) (F F' : C⟦X⟧)

@[simp] theorem lift_add : lift c n (F + F') = lift c n F + lift c n F' := by ext; simp [lift, add_mul]
@[simp] theorem lift_sub : lift c n (F - F') = lift c n F - lift c n F' := by ext; simp [lift, sub_mul]
@[simp] theorem lift_neg : lift c n (-F) = -lift c n F := by ext; simp [lift]
@[simp] theorem lift_zero : lift c n 0 = 0 := by ext; simp [lift]
@[simp] theorem lift_C (f) : lift c n (.C f) = .C (c f) := by ext (_ | _) <;> simp [lift]
@[simp] theorem lift_logLin_one : lift c n (logLin 1) = .C (c 1) * logLin n := by
  ext j; obtain e | e := j.even_or_odd <;> simp [lift, logLin, e.neg_pow]

theorem lift_X_mul : lift c n (X * F) = X * (.C n * lift c n F) := by ext (_ | _) <;> simp [lift]; ring

theorem lift_inverse : lift c n ((lin 1)⁻¹ʳ * F) = (lin n)⁻¹ʳ * lift c n F := by
  have (F : C⟦X⟧) : lift c n (lin 1 * F) = lin n * lift c n F := by simp [lin, add_mul, lift_X_mul, mul_assoc]
  refine (isUnit_lin n).mul_left_cancel ?_
  simp [← this, ← mul_assoc, lin_mul]

end

end FormsAsCovers.Summit.Height

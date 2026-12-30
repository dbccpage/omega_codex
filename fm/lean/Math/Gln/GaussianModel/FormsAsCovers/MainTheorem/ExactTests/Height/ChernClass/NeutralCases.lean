import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.SeriesNaturality

noncomputable section
namespace FormsAsCovers.Summit.Height
open scoped PowerSeries Ring TensorProduct
open PowerSeries (X coeff)
open Finset
variable {C A C' A' ι : Type} [CommRing C] [CommRing A] [CommRing C'] [CommRing A'] [Algebra ℂ C] [Algebra ℂ A] [Algebra ℂ C'] [Algebra ℂ A'] [Fintype ι]
  {G : GreenClassMap C A} {G' : GreenClassMap C' A'} {m : Monad C ι} {ξ η n d : A} {M N : Matrix ι ι C}

theorem sum_derive (β : C →ₗ[ℂ] C →ₗ[ℂ] A) (h : ∀ k f g, β k (f * g) = β (k * f) g + β (g * k) f) (sq : M * M = M) (x : M * N = 0) (y : N * M = 0) :
    ∑ i, ∑ j, β (N j i) (M i j) = 0 := by
  have left j k : ∑ i, β (N j i * M i k) (M k j) = 0 := by simpa [Matrix.mul_apply] using congr(β ($y j k) (M k j))
  have right i k : ∑ j, β (M k j * N j i) (M i k) = 0 := by simpa [Matrix.mul_apply] using congr(β ($x k i) (M i k))
  rw [← sq]
  simp only [Matrix.mul_apply, map_sum, h, sum_add_distrib]
  rw [sum_comm, sum_eq_zero fun j _ => sum_comm.trans (sum_eq_zero fun k _ => left j k), sum_eq_zero fun i _ => sum_comm.trans (sum_eq_zero fun k _ => right i k), add_zero]

theorem GreenClassMap.mixed_smul (G : GreenClassMap C A) (sq : M * M = M) (x : M * N = 0) (y : N * M = 0) (l : C) : mixed G.a (l • M) N = mixed G.a M (l • N) := by
  have h := sum_derive (.mk₂ ℂ (fun k f => G.a (l * f) * G.a k - G.a f * G.a (l * k) - G.a (f * k) * G.a l) (by intros; simp [mul_add]; ring) (by simp [smul_sub])
    (by intros; simp [mul_add, add_mul]; ring) (by simp [smul_sub])) (fun k f g => by simp only [LinearMap.mk₂_apply]; linear_combination (norm := ring_nf) G.third k f g l) sq x y
  have zero i : ∑ j, G.a (M i j * N j i) = 0 := by simpa [Matrix.mul_apply] using congr(G.a ($x i i))
  simpa [mixed, ← sum_mul, zero, sub_eq_zero] using h

def GreenClassMap.map (G : GreenClassMap C A) (π : A →ₐ[ℂ] A') : GreenClassMap C A' :=
  ⟨π.toLinearMap ∘ₗ G.a, fun f => by simpa using congr(π $(G.one f)), fun k f g h => by simpa using congr(π $(G.third k f g h)), fun k f => by simpa [map_ofNat] using congr(π $(G.square k f))⟩

@[simp] theorem GreenClassMap.map_a (π : A →ₐ[ℂ] A') (f) : (G.map π).a f = π (G.a f) := rfl

namespace Monad

theorem chern_split (tA : m.A.trace = 1) (tB : m.B.trace = 1) (sq : m.A * m.A = m.A) (x : m.A * m.B = 0) (y : m.B * m.A = 0) :
    m.chern G.a ξ η n = lin n * Height.chern (G.a 1) ξ η (mixed G.a m.A m.B) := by
  have h := congr(PowerSeries.C $(G.mixed_smul sq x y m.l))
  have : m.denominator G.a ξ η n = lin ξ * lin (-η) - X ^ 2 * .C (mixed G.a m.A m.B) := by
    have two f g : lift G.a n (.C f * .C g) = .C (G.a (f * g)) := by rw [← map_mul, lift_C]
    simp [mixed] at h
    simp [denominator, green, mixed, show m.a = 0 by simp [a, tA], show m.b = 0 by simp [b, tB], mul_assoc, lift_inverse, two, mul_left_comm (PowerSeries.C _) (lin n)⁻¹ʳ, ← mul_sum, h,
      Ring.mul_inverse_cancel_left]
  rw [chern, this, Height.chern]; ring

theorem chern_kernel (tA : m.A.trace = 1) (zB : m.B = 0) : m.chern G.a ξ (-n) n = Height.chern (G.a 1) ξ 0 0 := by
  have z : PowerSeries.C (G.a 1) * .C (G.a 1) = 0 := by rw [← map_mul, G.one, map_zero]
  refine ((Ring.eq_mul_inverse_iff_mul_eq _ _ _ (m.isUnit_denominator ..)).2 ?_).symm
  simp [Height.chern, harmonic, denominator, green, mixed, show m.a = 0 by simp [a, tA], show m.b = 1 by simp [b, zB], zB]
  have := lin_mul ξ; have := lin_mul n; grind

theorem chern_quotient (zA : m.A = 0) (tB : m.B.trace = 1) : m.chern G.a n η n = Height.chern (G.a 1) 0 η 0 := by
  have z : PowerSeries.C (G.a 1) * .C (G.a 1) = 0 := by rw [← map_mul, G.one, map_zero]
  refine ((Ring.eq_mul_inverse_iff_mul_eq _ _ _ (m.isUnit_denominator ..)).2 ?_).symm
  simp [Height.chern, harmonic, denominator, green, mixed, show m.a = 1 by simp [a, zA], show m.b = 0 by simp [b, tB], zA]
  have := lin_mul (-η); have := lin_mul n; grind

variable (φ : C →ₐ[ℂ] C') (π : A →ₐ[ℂ] A') (comm : ∀ f, π (G.a f) = G'.a (φ f)) (kills : ∀ x, π x = 0 → d * x = 0)
include comm kills

open Polynomial in
theorem chern_sub (t : ℂ) (Q : A[X]⟦X⟧)
    (h : (m.map φ).chern (G'.map CAlgHom).a (.C (π ξ) + t • .X) (.C (π η)) (.C (π n) + .X) = Q.map (mapAlgHom π)) :
    letI ev (x : A) := (aeval x).restrictScalars ℂ (A := A[X]) (S := A)
    m.chern G.a (ξ + t • d) η (n + d) - Q.map (ev d) = m.chern G.a ξ η n - Q.map (ev 0) := by
  let P := m.chern (G.map CAlgHom).a (.C ξ + t • .X) (.C η) (.C n + .X)
  have val (x : A) : P.map ((aeval x).restrictScalars ℂ (A := A[X]) (S := A)) = m.chern G.a (ξ + t • x) η (n + x) :=
    (m.map_chern (.id ℂ C) _ G.a (by simp) ..).trans (by simp; rfl)
  have same : P.map (mapAlgHom π) = Q.map (mapAlgHom π : A[X] →+* A'[X]) :=
    (m.map_chern φ _ (G'.map CAlgHom).a (by simp [comm]) ..).trans (by rw [← h, map_add, map_smul]; simp)
  rw [← val, ← show _ = m.chern G.a ξ η n from (val 0).trans (by simp), ← map_sub, ← map_sub]
  ext j
  have zero i : π ((PowerSeries.coeff j (P - Q)).coeff i) = 0 := by simpa [sub_eq_zero] using congr((PowerSeries.coeff j $same).coeff i)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  generalize PowerSeries.coeff j (P - Q) = r at zero
  rw [← X_mul_divX_add r]
  simpa [-X_mul_divX_add] using kills (r.divX.eval d) (by simp [eval_eq_sum_range, coeff_divX, zero])

theorem chern_add (tA : φ m.A.trace = 1) (tB : φ m.B.trace = 1) (sq : (m.A * m.A).map φ = m.A.map φ) (x : (m.A * m.B).map φ = 0) (y : (m.B * m.A).map φ = 0) :
    m.chern G.a ξ η (n + d) = m.chern G.a ξ η n + X * .C d * Height.chern (G.a 1) ξ η (mixed G.a m.A m.B) := by
  have mul (M N : Matrix ι ι C) : M.map φ * N.map φ = (M * N).map φ := (Matrix.map_mul (f := (φ : C →+* C'))).symm
  have h := chern_sub (m := m) (ξ := ξ) (η := η) (n := n) φ π comm kills 0 (lin (.C n + .X) * Height.chern (.C (G.a 1)) (.C ξ) (.C η) (.C (mixed G.a m.A m.B))) (by
    rw [chern_split (m := m.map φ) ((map_sum φ ..).symm.trans tA) ((map_sum φ ..).symm.trans tB) ((mul ..).trans sq) ((mul ..).trans x) ((mul ..).trans y), map_mul, Height.map_chern]
    simp [mixed, comm, Polynomial.map_sum])
  simp only [map_mul, Height.map_chern] at h
  simp [lin] at h
  linear_combination h

theorem chern_add_add (zA : m.A.map φ = 0) (tB : φ m.B.trace = 1) (e : π ξ = π n) : m.chern G.a (ξ + d) η (n + d) = m.chern G.a ξ η n := by
  have h := chern_sub (m := m) (ξ := ξ) (η := η) (n := n) φ π comm kills 1 (Height.chern (.C (G.a 1)) 0 (.C η) 0) (by
    rw [one_smul, e, chern_quotient (m := m.map φ) zA ((map_sum φ ..).symm.trans tB), Height.map_chern]; simp [comm])
  simp only [Height.map_chern] at h
  simpa using h

end Monad

end FormsAsCovers.Summit.Height

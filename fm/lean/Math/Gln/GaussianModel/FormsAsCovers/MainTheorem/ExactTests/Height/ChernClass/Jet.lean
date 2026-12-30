import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.SeriesNaturality

noncomputable section
namespace FormsAsCovers.Summit.Height
open scoped PowerSeries Ring TensorProduct
open PowerSeries (X coeff)
open Finset
variable {R V R' V' C ι : Type} [CommRing R] [AddCommGroup V] [Module R V] [CommRing R'] [AddCommGroup V'] [Module R' V']

@[ext] structure Jet (B : LinearMap.BilinForm R V) where
  v : R
  d : V
  D : R

namespace Jet
variable {B : LinearMap.BilinForm R V} (x y : Jet B)

@[simps] instance instZero : Zero (Jet B) := ⟨⟨0, 0, 0⟩⟩
@[simps] instance instOne : One (Jet B) := ⟨⟨1, 0, 0⟩⟩
@[simps] instance instAdd : Add (Jet B) := ⟨fun x y => ⟨x.v + y.v, x.d + y.d, x.D + y.D⟩⟩
@[simps] instance instNeg : Neg (Jet B) := ⟨fun x => ⟨-x.v, -x.d, -x.D⟩⟩
@[simps] instance instMul : Mul (Jet B) := ⟨fun x y => ⟨x.v * y.v, x.v • y.d + y.v • x.d, x.v * y.D + y.v * x.D + (B x.d y.d + B y.d x.d)⟩⟩

instance instCommRing : CommRing (Jet B) := by apply CommRing.ofMinimalAxioms <;> intros <;> ext <;> simp <;> first | ring1 | module

@[simp] theorem sub_v : (x - y).v = x.v - y.v := (sub_eq_add_neg ..).symm
@[simp] theorem sub_d : (x - y).d = x.d - y.d := (sub_eq_add_neg ..).symm
@[simp] theorem sub_D : (x - y).D = x.D - y.D := (sub_eq_add_neg ..).symm

@[simp] theorem sum_v (s : Finset ι) (f : ι → Jet B) : (∑ i ∈ s, f i).v = ∑ i ∈ s, (f i).v := map_sum (AddMonoidHom.mk' v add_v) ..
@[simp] theorem sum_d (s : Finset ι) (f : ι → Jet B) : (∑ i ∈ s, f i).d = ∑ i ∈ s, (f i).d := map_sum (AddMonoidHom.mk' d add_d) ..
@[simp] theorem sum_D (s : Finset ι) (f : ι → Jet B) : (∑ i ∈ s, f i).D = ∑ i ∈ s, (f i).D := map_sum (AddMonoidHom.mk' D add_D) ..

def const : R →+* Jet B where
  toFun r := ⟨r, 0, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

@[simp] theorem const_v (r) : (const r : Jet B).v = r := rfl
@[simp] theorem const_d (r) : (const r : Jet B).d = 0 := rfl
@[simp] theorem const_D (r) : (const r : Jet B).D = 0 := rfl

instance instAlgebraComplex [Algebra ℂ R] : Algebra ℂ (Jet B) := (const.comp (algebraMap ℂ R)).toAlgebra

theorem algebraMap_eq [Algebra ℂ R] (c) : algebraMap ℂ (Jet B) c = const (algebraMap ℂ R c) := rfl

variable {x y}

theorem mul_inv {j} (h : x.v * j = 1) : x * ⟨j, -j ^ 2 • x.d, 2 * j ^ 3 * B x.d x.d - j ^ 2 * x.D⟩ = 1 := by
  ext <;> simp [h]
  · linear_combination (norm := module) (-j * h) • x.d
  · grind

theorem isUnit (h : IsUnit x.v) : IsUnit x := .of_mul_eq_one _ (mul_inv h.exists_right_inv.choose_spec)

theorem eq_inv (h : x * y = 1) : y = ⟨y.v, -y.v ^ 2 • x.d, 2 * y.v ^ 3 * B x.d x.d - y.v ^ 2 * x.D⟩ :=
  (IsUnit.of_mul_eq_one _ h).mul_left_cancel (h.trans (mul_inv congr(($h).v)).symm)

def log (x : Jet B) (j : R) : R := j * x.D - j ^ 2 * B x.d x.d

theorem pow_eq (x : Jet B) (k : ℕ) : x ^ (k + 2) = ⟨x.v ^ (k + 2), ((k + 2) * x.v ^ (k + 1)) • x.d, (k + 2) * (x.v ^ (k + 1) * x.D + (k + 1) * x.v ^ k * B x.d x.d)⟩ := by
  induction k with
  | zero => ext <;> simp [sq] <;> first | ring1 | module
  | succ k h => rw [pow_succ x (k + 2), h]; ext <;> simp <;> first | ring1 | module

variable [Algebra ℂ R] [Algebra ℂ R']

@[simps] def map {B' : LinearMap.BilinForm R' V'} (π : R →ₐ[ℂ] R') (f : V →+ V') (s : R') (smul : ∀ r v, f (r • v) = π r • f v) (h : ∀ v, B' (f v) (f v) = s * π (B v v)) :
    Jet B →ₐ[ℂ] Jet B' where
  toFun x := ⟨π x.v, f x.d, s * π x.D⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp [mul_add]
  map_mul' x y := by
    have := h (x.d + y.d)
    ext <;> simp [smul] at this ⊢; linear_combination h x.d + h y.d - this
  commutes' _ := by ext <;> simp [algebraMap_eq]

section
variable [CommRing C] [Algebra ℂ C] [Module R⟦X⟧ V'] {B : LinearMap.BilinForm R⟦X⟧ V'} (φ : C →ₐ[ℂ] Jet B) (n : R)

def graph : Subring (C⟦X⟧ × Jet B) := ⨅ k : ℕ, letI π := Ideal.Quotient.mk (Ideal.span {((X, const X) : C⟦X⟧ × Jet B) ^ k})
  (π.comp (Polynomial.coeToPowerSeries.ringHom.prod (Polynomial.eval₂RingHom φ (const (X * .C n))))).range.comap π

variable {φ n} in
theorem mem_graph {x} : x ∈ graph φ n ↔ ∀ k : ℕ, ∃ P : Polynomial C, ((X, const X) : C⟦X⟧ × Jet B) ^ k ∣ ((P : C⟦X⟧), P.eval₂ φ (const (X * .C n))) - x := by
  simp only [graph, Subring.mem_iInf, Subring.mem_comap, RingHom.mem_range, RingHom.comp_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton]; rfl

theorem C_mem (f) : (.C f, φ f) ∈ graph φ n := mem_graph.2 fun _ => ⟨.C f, by rw [Polynomial.coe_C, Polynomial.eval₂_C]; exact ⟨0, by simp⟩⟩

theorem X_mem : (X, const (X * .C n)) ∈ graph φ n := mem_graph.2 fun _ => ⟨.X, 0, by simp⟩

theorem inverse_mem {w g} (h : (1 + const (X * .C n) * φ w) * g = 1) : ((lin w)⁻¹ʳ, g) ∈ graph φ n := mem_graph.2 fun k => by
  have mem := neg_mem (mul_mem (X_mem φ n) (C_mem φ n w))
  refine (mem_graph.1 (sum_mem (t := range k) fun i _ => pow_mem mem i) k).imp fun P dvd => ?_
  generalize e : -((X, const (X * .C n)) * (PowerSeries.C w, φ w) : C⟦X⟧ × Jet B) = y at dvd
  have one : (1 - y) * ((lin w)⁻¹ʳ, g) = 1 := by rw [← e, sub_neg_eq_add]; exact Prod.ext (lin_mul w) h
  have small : ((X, const X) : C⟦X⟧ × Jet B) ∣ y := e ▸ (Dvd.dvd.mul_right ⟨(1, const (.C n)), by simp⟩ _).neg_right
  convert dvd.sub ((pow_dvd_pow_of_dvd small k).mul_right ((lin w)⁻¹ʳ, g)) using 1
  linear_combination ((lin w)⁻¹ʳ, g) * mul_neg_geom_sum y k - (∑ i ∈ range k, y ^ i) * one

variable {φ n} {c : C → R} (hc : ∀ f, (φ f).D = X * .C (c f))
include hc

theorem lift_eq {x} (h : x ∈ graph φ n) : X * lift c n x.1 = x.2.D := by
  have val f : c f = coeff 1 (φ f).D := by simp [hc]
  have poly (P : Polynomial C) : X * lift c n P = (P.eval₂ (φ : C →+* Jet B) (const (X * .C n))).D := by
    induction P using Polynomial.induction_on' with
    | add P Q a b => rw [Polynomial.eval₂_add, add_D, ← a, ← b, ← mul_add]; congr; ext; simp [lift, val, add_mul]
    | monomial k f =>
      have : lift c n (Polynomial.monomial k f) = .C (c f * n ^ k) * X ^ k := by
        ext j; rw [PowerSeries.coeff_C_mul_X_pow]; split_ifs with e <;> simp [lift, PowerSeries.coeff_monomial, e, val 0]
      rw [this, Polynomial.eval₂_monomial, ← map_pow, mul_D, const_v, const_D, const_d]; simp [hc]; ring
  ext j
  obtain ⟨P, y, e⟩ := mem_graph.1 h (j + 1)
  have a : (X : C⟦X⟧) ^ (j + 1) ∣ P - x.1 := ⟨_, congr(($e).1)⟩
  have b : (X : R⟦X⟧) ^ (j + 1) ∣ X * lift c n P - x.2.D := ⟨y.2.D, by rw [poly]; simpa [-map_pow, ← map_pow const] using congr(($e).2.D)⟩
  simp only [PowerSeries.X_pow_dvd_iff, map_sub, sub_eq_zero] at a b
  rw [← b j j.lt_succ_self]
  obtain _ | j := j
  · simp
  · simp [lift, ← a j (by omega)]

end

theorem lift_logLin (w : Jet B) (n : R) {j} (h : (1 + X * .C n * .C w.v : R⟦X⟧) * j = 1) :
    lift D n (logLin w) = j * X * .C n * .C w.D - (j * X * .C n) ^ 2 * .C (B w.d w.d) := by
  have val (k : ℕ) : coeff (k + 2) (lift D n (logLin w)) = ((-w.v) ^ (k + 1) * w.D - (k + 1) * (-w.v) ^ k * B w.d w.d) * n ^ (k + 2) := by
    have : algebraMap ℂ R ((k + 2 : ℕ) : ℂ)⁻¹ * (k + 2 : ℕ) = 1 := by rw [← map_natCast (algebraMap ℂ R), ← map_mul, inv_mul_cancel₀ (by norm_cast), map_one]
    simp [lift, logLin, pow_eq, Algebra.smul_def, algebraMap_eq] at this ⊢
    linear_combination ((-w.v) ^ (k + 1) * w.D - (k + 1) * (-w.v) ^ k * B w.d w.d) * n ^ (k + 2) * this
  have zero : (lift D n (logLin w)).constantCoeff = 0 := by simp [lift, logLin]
  have one : coeff 1 (lift D n (logLin w)) = w.D * n := by simp [lift, logLin]
  generalize lift D n (logLin w) = F at *
  have : F + X * (.C (2 * n * w.v) * F + X * (.C ((n * w.v) ^ 2) * F)) = X * (.C (n * w.D) + X * .C (n ^ 2 * (w.v * w.D - B w.d w.d))) := by
    ext (_ | _ | _ | _ | k) <;> simp only [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C, val] <;> simp [zero, one] <;> ring
  simp only [map_mul, map_pow, map_sub, map_ofNat] at this
  grind

end Jet
end FormsAsCovers.Summit.Height

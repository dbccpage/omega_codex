import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.SeriesNaturality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.Defs

noncomputable section

namespace FormsAsCovers.Summit.Height.Metric

open scoped PowerSeries Ring
open PowerSeries (X coeff)
open MvPolynomial (aeval)

variable {C A B ι : Type} [CommRing C] [CommRing A] [CommRing B] [Algebra ℂ C] [Algebra ℂ A] [Algebra ℂ B] [Fintype ι] {G : GreenClassMap C A} {j : ℕ}

def total (j : ℕ) (z ξ η ν σ : A) : A := coeff j (lin ν * chern z ξ η σ)

theorem map_total (π : A →ₐ[ℂ] B) (z ξ η ν σ : A) : π (total j z ξ η ν σ) = total j (π z) (π ξ) (π η) (π ν) (π σ) :=
  (PowerSeries.coeff_map (π : A →+* B) ..).symm.trans (by rw [map_mul, map_lin, map_chern]; rfl)

theorem total_mem {T : Subalgebra ℂ A} {z ξ η ν σ} (a : z ∈ T) (b : ξ ∈ T) (c : η ∈ T) (d : ν ∈ T) (e : σ ∈ T) : total j z ξ η ν σ ∈ T :=
  Set.mem_of_eq_of_mem (map_total T.val ⟨z, a⟩ ⟨ξ, b⟩ ⟨η, c⟩ ⟨ν, d⟩ ⟨σ, e⟩).symm (Subtype.prop _)

abbrev dual (x y : A) : DualNumber A := .inl x + .inr y

variable (G) in
def IsConst (f : C) : Prop := ∃ c, ∀ g, G.a (f * g) = c * G.a g

theorem mixed_eq (M N : Matrix ι ι C) : mixed G.a M N = (M.map G.a * N.map G.a).trace := rfl

theorem total_steady {M N K L : Matrix ι ι C} {ξ η} (h : G.IsFlag M N ξ η) (left : ∀ i j, IsConst G (K i j)) (right : ∀ i j, IsConst G (L i j)) (t : A) (le : Fintype.card ι ≤ j + 1) :
    letI M' := ((K + L) * M).trace • M - L * M - M * K; letI N' := K * N + N * L - (N * (K + L)).trace • N
    (total j (dual (G.a 1) 0) (dual ξ (-G.a ((K + L) * M).trace)) (dual η (G.a (N * (K + L)).trace)) (dual (G.a 1 * t) (-G.a (K + L).trace))
      (∑ a, ∑ b, dual (G.a (M a b)) (G.a (M' a b)) * dual (G.a (N b a)) (G.a (N' b a)))).snd = 0 := by
  choose κ e using left
  have key := h.tangent_eq_zero (H := K + L) (fun a b => let ⟨c, f⟩ := right a b; ⟨κ a b + c, by simp [add_mul, e, f]⟩) t le
  rw [tangent, aeval_chern] at key
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, Bool.cond_true, Bool.cond_false] at key
  suffices same : _ = _ from (congrArg (fun σ : DualNumber A => (coeff j (lin (dual (G.a 1 * t) (-G.a (K + L).trace)) * chern (dual (G.a 1) 0)
    (dual ξ (-G.a ((K + L) * M).trace)) (dual η (G.a (N * (K + L)).trace)) σ)).snd) same).trans key
  apply TrivSqZeroExt.ext
  · simp [TrivSqZeroExt.fst_sum]
  have both (M : Matrix ι ι C) : (K * M).map G.a = .of κ * M.map G.a ∧ (M * K).map G.a = M.map G.a * .of κ := by
    constructor <;> ext <;> simp [Matrix.mul_apply, e, mul_comm (M _ _), mul_comm (G.a _)]
  have each (M' N' : Matrix ι ι C) : (∑ a, ∑ b, dual (G.a (M a b)) (G.a (M' a b)) * dual (G.a (N b a)) (G.a (N' b a))).snd = mixed G.a M N' + mixed G.a M' N := by
    simp [TrivSqZeroExt.snd_sum, mixed, Finset.sum_add_distrib, mul_comm]
  refine (each ..).trans (.trans ?_ (each (((K + L) * M).trace • M - (K + L) * M) (N * (K + L) - (N * (K + L)).trace • N)).symm)
  generalize ((K + L) * M).trace • M = U; generalize (N * (K + L)).trace • N = V
  simp only [mixed_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.map_add _ G.a.map_add, Matrix.map_sub _ G.a.map_sub, both, Matrix.trace_add,
    Matrix.trace_sub, ← Matrix.mul_assoc, Matrix.trace_mul_cycle _ _ (.of κ)]
  ring

def graded : Subring (MvPolynomial Bool ℝ)⟦X⟧ where
  carrier := {F | ∀ n, (coeff n F).IsHomogeneous n}
  zero_mem' _ := MvPolynomial.isHomogeneous_zero ..
  one_mem' n := by cases n <;> simp [MvPolynomial.isHomogeneous_one, MvPolynomial.isHomogeneous_zero]
  add_mem' a b n := (a n).add (b n)
  neg_mem' a n := (a n).neg
  mul_mem' a b n := by rw [PowerSeries.coeff_mul]; exact .sum _ _ _ fun p m => Finset.HasAntidiagonal.mem_antidiagonal.1 m ▸ (a _).mul (b _)

theorem exists_graded {x : MvPolynomial Bool ℝ} (h : x.IsHomogeneous 1) (c : ℕ → ℝ) : PowerSeries.mk (fun n => .C (c n) * x ^ n) ∈ graded := fun n => by
  simpa using (h.pow n).C_mul (c n)

omit [Algebra ℂ A] in
theorem inverse_eq {F H : A} (e : F * H = 1) : F⁻¹ʳ = H := Ring.inverse_unit (.mkOfMulEqOne _ _ e)

omit [Algebra ℂ A] in
theorem inverse_lin (x : A) : (lin x)⁻¹ʳ = .mk ((-x) ^ ·) := inverse_eq <| by
  ext (_ | n) <;> simp [lin, add_mul, mul_assoc, pow_succ']

omit [Algebra ℂ A] in
theorem inverse_thom (ξ η σ : A) : (lin ξ * lin (-η) - X ^ 2 * .C σ)⁻¹ʳ = .mk (Infinity.Thom.complete (η - ξ) (-(ξ * η) - σ)) := inverse_eq <| by
  rw [show ∀ F, (lin ξ * lin (-η) - X ^ 2 * .C σ) * F = F - X * (.C (η - ξ) * F - X * (.C (-(ξ * η) - σ) * F)) by simp only [lin, map_sub, map_neg, map_mul]; intro; ring]
  generalize η - ξ = s; generalize -(ξ * η) - σ = t
  ext (_ | _ | n) <;> simp [Infinity.Thom.complete]

theorem exists_total (j : ℕ) (c : ℝ) : ∃ Q R : MvPolynomial Bool ℝ, Q.IsHomogeneous j ∧ R.IsHomogeneous j ∧ ∀ {A : Type} [CommRing A] [Algebra ℂ A] {z σ : A} (u : Bool → A) (t : A),
    letI φ := MvPolynomial.eval₂Hom ((algebraMap ℂ A).comp Complex.ofRealHom) u; letI ξ := 2 * u false; letI η := 2 * u true
    z * z = 0 → z * σ = 0 → total (j + 1) z (ξ + (c : ℂ) • z) (η + (c : ℂ) • z) (z * t) σ = Infinity.Thom.complete (η - ξ) (-(ξ * η) - σ) (j + 1) + z * (φ Q + t * φ R) := by
  have x := ((MvPolynomial.isHomogeneous_X ℝ false).C_mul 2).neg; have y := (MvPolynomial.isHomogeneous_X ℝ true).C_mul 2
  have base := mul_mem (exists_graded x 1) (exists_graded y 1)
  have log {x} (h) := mul_mem (exists_graded (x := x) h fun n => -(n : ℝ)⁻¹) (exists_graded h 1)
  refine ⟨_, _, mul_mem (add_mem (sub_mem (log y) (log x)) (mul_mem (exists_graded (y.sub x) (Pi.single 1 c)) base)) base j, base j, fun {A _ _ z σ} u t zz zσ => ?_⟩
  set φ := MvPolynomial.eval₂Hom ((algebraMap ℂ A).comp Complex.ofRealHom) u
  have one (x) : (PowerSeries.mk fun n => .C ((1 : ℕ → ℝ) n) * x ^ n).map φ = (lin (-φ x))⁻¹ʳ := by rw [inverse_lin]; ext; simp
  have two (x) : (PowerSeries.mk fun n : ℕ => .C (-(n : ℝ)⁻¹) * x ^ n).map φ = logLin (-φ x) := by ext; simp [logLin, φ, Algebra.smul_def]
  have three (x) : (PowerSeries.mk fun n => .C (Pi.single (M := fun _ => ℝ) 1 c n) * x ^ n).map φ = X * .C (algebraMap ℂ A c * φ x) := by ext (_ | _ | n) <;> simp [φ, -map_mul, PowerSeries.coeff_X]
  have slot (b) : φ (.C 2 * .X b) = 2 * u b := by simp [φ, map_ofNat]
  simp only [← PowerSeries.coeff_map φ, map_mul (PowerSeries.map φ), map_add, map_sub, one, two, three]
  simp only [map_neg, neg_neg, slot]
  generalize 2 * u false = ξ; generalize 2 * u true = η
  let π := Ideal.Quotient.mkₐ ℂ (LinearMap.mulLeft A z).ker
  have null {x} (h : z * x = 0) : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h
  have same {F F' : A⟦X⟧} (e : F.map (RingHomClass.toRingHom π) = F'.map (RingHomClass.toRingHom π)) : z * coeff j F = z * coeff j F' :=
    sub_eq_zero.1 ((mul_sub ..).symm.trans ((Ideal.Quotient.eq (I := (LinearMap.mulLeft A z).ker)).1 (by simpa [π] using congrArg (coeff j) e)))
  have unit (ξ η σ : A) : IsUnit (lin ξ * lin (-η) - X ^ 2 * .C σ) := isUnit_series (by simp)
  rw [← PowerSeries.coeff_mk _ (Infinity.Thom.complete _ _), ← inverse_thom, ← PowerSeries.coeff_C_mul _ _ t, ← map_add, Algebra.smul_def]
  generalize algebraMap ℂ A c = c
  rw [← same (F := (.C t + (logLin (-(η + c * z)) * (lin (-(η + c * z)))⁻¹ʳ - logLin (ξ + c * z) * (lin (ξ + c * z))⁻¹ʳ) +
    X * .C (c * (η + ξ)) * (lin ξ * lin (-η) - X ^ 2 * .C σ)⁻¹ʳ) * (lin (ξ + c * z) * lin (-(η + c * z)) - X ^ 2 * .C σ)⁻¹ʳ)]
  · rw [← PowerSeries.coeff_C_mul, ← PowerSeries.coeff_succ_X_mul j, ← map_add, total, chern, harmonic]
    have p := Ring.mul_inverse_cancel _ (unit ξ η σ); have q := Ring.mul_inverse_cancel _ (unit (ξ + c * z) (η + c * z) σ); have r := congrArg PowerSeries.C zz
    generalize (lin ξ * _ - _)⁻¹ʳ = U at p ⊢; generalize (lin (ξ + _) * _ - _)⁻¹ʳ = V at q ⊢; generalize logLin (-(η + c * z)) * _ - _ = H
    simp only [lin, map_add, map_neg, map_mul, map_zero] at p q r ⊢
    rw [← map_add]; congr 1
    linear_combination U * q - V * p + X ^ 2 * V * (.C t * H + .C c ^ 2 * U) * r
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_inverse _ (unit ..), map_inverse _ (isUnit_lin (A := A) _), map_lin, map_logLin, PowerSeries.map_C, PowerSeries.map_X,
    RingHom.coe_coe, null zz, null zσ, mul_zero, add_zero, map_zero, sub_zero, Ring.mul_inverse_rev]
  ring

end FormsAsCovers.Summit.Height.Metric

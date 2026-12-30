import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.IntegralPrimitiveStatement


namespace PadicSections
namespace Y

open PowerSeries

private def Y8Prim_P {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) (f : PowerSeries R) : Prop :=
  ∀ n, coeff n f ∈ I ^ m

private lemma Y8Prim_P_add {R : Type*} [CommRing R] {I : Ideal R} {m : ℕ} {f g : PowerSeries R}
    (hf : Y8Prim_P I m f) (hg : Y8Prim_P I m g) : Y8Prim_P I m (f + g) := fun n => by
  rw [map_add]; exact Ideal.add_mem _ (hf n) (hg n)

private lemma Y8Prim_P_neg {R : Type*} [CommRing R] {I : Ideal R} {m : ℕ} {f : PowerSeries R}
    (hf : Y8Prim_P I m f) : Y8Prim_P I m (-f) := fun n => by
  rw [map_neg]; exact neg_mem (hf n)

private lemma Y8Prim_P_mono {R : Type*} [CommRing R] {I : Ideal R} {k m : ℕ} {f : PowerSeries R}
    (hf : Y8Prim_P I m f) (hkm : k ≤ m) : Y8Prim_P I k f := fun n =>
  Ideal.pow_le_pow_right hkm (hf n)

private lemma Y8Prim_P_step {R : Type*} [CommRing R] (c : R) {m : ℕ} {f : PowerSeries R}
    (hf : Y8Prim_P (Ideal.span {c}) m f) :
    Y8Prim_P (Ideal.span {c}) (m + 1) (C c * ((1 + X) * derivative (R := R) f)) := by
  intro n
  rw [coeff_C_mul, pow_succ']
  apply Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c)
  rw [add_mul, one_mul, map_add]
  apply Ideal.add_mem
  · rw [coeff_derivative]; exact Ideal.mul_mem_right _ _ (hf _)
  · cases n with
    | zero => rw [coeff_zero_X_mul]; exact Ideal.zero_mem _
    | succ k => rw [coeff_succ_X_mul, coeff_derivative]; exact Ideal.mul_mem_right _ _ (hf _)

private noncomputable def Y8Prim_T {R : Type*} [CommRing R] (c : R) (h H : PowerSeries R) :
    PowerSeries R :=
  C c * ((1 + X) * (h - derivative (R := R) H))

private lemma Y8Prim_T_sub {R : Type*} [CommRing R] (c : R) (h A B : PowerSeries R) :
    Y8Prim_T c h A - Y8Prim_T c h B = -(C c * ((1 + X) * derivative (R := R) (A - B))) := by
  unfold Y8Prim_T; rw [map_sub]; ring

private noncomputable def PrimitiveIterate {R : Type*} [CommRing R] (c : R) (h : PowerSeries R) :
    ℕ → PowerSeries R
  | 0 => 0
  | m + 1 => Y8Prim_T c h (PrimitiveIterate c h m)

private lemma Y8Prim_diff {R : Type*} [CommRing R] (c : R) (h : PowerSeries R) (k : ℕ) :
    Y8Prim_P (Ideal.span {c}) k (PrimitiveIterate c h (k + 1) - PrimitiveIterate c h k) := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    have e : PrimitiveIterate c h (k + 1 + 1) - PrimitiveIterate c h (k + 1) =
        Y8Prim_T c h (PrimitiveIterate c h (k + 1)) - Y8Prim_T c h (PrimitiveIterate c h k) := rfl
    rw [e, Y8Prim_T_sub]
    exact Y8Prim_P_neg (Y8Prim_P_step c ih)

private lemma Y8Prim_cauchy {R : Type*} [CommRing R] (c : R) (h : PowerSeries R) (m j : ℕ) :
    Y8Prim_P (Ideal.span {c}) m (PrimitiveIterate c h (m + j) - PrimitiveIterate c h m) := by
  induction j with
  | zero => intro n; simp
  | succ j ih =>
    have e : PrimitiveIterate c h (m + (j + 1)) - PrimitiveIterate c h m =
        (PrimitiveIterate c h (m + j + 1) - PrimitiveIterate c h (m + j)) +
          (PrimitiveIterate c h (m + j) - PrimitiveIterate c h m) := by
      rw [← add_assoc]; ring
    rw [e]
    exact Y8Prim_P_add (Y8Prim_P_mono (Y8Prim_diff c h (m + j)) (Nat.le_add_right m j)) ih

private lemma Y8Prim_top {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) :
    (I ^ m • ⊤ : Submodule R R) = I ^ m := by
  rw [smul_eq_mul, Ideal.mul_top]

private lemma Y8Prim_main {R : Type*} [CommRing R] (c : R)
    (hc : IsAdicComplete (Ideal.span {c}) R) (h : PowerSeries R) :
    ∃ H : PowerSeries R, H = Y8Prim_T c h H := by
  have := hc
  have hL : ∀ n, ∃ L : R, ∀ m, coeff n (PrimitiveIterate c h m) - L ∈ Ideal.span {c} ^ m := by
    intro n
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {c}) (M := R) inferInstance
      (f := fun m => coeff n (PrimitiveIterate c h m)) (by
        intro m k hmk
        rw [SModEq.sub_mem, Y8Prim_top]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk
        have := Y8Prim_cauchy c h m j n
        rw [map_sub] at this
        rw [← neg_sub]; exact neg_mem this)
    exact ⟨L, fun m => by have := hL m; rwa [SModEq.sub_mem, Y8Prim_top] at this⟩
  choose L hL using hL
  refine ⟨PowerSeries.mk L, ?_⟩
  rw [← sub_eq_zero]
  ext n
  rw [map_zero]
  apply IsHausdorff.haus (I := Ideal.span {c}) inferInstance
  intro m
  rw [SModEq.sub_mem, sub_zero, Y8Prim_top]
  have e : PowerSeries.mk L - Y8Prim_T c h (PowerSeries.mk L) =
      (PowerSeries.mk L - PrimitiveIterate c h (m + 1)) +
        (Y8Prim_T c h (PrimitiveIterate c h m) - Y8Prim_T c h (PowerSeries.mk L)) := by
    show _ = (PowerSeries.mk L - Y8Prim_T c h (PrimitiveIterate c h m)) + _
    ring
  have hA : Y8Prim_P (Ideal.span {c}) m (PrimitiveIterate c h m - PowerSeries.mk L) := fun k => by
    rw [map_sub, coeff_mk]; exact hL k m
  rw [e, Y8Prim_T_sub]
  refine Y8Prim_P_add ?_ (Y8Prim_P_mono (Y8Prim_P_neg (Y8Prim_P_step c hA)) (Nat.le_succ m)) n
  intro k
  rw [map_sub, coeff_mk, ← neg_sub]
  exact neg_mem (Ideal.pow_le_pow_right (Nat.le_succ m) (hL k (m + 1)))

private lemma Y8Prim_solve {R : Type*} [CommRing R] (c : R)
    (hc : IsAdicComplete (Ideal.span {c}) R) (h : PowerSeries R) :
    ∃ H : PowerSeries R,
      H + c • ((1 + PowerSeries.X) * PowerSeries.derivative (R := R) H) =
        c • ((1 + PowerSeries.X) * h) ∧
      PowerSeries.constantCoeff H - c * PowerSeries.constantCoeff h ∈ Ideal.span {c ^ 2} := by
  obtain ⟨H, hH⟩ := Y8Prim_main c hc h
  refine ⟨H, ?_, ?_⟩
  · rw [smul_eq_C_mul, smul_eq_C_mul]
    unfold Y8Prim_T at hH
    linear_combination hH
  · have hH1 : coeff 1 H = c * coeff 1 ((1 + X) * (h - derivative (R := R) H)) := by
      conv_lhs => rw [hH]
      unfold Y8Prim_T; rw [coeff_C_mul]
    have hH0 : coeff 0 H = c * (coeff 0 h - coeff 1 H) := by
      conv_lhs => rw [hH]
      unfold Y8Prim_T
      rw [coeff_C_mul, add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, map_sub,
        coeff_derivative]
      simp
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, hH0, hH1,
      Ideal.mem_span_singleton]
    exact ⟨-coeff 1 ((1 + X) * (h - derivative (R := R) H)), by ring⟩

end Y

theorem S8Prim_proof : PadicSections.Y.IntegralPrimitiveExists := fun _ _ c hc h => PadicSections.Y.Y8Prim_solve c hc h

end PadicSections

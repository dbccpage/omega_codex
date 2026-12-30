import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.Restriction.Part01

noncomputable section
namespace ProPGrothendieck.SO.A
open Polynomial ProPGrothendieck.SO.C ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
theorem l2_one {K E : Type} [Field K] [AddCommGroup E] [Module K E] (F : ℕ → Submodule K E) (mono : ∀ i, F i ≤ F (i + 1)) (T : Submodule K E) (le : ∀ i, F i ≤ T) (f0 : F 0 = ⊥) {a N : Module.End K E} {m : ℕ}
    (c : ℕ → K) (c0 : c 0 = 1) (am : ∀ y ∈ T, (a ^ m) y = 0) (hN : N = ∑ i ∈ Finset.range m, c i • a ^ (i + 1)) (NF : ∀ i, ∀ y ∈ F (i + 1), N y ∈ F i) :
    (∀ i, ∀ y ∈ F (i + 1), a y ∈ F i) ∧ ∀ i, ∀ y ∈ F (i + 2), a y - N y ∈ F i := by
  obtain rfl | m0 := m.eq_zero_or_pos
  · have z : ∀ i, ∀ y ∈ F i, y = 0 := fun i y h => by simpa using am y (le i h)
    exact ⟨fun i y h => by rw [z _ y h, map_zero]; exact zero_mem _, fun i y h => by rw [z _ y h, map_zero, map_zero, sub_zero]; exact zero_mem _⟩
  obtain ⟨P, hP⟩ : ∃ P : K[X], P = ∑ i ∈ Finset.range m, C (c i) * X ^ i := ⟨_, rfl⟩
  have eN : N = aeval a (X * P) := by
    rw [hN, hP, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (X : K[X]) * (C (c i) * X ^ i) = C (c i) * X ^ (i + 1) by ring, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]
  have p0 : P.coeff 0 = 1 := by
    rw [hP, finsetSum_coeff, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 m0) fun i _ n => by rw [coeff_C_mul, coeff_X_pow, if_neg n.symm, mul_zero]]
    simp [c0]
  have dv := divX_mul_X_add P
  rw [p0, C_1] at dv
  obtain ⟨G, H, gh⟩ : IsCoprime P (X ^ m) := IsCoprime.pow_right ⟨1, -divX P, by linear_combination -dv⟩
  have key : ∀ y ∈ T, aeval a G (N y) = a y := fun y h => by
    rw [eN, ← Module.End.mul_apply, ← map_mul, show G * (X * P) = X - X * H * X ^ m by linear_combination X * gh, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, map_pow, aeval_X, am y h, map_zero, sub_zero]
  have stab : ∀ W : Submodule K E, (∀ y ∈ W, a y ∈ W) → ∀ R : K[X], ∀ y ∈ W, aeval a R y ∈ W := fun W h R => by
    induction R using Polynomial.induction_on' with
    | add R S r s => exact fun y o => by rw [map_add]; exact add_mem (r y o) (s y o)
    | monomial n b =>
      intro y o
      rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X, Module.End.mul_apply, Module.algebraMap_end_apply]
      refine W.smul_mem _ ?_
      induction n with
      | zero => simpa using o
      | succ n q => rw [pow_succ', Module.End.mul_apply]; exact h _ q
  have step : ∀ i, (∀ y ∈ F i, a y ∈ F i) → ∀ y ∈ F (i + 1), a y ∈ F i := fun i h y o => key y (le _ o) ▸ stab _ h G _ (NF i y o)
  have st : ∀ i, ∀ y ∈ F i, a y ∈ F i := fun i => by
    induction i with
    | zero =>
      intro y o
      have z : y = 0 := (Submodule.mem_bot K).1 (f0 ▸ o)
      rw [z, map_zero]; exact zero_mem _
    | succ i q => exact fun y o => mono i (step i q y o)
  refine ⟨fun i => step i (st i), fun i y o => ?_⟩
  have : a y - N y = -aeval a (divX P) (a (a y)) := by
    rw [eN, show X * P = divX P * (X * X) + X by linear_combination (-X) * dv, map_add, map_mul, map_mul, aeval_X, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply]
    abel
  rw [this]
  exact neg_mem (stab _ (st i) _ _ (step i (st i) _ (step (i + 1) (st _) y o)))
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} {V : Subgroup Y.Q} {k : ℕ}
variable (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (o : IsOpen (V : Set Y.Q))
include hD o
theorem l2_F : ∃ F : ℕ → Submodule ℂ_[p] (Y.Q → ℂ_[p]), ∀ i l, l ∈ F i ↔ IsZeroExtendedHom V l ∧ ∀ w : List D, i ≤ w.length → w.foldr (lg ·.1) l = 0 :=
  ⟨fun i => { carrier := {l | IsZeroExtendedHom V l ∧ ∀ w : List D, i ≤ w.length → w.foldr (lg ·.1) l = 0}
              add_mem' := fun {l m} a b => ⟨(formSubmodule V).add_mem a.1 b.1, fun w h => by
                have := word_lg_add_smul hD o a.1 b.1 1 w
                rwa [one_smul, one_smul, a.2 w h, b.2 w h, add_zero] at this⟩
              zero_mem' := ⟨(formSubmodule V).zero_mem, fun w _ => word_lg_zero w⟩
              smul_mem' := fun c l a => ⟨(formSubmodule V).smul_mem c a.1, fun w h => by rw [word_lg_smul hD o a.1 c w, a.2 w h, smul_zero]⟩ }, fun _ _ => Iff.rfl⟩
theorem l2_st (mx : ∀ w : List D, k < w.length → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → w.foldr (lg ·.1) l = 0) (u : D → MulAut Y.Q) (n : D → ℕ)
    (hu : ∀ t, ∃ N, IsUnipotentLogarithm V (u t) N ∧ ∀ l, IsZeroExtendedHom V l → N l = (n t : ℂ_[p]) • lg t.1 l) (w : List D) (len : w.length = k) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom V l) :
    w.foldr (fun t f => f ∘ u t - f) l = ((w.map n).prod : ℂ_[p]) • w.foldr (lg ·.1) l := by
  obtain ⟨F, hF⟩ := l2_F hD o
  have mono : ∀ i, F i ≤ F (i + 1) := fun i l a => (hF _ _).2 ⟨((hF _ _).1 a).1, fun w b => ((hF _ _).1 a).2 w (by omega)⟩
  have f0 : F 0 = ⊥ := eq_bot_iff.2 fun l a => (Submodule.mem_bot _).2 (((hF _ _).1 a).2 [] le_rfl)
  have LF : ∀ (t : D) i, ∀ y ∈ F (i + 1), lg t.1 y ∈ F i := fun t i y a => (hF _ _).2 ⟨log_form_isForm (hD _ t.2).1 o ((hF _ _).1 a).1, fun w b => by
    have := ((hF _ _).1 a).2 (w ++ [t]) (by simp; omega)
    rwa [List.foldr_append] at this⟩
  have one : ∀ t : D, (∀ i, ∀ y ∈ F (i + 1), y ∘ u t - y ∈ F i) ∧ ∀ i, ∀ y ∈ F (i + 2), (y ∘ u t - y) - (n t : ℂ_[p]) • lg t.1 y ∈ F i := fun t => by
    obtain ⟨N, ⟨m, e, eN⟩, hN⟩ := hu t
    have := l2_one F mono (formSubmodule V) (fun i l a => ((hF _ _).1 a).1) f0 (a := pb (u t) - 1) (N := N) (m := m) (fun i => (-1) ^ i / (i + 1)) (by simp) (fun y a => by rw [e y a]; rfl) eN
      fun i y a => by rw [hN y ((hF _ _).1 a).1]; exact (F i).smul_mem _ (LF t i y a)
    exact ⟨this.1, fun i y a => by rw [← hN y ((hF _ _).1 a).1]; exact this.2 i y a⟩
  have main : ∀ (w : List D) (j : ℕ) (l : Y.Q → ℂ_[p]), l ∈ F (w.length + j + 1) → w.foldr (fun t f => f ∘ u t - f) l - ((w.map n).prod : ℂ_[p]) • w.foldr (lg ·.1) l ∈ F j ∧
      w.foldr (fun t f => f ∘ u t - f) l ∈ F (j + 1) ∧ w.foldr (lg ·.1) l ∈ F (j + 1) := by
    intro w
    induction w with
    | nil =>
      intro j l a
      simp only [List.foldr_nil, List.map_nil, List.prod_nil, Nat.cast_one, one_smul, sub_self]
      exact ⟨zero_mem _, by simpa using a, by simpa using a⟩
    | cons t w q =>
      intro j l a
      obtain ⟨q1, q2, q3⟩ := q (j + 1) l (by rwa [show (t :: w).length + j + 1 = w.length + (j + 1) + 1 by simp; omega] at a)
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, Nat.cast_mul]
      generalize w.foldr (fun t f => f ∘ u t - f) l = A at *
      generalize w.foldr (lg ·.1) l = L at *
      generalize (((w.map n).prod : ℕ) : ℂ_[p]) = P at *
      refine ⟨?_, (one t).1 (j + 1) A q2, LF t (j + 1) L q3⟩
      have e : A ∘ u t - A - ((n t : ℂ_[p]) * P) • lg t.1 L = ((A - P • L) ∘ u t - (A - P • L)) + P • ((L ∘ u t - L) - (n t : ℂ_[p]) • lg t.1 L) := by
        funext y
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        ring
      rw [e]
      exact add_mem ((one t).1 j _ q1) ((F j).smul_mem _ ((one t).2 j L q3))
  have := (main w 0 l ((hF _ _).2 ⟨h, fun w' b => mx w' (by omega) l h⟩)).1
  rw [f0] at this
  exact sub_eq_zero.1 ((Submodule.mem_bot _).1 this)
end ProPGrothendieck.SO.A

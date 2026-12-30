import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoFiltrationStatements
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.TruncatedRingFinite

namespace PadicSections
namespace MagnusFiltration

open TruncCoef

def SurfaceWeightFiltration.J (p g w n j : ℕ) : AddSubgroup (SurfaceWordRing p g w n) where
  carrier := {a | ∃ P, TruncCoef.J p (fun _ : SL g => w) j P ∧ SurfaceWordRing.mk p g w n P = a}
  zero_mem' := ⟨0, fun e => by rw [coef_zero]; exact dvd_zero _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P + Q, J_add _ _ _ P Q hP hQ, map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨0 - P, J_sub _ _ _ 0 P (fun e => by rw [coef_zero]; exact dvd_zero _) hP, ?_⟩
    rw [map_sub, map_zero, zero_sub]

namespace SurfaceWeightFiltration

theorem mul_mem {p g w n a b : ℕ} {x y : SurfaceWordRing p g w n} (hx : x ∈ J p g w n a)
    (hy : y ∈ J p g w n b) : x * y ∈ J p g w n (a + b) := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨Q, hQ, rfl⟩ := hy
  exact ⟨P * Q, J_mul _ _ a b P Q hP hQ, map_mul _ _ _⟩

theorem mem_zero {p g w n : ℕ} (x : SurfaceWordRing p g w n) : x ∈ J p g w n 0 := by
  obtain ⟨P, rfl⟩ := RingQuot.mkRingHom_surjective (SurfaceTruncRel p g w n) x
  exact ⟨P, J_zero _ _ P, rfl⟩

theorem anti {p g w n a b : ℕ} (h : a ≤ b) {x : SurfaceWordRing p g w n} (hx : x ∈ J p g w n b) :
    x ∈ J p g w n a := by
  obtain ⟨P, hP, rfl⟩ := hx
  exact ⟨P, J_anti _ _ h P hP, rfl⟩

theorem mul_left_mem {p g w n a : ℕ} (x : SurfaceWordRing p g w n) {y : SurfaceWordRing p g w n}
    (hy : y ∈ J p g w n a) : x * y ∈ J p g w n a := by
  have := mul_mem (mem_zero x) hy
  rwa [Nat.zero_add] at this

theorem mul_right_mem {p g w n a : ℕ} {x : SurfaceWordRing p g w n} (hx : x ∈ J p g w n a)
    (y : SurfaceWordRing p g w n) : x * y ∈ J p g w n a := by
  have := mul_mem hx (mem_zero y)
  rwa [Nat.add_zero] at this

theorem pow_mem {p g w n j : ℕ} {x : SurfaceWordRing p g w n} (hx : x ∈ J p g w n j) (k : ℕ) :
    x ^ k ∈ J p g w n (j * k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact mem_zero _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact mul_mem ih hx

theorem mono_J (p : ℕ) {g : ℕ} (w k : ℕ) (e : List (SL g)) :
    TruncCoef.J p (fun _ : SL g => w) (k + w * e.length)
      ((p : FreeAlgebra ℤ (SL g)) ^ k * freeAlgebraWord e) := by
  classical
  intro v
  have e1 : (p : FreeAlgebra ℤ (SL g)) ^ k * freeAlgebraWord e =
      ((p : ℤ) ^ k) • word ℤ (FreeMonoid.ofList e) := by
    rw [zsmul_eq_mul]; simp [word, freeAlgebraWord]
  have e2 : freeMonoidWordWeight (fun _ : SL g => w) (FreeMonoid.ofList e) = w * e.length := by
    simp [freeMonoidWordWeight, List.map_const', List.sum_replicate, Nat.mul_comm]
  rw [e1, coef_smul, coef_word]
  split_ifs with h
  · subst h; rw [e2, mul_one]; exact pow_dvd_pow _ (by omega)
  · simp

theorem mono_mem (p : ℕ) {g : ℕ} (w n k : ℕ) (e : List (SL g)) :
    SurfaceWordRing.mk p g w n ((p : FreeAlgebra ℤ (SL g)) ^ k * freeAlgebraWord e) ∈ J p g w n (k + w * e.length) :=
  ⟨_, mono_J p w k e, rfl⟩

theorem X_mem (p g w n : ℕ) (i : SL g) : SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) ∈ J p g w n w := by
  have := mono_mem p w n 0 [i]
  simpa [freeAlgebraWord] using this

theorem p_mem (p g w n : ℕ) : (p : SurfaceWordRing p g w n) ∈ J p g w n 1 := by
  have := mono_mem p (g := g) w n 1 []
  simpa [freeAlgebraWord] using this

noncomputable def tau (p g w n : ℕ) : Trunc p (fun _ : SL g => w) n →+* SurfaceWordRing p g w n :=
  RingQuot.lift ⟨SurfaceWordRing.mk p g w n, fun a b h => by
    obtain ⟨rfl, k, l, hl, rfl⟩ := h
    refine RingQuot.mkRingHom_rel (Or.inl ⟨rfl, k, l, ?_, rfl⟩)
    simpa [List.map_const', List.sum_replicate, Nat.mul_comm] using hl⟩

theorem tau_mk (p g w n : ℕ) (P : FreeAlgebra ℤ (SL g)) :
    tau p g w n (RingQuot.mkRingHom (TruncRel p (fun _ : SL g => w) n) P) = SurfaceWordRing.mk p g w n P := by
  unfold tau; rw [RingQuot.lift_mkRingHom_apply]

theorem eq_zero {p g w n j : ℕ} [Fact p.Prime] (h : n ≤ j) {x : SurfaceWordRing p g w n}
    (hx : x ∈ J p g w n j) : x = 0 := by
  obtain ⟨P, hP, rfl⟩ := hx
  have h0 : RingQuot.mkRingHom (TruncRel p (fun _ : SL g => w) n) P =
      RingQuot.mkRingHom (TruncRel p (fun _ : SL g => w) n) 0 :=
    (trunc_thm p (SL g) _ n P 0).2 (by rw [sub_zero]; exact J_anti _ _ h P hP)
  rw [← tau_mk, h0, map_zero, map_zero]

theorem finite (p : ℕ) [Fact p.Prime] (g w n : ℕ) (hw : 1 ≤ w) : Finite (SurfaceWordRing p g w n) := by
  have := ExistFin.finite p (fun _ : SL g => w) (fun _ => hw) n
  refine Finite.of_surjective (tau p g w n) ?_
  intro y
  obtain ⟨P, rfl⟩ := RingQuot.mkRingHom_surjective (SurfaceTruncRel p g w n) y
  exact ⟨_, tau_mk p g w n P⟩

theorem truncatedInvOneAdd_mul {A : Type} [Ring A] (n : ℕ) (a : A) (h : a ^ n = 0) :
    (1 + a) * truncatedInvOneAdd n a = 1 := by
  have := mul_neg_geom_sum (-a) n
  rw [sub_neg_eq_add, neg_pow, h, mul_zero, sub_zero] at this
  exact this

theorem mul_truncatedInvOneAdd {A : Type} [Ring A] (n : ℕ) (a : A) (h : a ^ n = 0) :
    truncatedInvOneAdd n a * (1 + a) = 1 := by
  have := geom_sum_mul_neg (-a) n
  rw [sub_neg_eq_add, neg_pow, h, mul_zero, sub_zero] at this
  exact this

theorem map_truncatedInvOneAdd {A B : Type} [Ring A] [Ring B] (f : A →+* B) (n : ℕ) (a : A) :
    f (truncatedInvOneAdd n a) = truncatedInvOneAdd n (f a) := by
  simp [truncatedInvOneAdd, map_sum, map_pow, map_neg]

theorem truncatedInvOneAdd_eq {A : Type} [Ring A] {m n : ℕ} (h : m ≤ n) (a : A) (ha : a ^ m = 0) :
    truncatedInvOneAdd n a = truncatedInvOneAdd m a := by
  unfold truncatedInvOneAdd
  have h0 : ∑ k ∈ Finset.Ico m n, (-a) ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have : m ≤ k := (Finset.mem_Ico.mp hk).1
    have hk0 : a ^ k = 0 := by rw [← Nat.sub_add_cancel this, pow_add, ha, mul_zero]
    rw [neg_pow, hk0, mul_zero]
  rw [← Finset.sum_range_add_sum_Ico _ h, h0, add_zero]

end SurfaceWeightFiltration

end MagnusFiltration
end PadicSections

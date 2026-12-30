import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G
namespace FiniteConstantSubfield

open Polynomial

variable {C : Type} [Field C] (p : ℕ) [hp : Fact p.Prime] [CharP C p]

def sub (m : ℕ) : Subfield C :=
  (iterateFrobenius C p m).eqLocusField (RingHom.id C)

theorem mem_sub {m : ℕ} {x : C} : x ∈ sub (C := C) p m ↔ x ^ p ^ m = x := by
  simp [sub, iterateFrobenius_def]

theorem pow_mul_fix {x : C} {n : ℕ} (h : x ^ p ^ n = x) (t : ℕ) : x ^ p ^ (n * t) = x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem sub_le {n : ℕ} (t : ℕ) : sub (C := C) p n ≤ sub p (n * t) := by
  intro x hx
  rw [mem_sub] at hx ⊢
  exact pow_mul_fix p hx t

theorem one_lt (m : ℕ) (hm : 1 ≤ m) : 1 < p ^ m :=
  Nat.one_lt_pow (by omega) hp.out.one_lt

theorem sub_set_eq {m : ℕ} (hm : 1 ≤ m) :
    ((sub (C := C) p m : Subfield C) : Set C) = (X ^ p ^ m - X : C[X]).rootSet C := by
  ext x
  simp only [SetLike.mem_coe, mem_sub]
  rw [mem_rootSet_of_ne (FiniteField.X_pow_card_sub_X_ne_zero C (one_lt p m hm))]
  simp [sub_eq_zero]

theorem finite_sub {m : ℕ} (hm : 1 ≤ m) : Finite (sub (C := C) p m) := by
  have : ((sub (C := C) p m : Subfield C) : Set C).Finite := by
    rw [sub_set_eq p hm]; exact rootSet_finite _ _
  exact this.to_subtype

theorem card_sub [IsAlgClosed C] {m : ℕ} (hm : 1 ≤ m) : Nat.card (sub (C := C) p m) = p ^ m := by
  classical
  have hsep : (X ^ p ^ m - X : C[X]).Separable :=
    galois_poly_separable p (p ^ m) (dvd_pow_self p (by omega))
  have hspl : Splits ((X ^ p ^ m - X : C[X]).map (algebraMap C C)) := IsAlgClosed.splits _
  have h1 := card_rootSet_eq_natDegree hsep hspl
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq C (one_lt p m hm)] at h1
  rw [← h1, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (CompatibilityTheory.Equiv.setCongr (sub_set_eq p hm))

theorem gal [IsAlgClosed C] {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (h : C →+* C)
    (hfix : ∀ c ∈ sub (C := C) p n, h c = c) :
    ∃ k : ℕ, ∀ c ∈ sub (C := C) p (n * t), h c = c ^ (p ^ n) ^ k := by
  classical
  have hle := sub_le (C := C) p (n := n) t
  haveI := finite_sub (C := C) p hn
  haveI := finite_sub (C := C) p (m := n * t) (by nlinarith)
  letI : Fintype (sub (C := C) p n) := Fintype.ofFinite _
  letI : Algebra (sub (C := C) p n) (sub (C := C) p (n * t)) := (Subfield.inclusion hle).toAlgebra
  have hmap : ∀ x ∈ sub (C := C) p (n * t), h x ∈ sub (C := C) p (n * t) := by
    intro x hx
    rw [mem_sub] at hx ⊢
    rw [← map_pow, hx]
  let f : sub (C := C) p (n * t) →ₐ[sub (C := C) p n] sub (C := C) p (n * t) :=
    { toFun := fun x => ⟨h x, hmap x x.2⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp
      commutes' := fun r => by
        ext
        show h (r : C) = (r : C)
        exact hfix r r.2 }
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (sub (C := C) p n)
    (sub (C := C) p (n * t))).2 f
  have hcard : Fintype.card (sub (C := C) p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact card_sub p hn
  refine ⟨i.1, fun c hc => ?_⟩
  have e := congrArg (fun g : sub (C := C) p (n * t) →ₐ[sub (C := C) p n] sub (C := C) p (n * t) =>
    ((g ⟨c, hc⟩ : sub (C := C) p (n * t)) : C)) hi
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at e
  rw [hcard] at e
  simp only [f, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at e
  rw [← e]
  simp

end FiniteConstantSubfield
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

section Cs
variable {K : Type} [NormedCommRing K] (C : Ce K)

theorem splitting_b_idempotent (x : K) : C.b (C.b x) = C.b x := by
  have := (C.sp x).2.2.2.2.2.2.2.2 1 C.B.one_mem
  simpa using this

theorem splitting_h_a_eq_zero (x : K) : C.h (C.a x) = 0 := by
  have h1 := (C.sp (C.a x)).1
  rw [(C.sp x).2.2.2.2.2.1, (C.sp x).2.2.2.2.2.2.2.1, add_zero] at h1
  simpa using h1

theorem splitting_h_b_eq_zero (x : K) : C.h (C.b x) = 0 := by
  have h1 := (C.sp (C.b x)).1
  rw [(C.sp x).2.2.2.2.2.2.1, splitting_b_idempotent, zero_add] at h1
  simpa using h1

theorem splitting_h_eq_sub_sub (x : K) : C.h x = x - C.a x - C.b x := by
  have := (C.sp x).1
  linear_combination this

theorem splitting_a_h_eq_zero (x : K) : C.a (C.h x) = 0 := by
  rw [splitting_h_eq_sub_sub, map_sub, map_sub, (C.sp x).2.2.2.2.2.1, (C.sp x).2.2.2.2.2.2.1]; abel

theorem splitting_b_h_eq_zero (x : K) : C.b (C.h x) = 0 := by
  rw [splitting_h_eq_sub_sub, map_sub, map_sub, (C.sp x).2.2.2.2.2.2.2.1, splitting_b_idempotent]; abel

theorem splitting_h_idempotent (x : K) : C.h (C.h x) = C.h x := by
  rw [splitting_h_eq_sub_sub C (C.h x), splitting_a_h_eq_zero, splitting_b_h_eq_zero]; abel

theorem splitting_unique₂ {x α β η : K} (hα : C.a α = α) (hβ : C.b β = β) (hη : C.h η = η) (hx : x = α + β + η) :
    C.a x = α ∧ C.b x = β ∧ C.h x = η := by
  have a1 : C.a β = 0 := by rw [← hβ, (C.sp β).2.2.2.2.2.2.1]
  have a2 : C.a η = 0 := by rw [← hη, splitting_a_h_eq_zero]
  have b1 : C.b α = 0 := by rw [← hα, (C.sp α).2.2.2.2.2.2.2.1]
  have b2 : C.b η = 0 := by rw [← hη, splitting_b_h_eq_zero]
  have h1 : C.h α = 0 := by rw [← hα, splitting_h_a_eq_zero]
  have h2 : C.h β = 0 := by rw [← hβ, splitting_h_b_eq_zero]
  subst hx
  simp only [map_add, a1, a2, b1, b2, h1, h2, hα, hβ, hη, add_zero, zero_add]
  exact ⟨trivial, trivial, trivial⟩
end Cs

section Ck
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

theorem coeff_const_mul_splitting {K0 : Type} [NormedCommRing K0] (L : Lr r S K0) (s : S) (x : K0) (j : Fin (r + 1)) (n : ℤ) :
    L.co (L.c s * x) j n = s * L.co x j n := by
  have h1 := L.mu (L.c s) x j n
  simp only [L.cs] at h1
  have h2 : HasSum (fun i : ℤ => (if i = 0 then s else 0) * L.co x j (n - i)) (s * L.co x j n) := by
    convert hasSum_ite_eq (0 : ℤ) (s * L.co x j n) using 1
    funext i; split_ifs with h <;> simp [h]
  exact h1.unique h2

theorem polar_coeff_const_eq_zero (s : S) (p : PolarIndex r) : po (C.co (C.c s)) p = 0 := by
  unfold po; rw [C.cs]; exact if_neg (by omega)

theorem splitting_const_mem_A (s : S) : C.c s ∈ C.A := by
  rw [(C.ft _).1]; intro j n
  simp only [polar_coeff_const_eq_zero, zero_mul, C.cs]
  split_ifs <;> simp

theorem splitting_const_mem_B (s : S) : C.c s ∈ C.B := by
  rw [(C.ft _).2.1]; funext p; exact polar_coeff_const_eq_zero C s p

theorem splitting_h_const_mul (s : S) (x : K) : C.h (C.c s * x) = C.c s * C.h x := by
  have hA : C.a (C.c s * C.a x) = C.c s * C.a x :=
    ((C.sp _).2.2.2.1).1 (C.A.mul_mem (splitting_const_mem_A C s) (((C.sp (C.a x)).2.2.2.1).2 ((C.sp x).2.2.2.2.2.1)))
  have hB : C.b (C.c s * C.b x) = C.c s * C.b x := by
    obtain ⟨h1, h2⟩ := ((C.ft (C.b x)).2.2.1).1 (splitting_b_idempotent C.toCe x)
    refine ((C.ft _).2.2.1).2 ⟨C.B.mul_mem (splitting_const_mem_B C s) h1, ?_⟩
    rw [coeff_const_mul_splitting C.toLr, h2, mul_zero]
  have hH : C.h (C.c s * C.h x) = C.c s * C.h x := by
    obtain ⟨h1, h2⟩ := ((C.ft (C.h x)).2.2.2).1 (splitting_h_idempotent C.toCe x)
    refine ((C.ft _).2.2.2).2 ⟨fun j i hi => by rw [coeff_const_mul_splitting C.toLr, h1 j i hi, mul_zero], fun p hp => ?_⟩
    have := h2 p hp
    unfold po at this ⊢
    rw [coeff_const_mul_splitting C.toLr, this, mul_zero]
  exact (splitting_unique₂ C.toCe hA hB hH (by rw [← mul_add, ← mul_add, (C.sp x).1])).2.2

theorem exists_eq_const_of_mem_A_of_mem_B {x : K} (hA : x ∈ C.A) (hB : x ∈ C.B) : ∃ s, x = C.c s := by
  refine ⟨C.co x 0 0, laurent_ext_coeff C.toLr fun j n => ?_⟩
  have h0 := ((C.ft x).2.1).1 hB
  have h1 := ((C.ft x).1).1 hA j n
  simp only [h0, Pi.zero_apply, zero_mul] at h1
  have h2 := hasSum_zero.unique h1
  rw [C.cs]
  linear_combination -h2

theorem splitting_map_a_and_map_h {S' K' : Type} [NormedCommRing S'] [NormedCommRing K'] (C' : PolarGapLaurentChart D S' K') (φ : S →+ S') (ψ : K → K')
    (hφ : Continuous φ) (hι : ∀ c s, φ (C.ι c * s) = C'.ι c * φ s) (hU : C.Up C'.toLr φ ψ) (x : K) :
    ψ (C.a x) = C'.a (ψ x) ∧ ψ (C.h x) = C'.h (ψ x) := by
  have hU' : ∀ x j i, C'.co (ψ x) j i = φ (C.co x j i) := hU
  have hadd : ∀ x y, ψ (x + y) = ψ x + ψ y := fun x y =>
    laurent_ext_coeff C'.toLr fun j n => by simp only [hU', map_add, Pi.add_apply]
  have mA : ∀ y ∈ C.A, ψ y ∈ C'.A := by
    intro y hy
    rw [(C'.ft _).1]; intro j n
    have h' := (((C.ft y).1).1 hy j n).map φ hφ
    convert h' using 1
    · funext p; simp only [Function.comp, po, hU']; rw [mul_comm (C.co y _ _), hι, mul_comm]
    · simp only [hU']; split_ifs <;> simp [map_sub]
  have mB : ∀ y, C.b y = y → C'.b (ψ y) = ψ y := by
    intro y hy
    obtain ⟨h1, h2⟩ := ((C.ft y).2.2.1).1 hy
    refine ((C'.ft _).2.2.1).2 ⟨((C'.ft _).2.1).2 ?_, by rw [hU', h2, map_zero]⟩
    funext p
    have := congrFun (((C.ft y).2.1).1 h1) p
    simp only [po, Pi.zero_apply] at this ⊢
    rw [hU', this, map_zero]
  have mH : ∀ y, C.h y = y → C'.h (ψ y) = ψ y := by
    intro y hy
    obtain ⟨h1, h2⟩ := ((C.ft y).2.2.2).1 hy
    refine ((C'.ft _).2.2.2).2 ⟨fun j i hi => by rw [hU', h1 j i hi, map_zero], fun p hp => ?_⟩
    have := h2 p hp
    simp only [po] at this ⊢
    rw [hU', this, map_zero]
  have mA' : C'.a (ψ (C.a x)) = ψ (C.a x) :=
    ((C'.sp _).2.2.2.1).1 (mA _ (((C.sp (C.a x)).2.2.2.1).2 ((C.sp x).2.2.2.2.2.1)))
  have := splitting_unique₂ C'.toCe (x := ψ x) mA' (mB _ (splitting_b_idempotent C.toCe x)) (mH _ (splitting_h_idempotent C.toCe x))
    (by rw [← hadd, ← hadd, (C.sp x).1])
  exact ⟨this.1.symm, this.2.2.symm⟩
end Ck
end PadicSections.G.LocalCurveModels

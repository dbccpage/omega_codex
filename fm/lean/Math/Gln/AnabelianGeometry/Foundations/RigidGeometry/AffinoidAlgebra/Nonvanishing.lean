import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.FinitePolarPart
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.Divisibility
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem affinoidNonzeroOnDiscs_of (hFd : IsUnitOfNonzeroOnDiscs) (hCw : AffinoidCharpolyRelation) : AffinoidNonzeroOnDiscs := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X k' x hc hA h0 j0 hj0
  obtain ⟨w, g, m, hw, hwA, ⟨N, hN⟩, hg, he⟩ := hCw l Ω κ F b M k r D K τ C X k' x hc hA
  set y := X.ex w + x * g.eval x with hy
  have hyA : y ∈ C.A := C.A.add_mem hwA (C.A.mul_mem hA (eval_mem_subring_of_coeff_mem₂ C.A g hg x hA))
  have hwu : IsUnit (X.ex w) := (Ne.isUnit hw).map X.ex
  have hwj : ∀ j, C.co (X.ex w) j ≠ 0 := co_ne_zero_of_isUnit C.toLr hwu
  have hZ : ∀ j, C.co x j = 0 → C.co y j = C.co (X.ex w) j := by
    intro j hj
    rw [hy, map_add, Pi.add_apply, co_mul_eq_zero_of_left C.toLr _ j hj, add_zero]
  have hO : ∀ j, C.co x j ≠ 0 → C.co y j = 0 := by
    intro j hj
    obtain ⟨⟨B, hB⟩, ht⟩ := (C.rg (C.co x)).1 ⟨x, rfl⟩
    set f : LaurentCoefficientFamily r ℂ_[l] := fun j' i => if j' = j then C.co x j' i else (if i = 0 then 1 else 0) with hf
    have rf : C.co (C.of f) = f := co_of_eq_of_bounded C.toLr f ⟨max B 1, fun j' i => by
        simp only [hf]; split_ifs
        · exact (hB j' i).trans (le_max_left _ _)
        · rw [norm_one]; exact le_max_right _ _
        · rw [norm_zero]; exact le_max_of_le_right zero_le_one⟩
      (fun j' => by
        by_cases hj' : j' = j
        · have e : f j' = C.co x j' := by funext i; simp only [hf, if_pos hj']
          rw [e]; exact ht j'
        · exact tendsto_atBot_zero_of_eventually_zero _ 0 (fun i hi => by simp only [hf, if_neg hj']; rw [if_neg (by omega)]))
    have hu : IsUnit (C.of f) := hFd l r K C.toLr k' (C.of f)
      (fun j' i => by
        rw [rf]; simp only [hf]; split_ifs
        · exact hc j' i
        · exact k'.1.one_mem
        · exact k'.1.zero_mem)
      (fun j' => by
        rw [rf]
        by_cases hj' : j' = j
        · have e : f j' = C.co x j' := by funext i; simp only [hf, if_pos hj']
          rw [e, hj']; exact hj
        · intro h
          have := congrFun h 0
          simp [hf, hj'] at this)
    have e1 : C.co (C.of f ^ m * y) j = C.co (x ^ m * y) j :=
      co_pow_mul_congr C.toLr y j (by rw [rf]; funext i; simp only [hf, if_pos rfl]) m
    have e2 : C.co (x ^ m * y) j = 0 := by rw [he, map_zero]; rfl
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 (hu.pow m)
    have e3 : y = v * (C.of f ^ m * y) := by rw [← mul_assoc, mul_comm v, hv, one_mul]
    rw [e3]
    exact co_mul_eq_zero_of_right C.toLr v j (e1.trans e2)
  obtain ⟨k'', hk''⟩ := (X.xp.2.2 w).2.1
  have hyc : ∀ j, C.co y j = C.co (X.ex w) j ∨ C.co y j = 0 := fun j => by
    by_cases hj : C.co x j = 0
    · exact Or.inl (hZ j hj)
    · exact Or.inr (hO j hj)
  have hyk : ∀ j n, C.co y j n ∈ k''.1 := fun j n => by
    rcases hyc j with h | h
    · rw [h]; exact hk'' j n
    · simp only [h, Pi.zero_apply]; exact k''.1.zero_mem
  have hyN : ∀ j n, n < -(N : ℤ) → C.co y j n = 0 := fun j n hn => by
    rcases hyc j with h | h
    · rw [h]; exact hN j n hn
    · simp only [h, Pi.zero_apply]
  obtain ⟨a, ha⟩ := exists_ex_eq_of_finite_polar_part X k'' y hyA hyk N hyN
  have hyy : y * y = X.ex w * y := by
    apply laurent_ext_of_co_eq C.toLr
    funext j
    rcases hyc j with h | h
    · exact co_mul_congr_left C.toLr y j h
    · rw [co_mul_eq_zero_of_left C.toLr y j h, co_mul_eq_zero_of_right C.toLr _ j h]
  haveI : Nontrivial K := nontrivial_of_ne x 0 h0
  have haa : a * a = w * a := X.ex.injective (by rw [map_mul, map_mul, ha]; exact hyy)
  have hz : a * (a - w) = 0 := by rw [mul_sub, haa]; ring
  rcases mul_eq_zero.1 hz with h | h
  · apply hwj j0
    rw [← hZ j0 hj0, ← ha, h, map_zero, map_zero]; rfl
  · have hyw : y = X.ex w := by rw [← ha, sub_eq_zero.1 h]
    apply h0
    apply laurent_ext_of_co_eq C.toLr
    rw [map_zero]
    funext j
    by_contra hj
    apply hwj j
    rw [← hyw]
    exact hO j hj
end PadicSections.G.LocalCurveModels

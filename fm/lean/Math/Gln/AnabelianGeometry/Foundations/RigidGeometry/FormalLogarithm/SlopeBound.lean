import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.Part06
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.LowCoefficientBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.UnitCriterion
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem norm_centre_slope_le_one (h3 : L3) (T : Tm E S S') (j : Fin (r + 1)) :
    ‖(T.y + S'.C.c (S.C.ev (T.p 1).2 j 0)) * Ring.inverse (T.x - S'.C.c (S.C.ev (T.p 1).1 j 0))‖ ≤ 1 := by
  have : IsUltrametricDist S'.K := S'.C.um.1
  have : IsUltrametricDist ℂ_[l] := S'.C.ul.1
  rw [cover_eval_zero_eq_coeff_zero, cover_eval_zero_eq_coeff_zero]
  set x0 := S.C.co (T.p 1).1 j 0 with hx0d
  set y0 := S.C.co (T.p 1).2 j 0 with hy0d
  have hSh := T.sh.1
  have hx0 : ‖x0‖ ≤ 1 := (norm_co_le_norm S.C.toLr _ j 0).trans (T.on 1).1.1
  have hy0 : ‖y0‖ ≤ 1 := (norm_co_le_norm S.C.toLr _ j 0).trans (T.on 1).2.1.1
  have hyn : ‖T.y + S'.C.c y0‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hSh.2.2.2.1 ((norm_cover_const_le S' y0).trans hy0))
  set z := T.x - S'.C.c x0 with hzd
  have hco : ∀ j' i, S'.C.co z j' i = S'.C.co T.x j' i - if i = 0 then x0 else 0 := fun j' i => by
    rw [hzd, map_sub, Pi.sub_apply, Pi.sub_apply, S'.C.cs]
  obtain ⟨θ, hθ1, hθ0, hθ⟩ := exists_uniform_bound_low_coeff (S'.C.co T.x) (fun j' => ((S'.C.rg _).mp ⟨T.x, rfl⟩).2 j')
    (fun j' => (2 * T.e j' : ℤ)) (fun j' => by positivity) (fun j' n hn => ((hSh.2.2.2.2.2 j').1 n).2.2.1 hn)
  have hcB := cover_const_mem_B h3 S
  have h0 : ∀ j', ∃ v ∈ (⊤ : Subring ℂ_[l]), S'.C.co z j' (-(2 * T.e j' : ℤ)) * v = 1 ∧ ‖v‖ ≤ 1 := by
    intro j'
    by_cases he : T.e j' = 0
    · obtain ⟨w, hwB, hw, hw1⟩ := (by simpa using (T.on 1).2.2.2.2 j' he :
        Un S.C.B ((T.p 1).1 - S.C.c (S'.C.co T.x j' 0)))
      have hm : (T.p 1).1 - S.C.c (S'.C.co T.x j' 0) ∈ S.C.B := sub_mem T.sh.2.2.2.1 (hcB _)
      have e0 := congrArg (fun u => S.C.co u j ((0 : ℕ) : ℤ)) hw
      rw [coeff_mul_eq_sum_antidiagonal hm hwB j 0, co_one_apply_eq_ite] at e0
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_sub, Pi.sub_apply, S.C.cs] at e0
      refine ⟨-S.C.co w j 0, trivial, ?_, ?_⟩
      · rw [hco, he]; simp only [Nat.cast_zero, mul_zero, neg_zero, if_true]
        simp only [Nat.cast_zero, ↓reduceIte] at e0
        rw [← hx0d] at e0
        linear_combination e0
      · rw [norm_neg]; exact (norm_co_le_norm S.C.toLr w j 0).trans hw1
    · have hpos : 0 < T.e j' := Nat.pos_of_ne_zero he
      have hn0 : (-(2 * T.e j' : ℤ)) ≠ 0 := by omega
      have h1 := (hSh.2.2.2.2.2 j').2 hpos
      have hne : S'.C.co T.x j' (-(2 * T.e j' : ℤ)) ≠ 0 := by
        intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
      refine ⟨(S'.C.co T.x j' (-(2 * T.e j' : ℤ)))⁻¹, trivial, ?_, ?_⟩
      · rw [hco, if_neg hn0, sub_zero, mul_inv_cancel₀ hne]
      · rw [norm_inv, h1, inv_one]
  have h1 : ∀ j' i, ‖S'.C.co z j' i‖ ≤ 1 := fun j' i => by
    rw [hco, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_co_le_norm S'.C.toLr T.x j' i).trans hSh.2.2.1) ?_)
    rw [norm_neg]; split_ifs
    · exact hx0
    · simp
  have h2 : ∀ j' i, i < -(2 * T.e j' : ℤ) → ‖S'.C.co z j' i‖ ≤ θ := fun j' i hi => by
    rw [hco, if_neg (by omega), sub_zero]; exact hθ j' i hi
  obtain ⟨v, -, hv, hv1⟩ := exists_inv_mem_coeffSubringSeries (C := S'.C) (T := ⊤) (hT := by rw [Subring.coe_top]; exact isClosed_univ)
    (z := z) (fun _ _ => trivial) (fun j' => -(2 * T.e j' : ℤ)) θ hθ0 hθ1 h0 h1 h2
  rw [ringInverse_eq_right_inv hv]
  exact (norm_mul_le _ _).trans (mul_le_one₀ hyn (norm_nonneg _) hv1)
end
end PadicSections.G.LocalCurveModels

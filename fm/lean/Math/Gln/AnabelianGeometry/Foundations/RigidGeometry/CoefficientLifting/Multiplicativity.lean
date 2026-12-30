import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.Existence
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem coeffLiftMultiplicative_holds : CoeffLiftMultiplicative := by
  intro r O S K S' K' _ _ _ _ _ D C C' s ρ hy x y x' y' w' hx hy1 hax hay haw
  have : IsUltrametricDist S' := C'.ul.1
  have : IsUltrametricDist S := C.ul.1
  have hy0 := hy
  obtain ⟨hρ0, hρ1, hN, -⟩ := hy
  have hx' := norm_le_one_of_isCoeffLift hy0 hx hax
  have hy' := norm_le_one_of_isCoeffLift hy0 hy1 hay
  refine boundedLaurent_norm_le_of_coeff C'.toLr hρ0.le fun j n => ?_
  rw [map_sub, Pi.sub_apply, Pi.sub_apply]
  obtain ⟨a, ha⟩ := exists_norm_coeff_le_of_index_le C.toLr x j hρ0
  obtain ⟨b, hb⟩ := exists_norm_coeff_le_of_index_le C.toLr y j hρ0
  set X := C.co x j with hX
  set Y := C.co y j with hY
  set X' := C'.co x' j with hX'
  set Y' := C'.co y' j with hY'
  set F := Finset.Icc a (n - b) with hF
  have hXl : ∀ i, ‖X i‖ ≤ 1 := fun i => (boundedLaurent_norm_coeff_le _ x j i).trans hx
  have hYl : ∀ i, ‖Y i‖ ≤ 1 := fun i => (boundedLaurent_norm_coeff_le _ y j i).trans hy1
  have hXl' : ∀ i, ‖X' i‖ ≤ 1 := fun i => (boundedLaurent_norm_coeff_le _ x' j i).trans hx'
  have hYl' : ∀ i, ‖Y' i‖ ≤ 1 := fun i => (boundedLaurent_norm_coeff_le _ y' j i).trans hy'
  have hout : ∀ i ∉ F, (‖X i‖ ≤ ρ ∧ ‖X' i‖ ≤ ρ) ∨ (‖Y (n - i)‖ ≤ ρ ∧ ‖Y' (n - i)‖ ≤ ρ) := by
    intro i hi
    simp only [hF, Finset.mem_Icc, not_and_or, not_le] at hi
    rcases hi with hi | hi
    · have h1 : ‖X i‖ ≤ ρ := ha i hi.le
      refine Or.inl ⟨h1, (norm_le_max_norm_sub _ (s (X i))).trans (max_le (hax j i) ?_)⟩
      exact approximateHom_norm_le hN h1 hρ1.le le_rfl
    · have h1 : ‖Y (n - i)‖ ≤ ρ := hb (n - i) (by omega)
      refine Or.inr ⟨h1, (norm_le_max_norm_sub _ (s (Y (n - i)))).trans (max_le (hay j (n - i)) ?_)⟩
      exact approximateHom_norm_le hN h1 hρ1.le le_rfl
  have tail : ∀ {R : Type} [NormedCommRing R] [IsUltrametricDist R] (U V : ℤ → R) (c : R),
      HasSum (fun i => U i * V (n - i)) c → (∀ i, ‖U i‖ ≤ 1) → (∀ i, ‖V i‖ ≤ 1) →
      (∀ i ∉ F, ‖U i‖ ≤ ρ ∨ ‖V (n - i)‖ ≤ ρ) → ‖c - ∑ i ∈ F, U i * V (n - i)‖ ≤ ρ := by
    intro R _ _ U V c hc hU hV ho
    have e : ∑ i ∈ F, (if i ∈ F then U i * V (n - i) else 0) = ∑ i ∈ F, U i * V (n - i) :=
      Finset.sum_congr rfl (fun i hi => if_pos hi)
    have h2 : HasSum (fun i => if i ∈ F then U i * V (n - i) else 0)
        (∑ i ∈ F, (if i ∈ F then U i * V (n - i) else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => if_neg hi)
    rw [e] at h2
    refine norm_le_of_hasSum_ultrametric₃ hρ0.le (hc.sub h2) (fun i => ?_)
    by_cases hi : i ∈ F
    · simp [hi, hρ0.le]
    · simp only [hi, if_false, sub_zero]
      rcases ho i hi with h | h
      · exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (U i), norm_nonneg (V (n - i)), hV (n - i)])
      · exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (U i), norm_nonneg (V (n - i)), hU i])
  have hT := tail X Y _ (C.mu x y j n) hXl hYl (fun i hi => (hout i hi).imp And.left And.left)
  have hT' := tail X' Y' _ (C'.mu x' y' j n) hXl' hYl' (fun i hi => (hout i hi).imp And.right And.right)
  have hP : ‖∑ i ∈ F, X i * Y (n - i)‖ ≤ 1 := ultrametric_norm_sum_le₂ F _ zero_le_one
    (fun i _ => (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (X i), norm_nonneg (Y (n - i)), hXl i, hYl (n - i)]))
  have e2 := approximateHom_norm_sub_le_of_near hN hρ1.le hP hT
  have e3 := approximateHom_norm_sum_sub_le hN hρ0.le F (fun i => X i * Y (n - i))
    (fun i _ => (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (X i), norm_nonneg (Y (n - i)), hXl i, hYl (n - i)]))
  have e4 : ‖∑ i ∈ F, (s (X i * Y (n - i)) - X' i * Y' (n - i))‖ ≤ ρ := ultrametric_norm_sum_le₂ F _ hρ0.le (fun i _ => by
    rw [norm_sub_rev]; exact norm_mul_sub_approximateHom_mul_le hN hρ1.le (hXl i) (hYl (n - i)) (hYl' (n - i)) (hax j i) (hay j (n - i)))
  have e1 := haw j n
  rw [Finset.sum_sub_distrib] at e4
  have eq : C'.co w' j n - C'.co (x' * y') j n = (C'.co w' j n - s (C.co (x * y) j n)) +
      (s (C.co (x * y) j n) - s (∑ i ∈ F, X i * Y (n - i))) +
      (s (∑ i ∈ F, X i * Y (n - i)) - ∑ i ∈ F, s (X i * Y (n - i))) +
      (∑ i ∈ F, s (X i * Y (n - i)) - ∑ i ∈ F, X' i * Y' (n - i)) +
      -(C'.co (x' * y') j n - ∑ i ∈ F, X' i * Y' (n - i)) := by ring
  rw [eq]
  refine ultrametric_norm_add_le₅ (ultrametric_norm_add_le₅ (ultrametric_norm_add_le₅ (ultrametric_norm_add_le₅ e1 e2) e3) e4) ?_
  rwa [norm_neg]
end PadicSections.G.LocalCurveModels

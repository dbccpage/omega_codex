import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.Existence
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.IsometryPower
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section U5Ue
variable {r : ℕ} {O S K S' K' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormedCommRing S']
  [NormedCommRing K'] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') {s : S → S'} {ρ : ℝ}

theorem norm_le_one_of_isCoeffLift_approxHom (hN : IsApproximateHom s ρ) (hρ1 : ρ ≤ 1) {x : K} {x' : K'} (hx : ‖x‖ ≤ 1) (h : IsCoeffLift C C' s ρ x x') :
    ‖x'‖ ≤ 1 := by
  haveI : IsUltrametricDist S' := C'.ul.1
  refine boundedLaurent_norm_le_of_coeff C'.toLr zero_le_one fun j i => ?_
  exact (norm_le_max_norm_sub _ (s (C.co x j i))).trans (max_le ((h j i).trans hρ1)
    (approximateHom_norm_le_one₂ hN hρ1 ((boundedLaurent_norm_coeff_le _ x j i).trans hx)))

theorem isCoeffLift_mul (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hN : IsApproximateHom s ρ) {x y : K} {x' y' : K'} (hx : ‖x‖ ≤ 1) (hy1 : ‖y‖ ≤ 1)
    (hax : IsCoeffLift C C' s ρ x x') (hay : IsCoeffLift C C' s ρ y y') : IsCoeffLift C C' s ρ (x * y) (x' * y') := by
  have : IsUltrametricDist S' := C'.ul.1
  have : IsUltrametricDist S := C.ul.1
  have hx' := norm_le_one_of_isCoeffLift_approxHom C C' hN hρ1.le hx hax
  have hy' := norm_le_one_of_isCoeffLift_approxHom C C' hN hρ1.le hy1 hay
  intro j n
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
  rw [Finset.sum_sub_distrib] at e4
  have eq : C'.co (x' * y') j n - s (C.co (x * y) j n) = -((s (C.co (x * y) j n) - s (∑ i ∈ F, X i * Y (n - i))) +
      (s (∑ i ∈ F, X i * Y (n - i)) - ∑ i ∈ F, s (X i * Y (n - i))) +
      (∑ i ∈ F, s (X i * Y (n - i)) - ∑ i ∈ F, X' i * Y' (n - i)) +
      -(C'.co (x' * y') j n - ∑ i ∈ F, X' i * Y' (n - i))) := by ring
  rw [eq, norm_neg]
  refine ultrametric_norm_add_le₅ (ultrametric_norm_add_le₅ (ultrametric_norm_add_le₅ e2 e3) e4) ?_
  rwa [norm_neg]


theorem approx_lift_one (hρ0 : 0 ≤ ρ) (hN : IsApproximateHom s ρ) : IsCoeffLift C C' s ρ 1 1 := by
  intro j i
  rw [boundedLaurent_coeff_one₂ C.toLr, boundedLaurent_coeff_one₂ C'.toLr]
  split_ifs
  · rw [norm_sub_rev]; exact hN.1
  · rw [zero_sub, norm_neg]; exact approximateHom_norm_zero_le hN hρ0

theorem norm_le_one_and_isCoeffLift_pow (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hN : IsApproximateHom s ρ) {x : K} {x' : K'} (hx : ‖x‖ ≤ 1)
    (h : IsCoeffLift C C' s ρ x x') (k : ℕ) : ‖x ^ k‖ ≤ 1 ∧ IsCoeffLift C C' s ρ (x ^ k) (x' ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact ⟨C.um.2.2.1, approx_lift_one C C' hρ0.le hN⟩
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ⟨(norm_mul_le _ _).trans (mul_le_one₀ ih.1 (norm_nonneg _) hx), isCoeffLift_mul C C' hρ0 hρ1 hN ih.1 hx ih.2 h⟩

theorem norm_le_one_and_isCoeffLift_prod (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hN : IsApproximateHom s ρ) {ι : Type} (F : Finset ι) (x : ι → K) (x' : ι → K')
    (h : ∀ q ∈ F, ‖x q‖ ≤ 1 ∧ IsCoeffLift C C' s ρ (x q) (x' q)) :
    ‖∏ q ∈ F, x q‖ ≤ 1 ∧ IsCoeffLift C C' s ρ (∏ q ∈ F, x q) (∏ q ∈ F, x' q) := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨C.um.2.2.1, approx_lift_one C C' hρ0.le hN⟩
  | insert q F hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    obtain ⟨h1, h2⟩ := h q (Finset.mem_insert_self q F)
    obtain ⟨i1, i2⟩ := ih (fun q' h' => h q' (Finset.mem_insert_of_mem h'))
    exact ⟨(norm_mul_le _ _).trans (mul_le_one₀ h1 (norm_nonneg _) i1), isCoeffLift_mul C C' hρ0 hρ1 hN h1 i1 h2 i2⟩

theorem norm_sub_le_of_approx_lift {x : K} {x' x'' : K'} (hρ0 : 0 ≤ ρ) (h1 : IsCoeffLift C C' s ρ x x') (h2 : IsCoeffLift C C' s ρ x x'') :
    ‖x' - x''‖ ≤ ρ := by
  haveI : IsUltrametricDist S' := C'.ul.1
  refine boundedLaurent_norm_le_of_coeff C'.toLr hρ0 fun j i => ?_
  rw [map_sub, Pi.sub_apply, Pi.sub_apply,
    show C'.co x' j i - C'.co x'' j i = (C'.co x' j i - s (C.co x j i)) - (C'.co x'' j i - s (C.co x j i)) by ring]
  exact (ultrametric_norm_sub_le_max₄ _ _).trans (max_le (h1 j i) (h2 j i))

end U5Ue
end PadicSections.G.LocalCurveModels

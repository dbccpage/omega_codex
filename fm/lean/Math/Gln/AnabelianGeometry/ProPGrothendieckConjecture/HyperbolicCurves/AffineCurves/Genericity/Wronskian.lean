import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.DualityLemmas
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DerivationCoordinates.IteratedDerivation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Module
open scoped Matrix
section
variable {F C : Type} [Field F] [Field C] [Algebra F C] {L : IntermediateField F C} {J : Type} [Fintype J]
theorem eq_zero_of_dotProduct_eq_zero_of_linearIndependent {v γ : J → C} (li : LinearIndependent L v) (m : ∀ j, γ j ∈ L) (e : γ ⬝ᵥ v = 0) : γ = 0 :=
  funext fun j => congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun j => ⟨γ j, m j⟩) e j)
theorem exists_solution_with_independent_coordinates {N s : ℕ} (y : Fin s → Fin N → C) (hu : ∀ s (T : Finset C), ∃ u : Fin s → C, LinearIndependent (IntermediateField.adjoin F (T : Set C)) u)
    (h : ∀ (n : Fin N → F) (c : Fin s → C), algebraMap F C ∘ n = ∑ k, c k • y k → n = 0) : ∃ α : Fin N → C, (∀ k, y k ⬝ᵥ α = 0) ∧ ∀ n : Fin N → F, (algebraMap F C ∘ n) ⬝ᵥ α = 0 → n = 0 := by
  classical
  obtain ⟨d, β, b⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (LinearMap.ker (Matrix.of y).mulVecLin))
  obtain ⟨u, li⟩ := hu d (Finset.univ.image β.uncurry)
  refine ⟨∑ j, u j • β j, congrFun (b.le (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))), fun n e => ?_⟩
  have z := eq_zero_of_dotProduct_eq_zero_of_linearIndependent li (γ := fun j => (algebraMap F C ∘ n) ⬝ᵥ β j) (fun j => sum_mem fun i _ => mul_mem (IntermediateField.algebraMap_mem _ _)
    (IntermediateField.subset_adjoin _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i))))) (by
      rw [← e, dotProduct_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul, mul_comm])
  obtain ⟨c, o⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 (mem_span_of_dotProduct_eq_zero y (v := algebraMap F C ∘ n) fun w o =>
    (Submodule.span_le (p := LinearMap.ker (dotProductBilin C C (algebraMap F C ∘ n)))).2 (Set.range_subset_iff.2 (congrFun z)) (b.ge (funext o)))
  exact h n c o.symm
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_independent_combinations_in_subfield {s d : ℕ} {a : Fin (s + d) → J → C} (li : LinearIndependent C a) (ma : ∀ i j, a i j ∈ L) (z : Fin s → Fin (s + d) → C) (m : ∀ k i, z k i ∈ L) :
    ∃ β : Fin d → Fin (s + d) → C, (∀ k j, z k ⬝ᵥ β j = 0) ∧ (∀ j i, (∑ l, β j l • a l) i ∈ L) ∧ LinearIndependent C fun j => ∑ l, β j l • a l := by
  let Z : Matrix (Fin s) (Fin (s + d)) L := .of fun k i => ⟨z k i, m k i⟩
  have r := Z.mulVecLin.finrank_range_add_finrank_ker
  have r' := Z.mulVecLin.range.finrank_le
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at r r'
  obtain ⟨β, b⟩ := exists_linearIndependent_of_le_finrank (show d ≤ finrank L (LinearMap.ker Z.mulVecLin) by omega)
  refine ⟨fun j => algebraMap L C ∘ (β j).1, fun k j => ?_, fun j i => ?_, ?_⟩
  · have e := congrArg (algebraMap L C) (show ∑ i, Z k i * (β j).1 i = 0 from congrFun (β j).2 k)
    simp only [map_sum, map_mul, map_zero] at e
    exact e
  · rw [Finset.sum_apply]
    exact sum_mem fun l _ => mul_mem ((β j).1 l).2 (ma l i)
  · have b' : LinearIndependent L fun j => (β j).1 := b.map' _ (Submodule.ker_subtype _)
    have b'' : LinearIndependent C fun j => algebraMap L C ∘ (β j).1 := linearIndependent_algebraMap_comp_iff.2 b'
    exact b''.map' (Fintype.linearCombination C a) (LinearMap.ker_eq_bot.2 li.fintypeLinearCombination_injective)
theorem scalar_eq_zero_of_dotProduct_mem_subfield {a : Fin 2 → J → C} (li : LinearIndependent C a) (ma : ∀ i j, a i j ∈ L) {v : J → C} (lv : LinearIndependent L v) {c : C} (m : ∀ i, c * a i ⬝ᵥ v ∈ L) : c = 0 := by
  obtain ⟨β, b, m, o⟩ := exists_independent_combinations_in_subfield (s := 1) (d := 1) li ma (fun _ i => c * a i ⬝ᵥ v) fun _ => m
  refine by_contra fun n => o.ne_zero 0 (eq_zero_of_dotProduct_eq_zero_of_linearIndependent lv (m 0) (mul_left_cancel₀ n ?_))
  rw [mul_zero, ← b 0 0, sum_dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [smul_dotProduct, smul_eq_mul]; ring
theorem coefficients_eq_zero_of_combination_mem_subfield {M : Type} [Fintype M] {a : Fin 4 → J → C} (li : LinearIndependent C a) (ma : ∀ i j, a i j ∈ L) {v v' : J → C} {h : M → C} (lh : LinearIndependent L h) {w : J → J → M → C}
    (mw : ∀ i j m, w i j m ∈ L) (e : ∀ i j, v i * v' j - v j * v' i = w i j ⬝ᵥ h) (wr : ∀ γ : Fin 2 → J → C, ∑ i, ∑ j, (γ 0 i * γ 1 j) • w i j = 0 → ¬ LinearIndependent C γ)
    {y : Fin 4 → C} (my : ∀ i, y i ∈ L) {c : Fin 3 → C} (m : ∀ i, c 0 * y i + c 1 * a i ⬝ᵥ v + c 2 * a i ⬝ᵥ v' ∈ L) : c 1 = 0 ∧ c 2 = 0 := by
  obtain ⟨β, b, m, o⟩ := exists_independent_combinations_in_subfield (s := 2) (d := 2) li ma ![y, fun i => c 0 * y i + c 1 * a i ⬝ᵥ v + c 2 * a i ⬝ᵥ v'] (Fin.forall_fin_two.2 ⟨my, m⟩)
  have q : ∀ j, c 1 * (∑ l, β j l • a l) ⬝ᵥ v + c 2 * (∑ l, β j l • a l) ⬝ᵥ v' = 0 := fun j => by
    have b0 : ∑ l, y l * β j l = 0 := b 0 j
    have b1 : ∑ l, (c 0 * y l + c 1 * a l ⬝ᵥ v + c 2 * a l ⬝ᵥ v') * β j l = 0 := b 1 j
    refine Eq.trans ?_ (sub_eq_zero.2 (b1.trans ((congrArg (c 0 * ·) b0).trans (mul_zero _)).symm))
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  obtain ⟨γ, g⟩ : ∃ γ : Fin 2 → J → C, ∀ j, ∑ l, β j l • a l = γ j := ⟨_, fun _ => rfl⟩
  simp only [g] at m o q
  have d : γ 0 ⬝ᵥ v * γ 1 ⬝ᵥ v' - γ 0 ⬝ᵥ v' * γ 1 ⬝ᵥ v ≠ 0 := fun d => wr γ (eq_zero_of_dotProduct_eq_zero_of_linearIndependent lh (fun k => by
      simp only [Finset.sum_apply]
      exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (mul_mem (m 0 i) (m 1 j)) (mw i j k)) (by
    simp only [sum_dotProduct, smul_dotProduct, ← e]
    rw [← d]
    simp only [dotProduct, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)) o
  exact ⟨mul_right_cancel₀ d (by linear_combination γ 1 ⬝ᵥ v' * q 0 - γ 0 ⬝ᵥ v' * q 1), mul_right_cancel₀ d (by linear_combination γ 0 ⬝ᵥ v * q 1 - γ 1 ⬝ᵥ v * q 0)⟩
end
section
variable {k C Ω J M : Type} [Field k] [Field C] [Algebra k C] [Field Ω] [Algebra k Ω] [Fintype J] [Fintype M]
theorem not_linearIndependent_of_wronskian_sum_eq_zero (sp : CountableConstantsSpecialise) [IsAlgClosed k] [Uncountable k] (D : Derivation k Ω Ω) (K : ∀ f, D f = 0 → ∃ s, f = algebraMap k Ω s) {G : J → Ω} (li : LinearIndependent k G) {H : M → Ω} {w : J → J → M → k}
    (e : ∀ i j, G i * D (G j) - G j * D (G i) = ∑ m, w i j m • H m) (γ : Fin 2 → J → C) (z : ∑ i, ∑ j, (γ 0 i * γ 1 j) • (algebraMap k C ∘ w i j) = 0) : ¬ LinearIndependent C γ := fun lg => by
  obtain ⟨n, o⟩ := linearIndependent_fin2.1 lg
  obtain ⟨a, n⟩ := Function.ne_iff.1 n
  obtain ⟨b, o⟩ := Function.ne_iff.1 (o (γ 0 a / γ 1 a))
  have d : γ 0 a * γ 1 b - γ 0 b * γ 1 a ≠ 0 := fun d => o (by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff n]; exact sub_eq_zero.1 d)
  let T : Set C := insert (γ 0 a * γ 1 b - γ 0 b * γ 1 a)⁻¹ (Set.range γ.uncurry)
  obtain ⟨φ⟩ := sp k C T ((Set.countable_range _).insert _)
  let g : Fin 2 → J → Algebra.adjoin k T := fun i j => ⟨γ i j, Algebra.subset_adjoin (.inr ⟨(i, j), rfl⟩)⟩
  have d' : φ (g 0 a) * φ (g 1 b) - φ (g 0 b) * φ (g 1 a) ≠ 0 := by
    have : (g 0 a * g 1 b - g 0 b * g 1 a) * ⟨_, Algebra.subset_adjoin (.inl rfl)⟩ = 1 := Subtype.ext (mul_inv_cancel₀ d)
    simpa only [map_sub, map_mul] using left_ne_zero_of_mul_eq_one ((map_mul φ _ _).symm.trans ((congrArg φ this).trans (map_one φ)))
  have z' : ∀ m, ∑ i, ∑ j, φ (g 0 i) * φ (g 1 j) * w i j m = 0 := fun m => by
    have : ∑ i, ∑ j, g 0 i * g 1 j * algebraMap k _ (w i j m) = 0 := Subtype.ext (by simpa [g] using congrFun z m)
    simpa only [map_sum, map_mul, AlgHom.commutes, map_zero, Algebra.algebraMap_self_apply] using congrArg φ this
  obtain ⟨x, hx⟩ : ∃ x : Fin 2 → J → k, ∀ i j, φ (g i j) = x i j := ⟨_, fun _ _ => rfl⟩
  simp only [hx] at d' z'
  rw [Fintype.linearIndependent_iff] at li
  have g0 : ∑ j, x 1 j • G j ≠ 0 := fun g0 => d' (by rw [li _ g0 a, li _ g0 b]; ring)
  obtain ⟨s, q⟩ := K ((∑ j, x 0 j • G j) / ∑ j, x 1 j • G j) (by
    have : (∑ j, x 0 j • G j) * D (∑ j, x 1 j • G j) - D (∑ j, x 0 j • G j) * ∑ j, x 1 j • G j = ∑ m, (∑ i, ∑ j, x 0 i * x 1 j * w i j m) • H m := by
      simp only [map_sum, Derivation.map_smul, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.sum_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mul_smul (x 0 i * x 1 j), ← Finset.smul_sum, ← e]
      simp only [Algebra.smul_def, map_mul]
      ring
    simp only [z', zero_smul, Finset.sum_const_zero] at this
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact mul_eq_zero_of_right _ (by linear_combination -this))
  have := li (fun j => x 0 j - s * x 1 j) (by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
    rw [Algebra.smul_def s, ← q, div_mul_cancel₀ _ g0, sub_self])
  exact d' (by linear_combination x 1 b * this a - x 1 a * this b)
end
end ProPGrothendieck.HyperbolicCurves

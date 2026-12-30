import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorOperator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

lemma comm_of (hc : AdelicGLComponentProperties k n) (a b : G k n) (h1 : glInfiniteComponent a = 1) (h2 : ∀ v, gv v a = 1 ∨ gv v b = 1) :
    a * b = b * a := by
  apply hc.ext
  · simp [h1]
  · intro v
    rcases h2 v with h | h <;> simp [h]

lemma rightTranslate_comm_of_commute (hr : RightTranslationProperties k n) (a b : G k n) (h : a * b = b * a) : RightTranslationOperator₂ a * RightTranslationOperator₂ b = RightTranslationOperator₂ b * RightTranslationOperator₂ a := by
  rw [← hr.mul.2, ← hr.mul.2, h]

lemma norm_rightTranslation_le_one (hr : RightTranslationProperties k n) (a : G k n) : ‖RightTranslationOperator₂ a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun φ => by rw [hr.nrm, one_mul])

lemma sum_comm {J : Type} [Fintype J] (hr : RightTranslationProperties k n) (y : J → G k n) (c : J → ℂ) (x : G k n)
    (h : ∀ j, y j * x = x * y j) :
    (∑ j, c j • RightTranslationOperator₂ (y j)) * RightTranslationOperator₂ x = RightTranslationOperator₂ x * ∑ j, c j • RightTranslationOperator₂ (y j) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, rightTranslate_comm_of_commute hr _ _ (h j)]

lemma sum_norm {J : Type} [Fintype J] (hr : RightTranslationProperties k n) (y : J → G k n) (c : J → ℂ) (h : ∑ j, ‖c j‖ ≤ 1) :
    ‖∑ j, c j • RightTranslationOperator₂ (y j)‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) h)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_rightTranslation_le_one hr _)

lemma co_sum [AdeleTopologyProperties k] {J : Type} [Fintype J] (hr : RightTranslationProperties k n) (c0 : k) (h1 : CoefficientOperatorProperties k n c0) (y : J → G k n) (c : J → ℂ)
    (p : ℕ) (w : AdelicBoundedContinuous k n) (g : G k n) :
    co c0 p (⇑((∑ j, c j • RightTranslationOperator₂ (y j)) w)) g = ∑ j, c j * co c0 p w (g * y j) := by
  obtain ⟨L, -, hL⟩ := h1.clm p
  rw [← hL]
  simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul,
    BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hL, ← h1.rt]
  congr 3

lemma in_sum [AdeleTopologyProperties k] {J : Type} [Fintype J] (hc : AdelicGLComponentProperties k n) (hsp : LevelEigenspaceClosed) (η : (Ad k)ˣ →* ℂ) (S : Set (Pl k)) (A : Sys k)
    (hA : ∀ u ∉ S, (A u).card = n) (y : J → G k n) (c : J → ℂ) (hy : ∀ j, IsTrivialOff S (y j)) (w : AdelicBoundedContinuous k n)
    (hw : In η S A w) : In η S A ((∑ j, c j • RightTranslationOperator₂ (y j)) w) := by
  obtain ⟨⟨V, -, hV⟩, h2⟩ := hsp k n η S ∅ A 1 hA
  have lev : ∀ φ : AdelicBoundedContinuous k n, Lev ∅ 1 φ := by
    intro φ y g hy
    have h0 : glInfiniteComponent y = 1 := by
      apply Units.ext
      have := norm_le_zero_iff.1 hy.1
      simpa [sub_eq_zero] using this
    have : y = 1 := hc.ext _ _ (by rw [h0, map_one])
      (fun v => by rw [hy.2.1 v (Set.notMem_empty v), map_one])
    rw [this, mul_one]
  have : (∑ j, c j • RightTranslationOperator₂ (y j)) w ∈ V := by
    simp only [_root_.sum_apply, _root_.smul_apply]
    exact V.sum_mem fun j _ => V.smul_mem _ ((hV _).2 ⟨(h2 w).1 _ (hy j) hw, lev _⟩)
  exact ((hV _).1 this).1

lemma testVector_seminorm_nonneg (N : ℕ) (w : AdelicBoundedContinuous k n) : 0 ≤ pN N w :=
  Real.iSup_nonneg fun _ => div_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
end

theorem main : AdelicAnalysis.St_cmp → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → TranslateMeanProperties := by
  intro hcmp hco hrt hsp k k' _ _ _ _ _ _ _ n X S M T hT
  obtain ⟨J, _, y, c, rfl, hc1, hy⟩ := hT
  have hc := hcmp k' n
  have hr := hrt k' n
  have hn := sum_norm hr y c hc1
  have hE : ∀ z, (∑ j, c j • RightTranslationOperator₂ (y j)) * RightTranslationOperator₂ (jE z) = RightTranslationOperator₂ (jE z) * ∑ j, c j • RightTranslationOperator₂ (y j) := fun z =>
    sum_comm hr y c _ fun j => comm_of hc _ _ (hy j).1 fun v => Or.inr ((hc.jE z).2 v)
  refine ⟨hn, hE, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine sum_comm hr y c _ fun j => comm_of hc _ _ (hy j).1 fun v => ?_
    by_cases hv : v ∈ placesOver₉ k' (S : Set (Pl k))
    · exact Or.inr (hx v hv)
    · exact Or.inl ((hy j).2.1 v hv)
  · intro w hw
    obtain ⟨h1, h2⟩ := hr.sm _ w hE hw
    exact ⟨h1, fun N => (h2 N).trans (mul_le_of_le_one_left (testVector_seminorm_nonneg N w) hn)⟩
  · intro η A w hA hw
    exact in_sum hc hsp η _ A hA y c (fun j => (hy j).2.1) w hw
  · intro c0 p w w' z z' r h x hx
    rw [co_sum hr c0 (hco k' n c0), co_sum hr c0 (hco k' n c0), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc z, mul_assoc z', h (x * y j) (by rw [map_mul, hx, (hy j).1, one_mul])]
    ring

end GeneralLinearForms.Proofs₂.TestVectorOperator

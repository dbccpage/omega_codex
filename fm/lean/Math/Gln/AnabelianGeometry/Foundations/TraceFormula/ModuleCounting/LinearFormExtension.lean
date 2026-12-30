import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.CoprimeDegrees
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.IndicatorFunctions
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Basic
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {X : Ce ka K}

theorem algebraMap_smul_constant_extension (hX : X.IsValidConstantExtension) (c : ka) (y : K) : algebraMap K X.L (c • y) = algebraMap ka X.kb c • algebraMap K X.L y := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hX.2.2.2.2.1]

theorem exists_linearForm_extension (hX : X.IsValidConstantExtension) (l : K →ₗ[ka] X.kb) : ∃ Λ : X.L →ₗ[X.kb] X.kb, ∀ y, Λ (algebraMap K X.L y) = l y := by
  let β := Module.Free.chooseBasis ka K
  have h := linearIndependent_algebraMap_constant_extension hX _ β β.linearIndependent
  obtain ⟨Λ, e⟩ := ((Finsupp.linearCombination X.kb fun i => l (β i)) ∘ₗ h.repr).exists_extend
  have e1 : ∀ i, Λ (algebraMap K X.L (β i)) = l (β i) := fun i => by
    have := LinearMap.congr_fun e ⟨_, Submodule.subset_span ⟨i, rfl⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h.repr_eq_single i _ rfl] at this
    simpa using this
  refine ⟨Λ, fun y => ?_⟩
  rw [← β.linearCombination_repr y]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, algebraMap_smul_constant_extension hX, map_smul, e1, algebraMap_smul]

theorem exists_linear_equations_for_mem_span {I : Type} [Fintype I] (U : Submodule ka K) (y : I → K) : ∃ (r : ℕ) (l : I → Fin r → ka), ∀ (X : Ce ka K) (a : I → X.kb), X.IsValidConstantExtension →
    (∑ w, a w • algebraMap K X.L (y w) ∈ Submodule.span X.kb (algebraMap K X.L '' U) ↔ ∀ u, ∑ w, a w * algebraMap ka _ (l w u) = 0) := by
  have : Module.Finite ka (Submodule.span ka (Set.range y)) := Module.Finite.span_of_finite _ (Set.finite_range _)
  obtain ⟨r, b, h⟩ := exists_isBasisModulo_of_finite (Submodule.span ka (Set.range y)) U
  choose l hl using fun w => h.2.2 (y w) (Submodule.subset_span ⟨w, rfl⟩)
  obtain ⟨g, hg⟩ := (U.mkQ ∘ₗ Fintype.linearCombination ka b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun m hm => h.2.1 m ((Submodule.Quotient.mk_eq_zero U).1 hm))
  have e : ∀ w, g (U.mkQ (y w)) = l w := fun w => by
    rw [show U.mkQ (y w) = U.mkQ _ from (Submodule.Quotient.eq U).2 (hl w)]
    exact LinearMap.congr_fun hg (l w)
  refine ⟨r, l, fun X a hX => ⟨fun H u => ?_, fun H => ?_⟩⟩
  · obtain ⟨Λ, q⟩ := exists_linearForm_extension hX (Algebra.linearMap ka X.kb ∘ₗ LinearMap.proj u ∘ₗ g ∘ₗ U.mkQ)
    have : Submodule.span X.kb (algebraMap K X.L '' U) ≤ LinearMap.ker Λ := Submodule.span_le.2 (by
      rintro _ ⟨z, hz, rfl⟩
      simp [q, (Submodule.Quotient.mk_eq_zero U).2 hz])
    simpa only [LinearMap.mem_ker, map_sum, map_smul, q, LinearMap.comp_apply, e, smul_eq_mul, Algebra.linearMap_apply, LinearMap.proj_apply] using this H
  · have : ∑ w, a w • algebraMap K X.L (y w) = ∑ w, a w • algebraMap K X.L (y w - ∑ u, l w u • b u) := by
      simp only [map_sub, map_sum, algebraMap_smul_constant_extension hX, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, H, zero_smul, Finset.sum_const_zero, sub_zero]
    rw [this]
    exact sum_mem fun w _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hl w, rfl⟩)

variable {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} {T : Finset (P ka K)} {σ : Type}
theorem definable_mem_span_image (H : SumRepresentationHypotheses ka C S T) {f : (X : Ce ka K) → (σ → X.kb) → X.L} (h : IsPolynomialFamily₂ ka σ f) (U : Submodule ka K) :
    D1 ka C σ fun X a => f X a ∈ Submodule.span X.kb (algebraMap K X.L '' U) := by
  obtain ⟨e, y, p, q⟩ := exists_common_polyFamily_coords (I := Unit) (f := fun _ => f) fun _ => h
  obtain ⟨r, l, hl⟩ := exists_linear_equations_for_mem_span U y
  obtain ⟨g, f1, f2⟩ := (isRepresentedBySum_indicator_zeroLocus_and_comp_aeval H fun u : Fin r => ∑ w, p ((), w) * MvPolynomial.C (l w u)).1
  refine ⟨g, f1, fun X ι a hX => ?_⟩
  rw [f2 X ι a hX]
  simp only [q () X a hX, hl X _ hX, map_sum, map_mul, MvPolynomial.aeval_C]

theorem linearFormExtension_of_premises : FreeVariableSumClosure → E0 → PointsAreDegreeOnePlaces → K1 := by
  intro kit hE pt ka K _ _ _ C _ S T ok hT σ τ _
  have H : SumRepresentationHypotheses ka C S T := ⟨pt, kit, ok, hT⟩
  refine ⟨fun h h' a b => isRepresentedBySum_add_and_mul H (F := fun X _ => h X) (F' := fun X _ => h' X) a b, fun h a => isRepresentedBySum_finsum_sumElim H (F := fun X _ => h X) a,
    fun h p ⟨g, g1, g2⟩ => ?_, fun f hf => ⟨fun f' hf' => ?_, ?_, ?_, fun x => ?_⟩⟩
  · obtain ⟨u, u1, u2⟩ := (isRepresentedBySum_indicator_zeroLocus_and_comp_aeval H p).2 g g1
    exact ⟨u, u1, fun X ι a hX => (u2 X ι a hX).trans (g2 X ι _ hX)⟩
  · obtain ⟨l, hl⟩ := hf
    obtain ⟨l', hl'⟩ := hf'
    refine ⟨⟨l ++ l', fun X a hX => by rw [List.map_append, List.sum_append, ← hl X a hX, ← hl' X a hX]⟩,
      l.flatMap fun y => l'.map fun y' => (y.1 * y'.1, y.2 * y'.2), fun X a hX => ?_⟩
    simp only [hl X a hX, hl' X a hX]
    clear hl
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ← ih, List.map_cons, List.sum_cons, add_mul, List.map_map, ← List.sum_map_mul_left]
      simp only [Function.comp_def, map_mul, smul_mul_smul_comm]
  · obtain ⟨l, hl⟩ := hf
    refine ⟨l.map fun y => (y.1 ^ Nat.card ka, y.2), fun X a hX => ?_⟩
    simp only [hl X a hX, map_list_sum, List.map_map, Function.comp_def, Algebra.smul_def, map_mul, map_pow, hX.2.2.2.2.2.1, AlgEquiv.commutes]
  · exact d1_congr (definable_mem_span_image H hf ⊥) fun X a _ => by simp
  · let U : Submodule ka K := { x.1.toAddSubgroup.toAddSubmonoid with smul_mem' := fun c y hy => by rw [Algebra.smul_def]; exact mul_mem (x.2.1 c) hy }
    exact d1_congr (definable_mem_span_image H hf U) fun X a hX => (((hE ka K X ℚ 1 hX le_rfl).2.2.2.2.2.2 x).2.2 _).symm
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

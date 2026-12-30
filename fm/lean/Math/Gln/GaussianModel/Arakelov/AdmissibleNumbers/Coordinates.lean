import Gln.GaussianModel.Arakelov.Digits.Main
import Gln.GaussianModel.Arakelov.MatrixModules.FreeModuleSections

set_option backward.isDefEq.respectTransparency false
namespace Arakelov.Good
open Function Finset Filter TensorProduct
open GaussianVarieties (Qbar)
variable {I : Type} {u : I → ℕ}

theorem exists_numerator {r : I → ℚ} (h : Digits u fun i => (r i : Qbar)) : ∃ D : ℤ, D ≠ 0 ∧ ∃ y : I → ℤ, Digits u y ∧ ∀ i, y i = D ^ (u i + 1) * r i := by
  have := IsIntegralClosure.isLocalization ℤ ℚ Qbar (integralClosure ℤ Qbar)
  obtain ⟨_, ⟨D, ne, rfl⟩, g, -, e⟩ := h.clear (Algebra.algebraMapSubmonoid (integralClosure ℤ Qbar) (nonZeroDivisors ℤ))
  choose y eq using fun i => (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (x := D ^ (u i + 1) * r i)).1 <|
    (isIntegral_algebraMap_iff (B := Qbar)).1 (by convert (g i).2 using 1; simp [mem_integralClosure_iff, show (g i).1 = _ from e i])
  have k : Digits u fun i => (y i : Qbar) := ((Digits.power (D : Qbar) (Short.refl.add (.const 1))).mul h).congr fun i => by simpa using congrArg (Rat.cast : ℚ → Qbar) (eq i).symm
  obtain ⟨n, few, le⟩ := (k.map (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)).norm_le
  exact ⟨D, nonZeroDivisors.ne_zero ne, y, .intCast (few.mono fun i => by rify; simpa using le i), eq⟩

theorem exists_coords {x : I → Qbar} (h : Digits u x) :
    ∃ (s : Finset I) (D : ℤ) (y : s → I → ℤ), D ≠ 0 ∧ (∀ l, Digits u (y l)) ∧ ∀ i, D ^ (u i + 1) * x i = ∑ l, y l i * x l := by
  classical
  obtain ⟨S, n, fin, few, cost⟩ := h.cost
  let K := IntermediateField.adjoin ℚ S
  have := fin.to_subtype
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  choose z k e using fun i => HasGeneratedWeightLeCost.lift (S := K.val ⁻¹' S) K.val.toRingHom
    ((Set.image_preimage_eq_of_subset (f := K.val) fun x m => ⟨⟨x, IntermediateField.subset_adjoin _ _ m⟩, rfl⟩).symm ▸ cost i)
  have digits : Digits u z := .cost_digits_of_hasFewDigits (fin.preimage Subtype.val_injective.injOn) few k
  obtain ⟨s, top⟩ := ((Submodule.fg_iff_compact (⨆ i, ℚ ∙ z i)).1 (IsNoetherian.noetherian _)).exists_finset_of_le_iSup (ℚ ∙ z ·) le_rfl
  let f := Fintype.linearCombination ℚ fun l : s => z l
  obtain ⟨g, inv⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, rfl⟩ := g.exists_extend
  have sum (i) : f (g (z i)) = z i := congr(($inv ⟨z i, top.trans (iSup₂_le fun l m => (Submodule.span_singleton_le_iff_mem _ f.range).2 ⟨Pi.single ⟨l, m⟩ 1, by simp [f]⟩)
    (Submodule.mem_iSup_of_mem i (Submodule.mem_span_singleton_self _))⟩).1)
  choose D ne y d eq using fun l => exists_numerator (u := u) (r := fun i => g (z i) l) <| by
    obtain ⟨a, e⟩ := ((Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)).surjective (.proj l ∘ₗ g)
    exact (Digits.finset_sum (s := univ) fun (σ : K →ₐ[ℚ] Qbar) _ => ((Digits.const a).mul digits).map σ).congr fun i => (trace_eq_sum_embeddings Qbar).symm.trans (congrArg (Rat.cast : ℚ → Qbar) congr($e (z i)))
  refine ⟨s, ∏ l, D l, fun l i => (∏ j ∈ univ.erase l, D j) ^ (u i + 1) * y l i, prod_ne_zero_iff.2 fun l _ => ne l, fun l => (Digits.power _ (Short.refl.add (.const 1))).mul (d l), fun i => ?_⟩
  rw [← e, ← sum, Fintype.linearCombination_apply, map_sum, mul_sum]
  refine sum_congr rfl fun l m => ?_
  have := congrArg (Rat.cast : ℚ → Qbar) (eq l i)
  rw [← prod_erase_mul _ _ m, map_rat_smul, e, Rat.smul_def]; push_cast at this ⊢; rw [this]; ring

theorem exists_tmul {τ : Maass.Scale} {k A : Type} [CommRing k] [CommRing A] [Algebra k Qbar] [Algebra k A] {f : τ → Qbar ⊗[k] A} (h : Admissible f) :
    ∃ (L : Type) (_ : Fintype L) (s : L → τ → Qbar) (y : L → τ → A), (∀ l, Admissible (s l) ∧ Admissible (y l)) ∧ ∀ᶠ i in τ.𝒰, f i = ∑ l, s l i ⊗ₜ y l i := by
  obtain ⟨g, h, eq⟩ := h
  obtain ⟨V, a, b, few, p, q, e⟩ := h.tensor
  obtain ⟨s, D, y, ne, d, sum⟩ := exists_coords (digits₁_iff.1 p)
  refine ⟨s, inferInstance, fun l i => (D : Qbar)⁻¹ ^ (τ.N i + 1) * a _ l.1.2, fun l i => ∑ v, y l ⟨i, v⟩ * b i v, fun l =>
    ⟨((Digits.power _ (Short.refl.add (.const 1))).mul (.const _)).admissible .refl,
      (Digits.sum (s := fun _ => univ) ((((d l).map (Int.castRingHom A)).mul (digits₁_iff.1 q)).comp (.map id fun _ => Subtype.val)) few).admissible .refl⟩, eq.mono fun i eq => ?_⟩
  simp only [show f i = g i by simp [eq], e, tmul_sum, ← zsmul_eq_mul, ← smul_tmul]
  refine .trans (sum_congr rfl fun v _ => .trans (congrArg (· ⊗ₜ _) ?_) (sum_tmul ..)) sum_comm
  simp only [zsmul_eq_mul, mul_left_comm (y .. : Qbar), ← mul_sum, ← sum]; simp [ne]

end Arakelov.Good

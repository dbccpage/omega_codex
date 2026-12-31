import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Main
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.FunctionFields
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.FieldExtension
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.VandermondeRecurrence
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.SmallFields.Main
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Words.Main

noncomputable section
namespace FiniteCoverTheory.Isolation.Setting
open GaussianFoundations Set Real Filter Module IntermediateField
variable {Z : Flow} (S : Setting Z) {K : Type} [Field K] [Algebra ℝ K] {k : Subfield K} {C₀ : ℕ}

theorem finite_type (real : Realisable k C₀) : ∃ F : Finset K, (∀ x ∈ F, ∃ p, ∃ g ∈ S.values p, algebraMap ℝ K g = x) ∧
    ∀ p, ∀ g ∈ S.values p, algebraMap ℝ K g ∈ adjoin k (F : Set K) := by
  classical
  obtain ⟨C, e, e0, h⟩ := S.linear_one K (2 * C₀) one_pos
  let F := ((finite_log_le (exp (C * 1))).toFinset.biUnion S.values).image (algebraMap ℝ K)
  let k' := (adjoin k (F : Set K)).toSubfield
  have mem {x : K} : x ∈ k' ∙ (1 : K) ↔ x ∈ k' := Submodule.mem_span_singleton.trans ⟨fun ⟨a, e⟩ => e ▸ k'.mul_mem a.2 k'.one_mem, fun m => ⟨⟨x, m⟩, mul_one x⟩⟩
  have one : finrank k' (k' ∙ (1 : K)) = 1 := finrank_span_singleton one_ne_zero
  suffices ∀ n : ℕ, ∀ p : Nat.Primes, log p ≤ n → ∀ g ∈ S.values p, algebraMap ℝ K g ∈ k' from
    ⟨F, Finset.forall_mem_image.2 fun g m => (Finset.mem_biUnion.1 m).imp fun _ a => ⟨g, a.2, rfl⟩, fun p => this _ p (Nat.le_ceil _)⟩
  intro n
  induction n with
  | zero => exact fun p l => absurd (log_prime_pos p) (by simpa using l)
  | succ n ih =>
    intro p l g v
    by_contra out
    have := h k' (real.of_le fun x m => (adjoin k _).algebraMap_mem ⟨x, m⟩) (k' ∙ 1) (by omega) 1 le_rfl {p} fun _ m => ?_
    · exact out (subset_adjoin _ _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨p, by simpa using this, v⟩)))
    rw [Finset.mem_singleton.1 m]
    refine ⟨g, v, k' ∙ 1, ⟨inferInstance, by simp⟩, fun y a b => by_contra fun ne => out ?_, ?_⟩
    · simpa [Algebra.smul_def, ne] using k'.div_mem (mem.1 b) (mem.1 a)
    refine le_trans (le_of_eq ?_) (exp_nonneg _)
    rw [Nat.cast_eq_zero, ← ncard_empty Nat.Primes]
    refine congrArg _ (eq_empty_of_forall_notMem fun q ⟨l', g, v, no⟩ => no (.of_le (by positivity) fun y m => ?_))
    rw [Algebra.smul_def]; exact mem.2 (k'.mul_mem (ih q (by push_cast at l; linarith) g v) (mem.1 m))

def AlgebraicOver (k : Subfield K) : Prop := ∀ p, ∀ g ∈ S.values p, IsAlgebraic k (algebraMap ℝ K g)

variable {S}

theorem AlgebraicOver.exists_space (h : S.AlgebraicOver k) (real : Realisable k C₀) :
    ∃ U : Submodule k K, FiniteDimensional k U ∧ ∀ p, ∀ g ∈ S.values p, algebraMap ℝ K g ∈ U := by
  obtain ⟨F, sub, mem⟩ := S.finite_type real
  refine ⟨(adjoin k (F : Set K)).toSubmodule, finiteDimensional_adjoin fun x m => ?_, mem⟩
  obtain ⟨p, g, v, rfl⟩ := sub x m
  exact (h p g v).isIntegral

variable (geo : ∀ z, S.f z = 0 ∨ (fun r => (S.f (z ^ r) : ℂ)) ∈ geometric)
include geo

theorem mem_of_sparse (real : Realisable k C₀) (U : Submodule k K) [FiniteDimensional k U] (sparse : Sparse {q | ∃ g ∈ S.values q, algebraMap ℝ K g ∉ U})
    {p z} (good : p ∈ S.Λ.good) (w : S.Λ.IsPower p z) : algebraMap ℝ K (S.f z) ∈ U ∧ IsAlgebraic k (algebraMap ℝ K (S.f z)) := by
  obtain e | g := geo z
  · simp [e, isAlgebraic_zero]
  obtain ⟨n, pos, c⟩ := w
  simpa using geometric_mem g (((tendsto_id.const_mul_atTop' pos).eventually (S.linear_power real U sparse good)).mono
    fun r h => h _ (pow_mul (S.Λ.cls p) n r ▸ c.pow r)) 1

theorem algebraicOver [Uncountable k] (real : Realisable k C₀) : S.AlgebraicOver k := by
  classical
  obtain ⟨F, -, mem⟩ := S.finite_type real
  have h : ∀ k' ≥ k, (F : Set K) ⊆ k' → S.AlgebraicOver k' := fun k' l s p g v =>
    isAlgebraic_algebraMap (⟨_, adjoin_le_subfield k _ (range_subset_iff.2 fun x => l x.2) s (mem p g v)⟩ : k')
  clear mem
  induction F using Finset.induction generalizing k C₀ with
  | empty => exact h k le_rfl (by simp)
  | insert x F _ ih =>
    have le : k ≤ k⟮x⟯.toSubfield := fun y m => k⟮x⟯.algebraMap_mem ⟨y, m⟩
    have := (Subfield.inclusion le).injective.uncountable
    have alg := ih (real.of_le le) fun k' l s => h k' (le.trans l) (by simpa [insert_subset_iff] using ⟨l (mem_adjoin_simple_self k x), s⟩)
    by_cases t : IsAlgebraic k x
    · have := isAlgebraic_adjoin_simple t.isIntegral
      exact fun p g v => IsAlgebraic.restrictScalars k (S := k⟮x⟯) (alg p g v)
    obtain ⟨U, fin, mem⟩ := alg.exists_space (real.of_le le)
    obtain ⟨B, proper⟩ := @Poles.exists_frame _ _ k _ x t U fin (⋃ p, algebraMap ℝ K '' S.values p)
      (countable_iUnion fun p => (S.values p).countable_toSet.image _) (iUnion_subset fun p => image_subset_iff.2 (mem p))
    obtain ⟨W, _, sparse⟩ := Poles.exists_space real fun p g v => proper _ (mem_iUnion.2 ⟨p, g, v, rfl⟩)
    intro p g v
    obtain ⟨good, z, c, rfl⟩ := S.mem_values.1 v
    exact (mem_of_sparse geo real W sparse good (Local.isPower_of_isConj c)).2

theorem proposition103 [Uncountable k] {l} (h : HasScales k l) : ∃ U : Submodule k K, FiniteDimensional k U ∧
    ∀ p ∈ S.Λ.good, ∀ z, S.Λ.IsPower p z → algebraMap ℝ K (S.f z) ∈ U ∧ IsAlgebraic k (algebraMap ℝ K (S.f z)) := by
  obtain ⟨C, real⟩ := h.realisable
  obtain ⟨U, fin, mem⟩ := (algebraicOver geo real).exists_space real
  have : {q | ∃ g ∈ S.values q, algebraMap ℝ K g ∉ U} = ∅ := eq_empty_of_forall_notMem fun q ⟨g, v, no⟩ => no (mem q g v)
  exact ⟨U, fin, fun p good z => mem_of_sparse geo real U (this ▸ ⟨0, by simp⟩) good⟩

theorem exists_over : ∃ E : Subfield ℝ, NumberField E ∧ S.Over E := by
  let G := {g | ∃ p ∈ S.Λ.good, ∃ z, S.Λ.IsPower p z ∧ S.f z = g}
  have alg : ∀ g ∈ G, IsAlgebraic ℚ g := by
    rintro _ ⟨p, good, z, w, rfl⟩
    obtain ⟨K, _, _, k, _, ⟨l, h⟩, gelfond, -⟩ := exists_scales (S.f z)
    obtain ⟨U, -, a⟩ := proposition103 geo h
    exact gelfond (a p good z w).2
  obtain ⟨K, _, _, k, _, ⟨l, h⟩, -, liouville⟩ := exists_scales 0
  obtain ⟨U, _, mem⟩ := proposition103 geo h
  obtain ⟨B, sub, span, free⟩ := exists_linearIndependent ℚ G
  have : Finite B := by
    refine LinearIndependent.finite (R := k) (f := fun g : B => (⟨algebraMap ℝ K g, ?_⟩ : U)) (.of_comp U.subtype ?_)
    · obtain ⟨p, good, z, w, e⟩ := sub g.2
      exact e ▸ (mem p good z w).1
    exact linearIndependent_iff_finset_linearIndependent.2 fun s =>
      liouville s (·.1.1) (fun g => alg _ (sub g.1.2)) (free.comp _ Subtype.val_injective)
  have := finiteDimensional_adjoin (K := ℚ) fun g m => (alg g (sub m)).isIntegral
  refine ⟨(adjoin ℚ B).toSubfield, (.of_module_finite ℚ (adjoin ℚ B)), fun p good z w => ?_⟩
  exact (Submodule.span_le (p := (adjoin ℚ B).toSubmodule)).2 (subset_adjoin ℚ B) (span ▸ Submodule.subset_span ⟨p, good, z, w, rfl⟩)

end FiniteCoverTheory.Isolation.Setting

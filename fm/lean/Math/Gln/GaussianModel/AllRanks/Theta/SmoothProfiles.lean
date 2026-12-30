import Gln.GaussianModel.AllRanks.TestFunctions.Operations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
namespace Grand.Theta
open Filter Topology 𝔸 Function
variable {n : ℕ} {K U : Set (Fin n → 𝔸)}

theorem exists_bump (c : IsCompact K) (o : IsOpen U) (l : K ⊆ U) :
    ∃ χ : Test (Fin n) ℝ, (∀ x, 0 ≤ χ x) ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ ∀ x ∈ K, 1 ≤ χ x := by
  obtain ⟨V, v, i, le⟩ := exists_compact_between c o l
  suffices ∃ χ : Test (Fin n) ℝ, (∀ x, 0 ≤ χ x) ∧ support χ ⊆ V ∧ ∀ x ∈ K, 1 ≤ χ x from
    this.imp fun χ h => ⟨h.1, .of_support_subset_isCompact v h.2.1, (closure_minimal h.2.1 v.isClosed).trans le, h.2.2⟩
  refine c.induction_on ⟨0, by simp⟩ (fun _ _ l ⟨χ, a, b, c⟩ => ⟨χ, a, b, fun x m => c x (l m)⟩)
    (fun _ _ ⟨χ, a, b, c⟩ ⟨χ', a', b', c'⟩ => ⟨χ + χ', fun x => add_nonneg (a x) (a' x), (support_add χ χ').trans (Set.union_subset b b'),
      fun x m => m.elim (fun m => le_add_of_le_of_nonneg (c x m) (a' x)) fun m => le_add_of_nonneg_of_le (a x) (c' x m)⟩) fun x m => ?_
  have : ∀ᶠ p in 𝓝 (real x, 0), vec p.1 (finite x + p.2) ∈ V :=
    (Continuous.tendsto' (by fun_prop) _ x (by simp)).eventually (mem_interior_iff_mem_nhds.1 (i m))
  obtain ⟨A, a, B, b, sub⟩ := mem_nhds_prod_iff.1 this
  obtain ⟨N, z, lat⟩ := (divisible_ne_zero.and (eventually_lattice_subset b)).exists
  obtain ⟨f, s, cs, d, r, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) a
  have e := Test.cell_apply (cs.toSchwartzMap d) (finite x) (Nat.cast_ne_zero.2 z)
  generalize Test.cell (cs.toSchwartzMap d) _ _ = χ at e
  refine ⟨{y | 1 ≤ 2 * χ y}, mem_nhdsWithin_of_mem_nhds (((χ.continuous.const_mul 2).tendsto x).eventually_const_le (by simp [e, one])),
    (2 : ℝ) • χ, fun y => ?_, fun y h => ?_, fun _ => id⟩
  · have := (r ⟨real y, rfl⟩).1
    simp only [Test.smul_apply, e]; split <;> simp [this]
  · simp [e] at h
    simpa using @sub (real y, _) ⟨s (subset_tsupport _ h.2), lat _ h.1⟩

theorem exists_majorant {σ : Test (Fin n) ℝ} (c : HasCompactSupport σ) (o : IsOpen U) (l : tsupport σ ⊆ U) :
    ∃ χ : Test (Fin n) ℝ, (∀ x, 0 ≤ χ x ∧ 0 ≤ σ x + χ x) ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U := by
  obtain ⟨χ, p, s, le, one⟩ := exists_bump c o l
  obtain ⟨M, q, b⟩ := (c.isCompact_range σ.continuous).isBounded.exists_pos_norm_le
  refine ⟨M • χ, fun x => ⟨mul_nonneg q.le (p x), ?_⟩, s.mul_left (f := fun _ => M), (tsupport_mul_subset_right (f := fun _ => M)).trans le⟩
  change 0 ≤ _ + M * χ x
  by_cases z : σ x = 0
  · nlinarith [p x]
  · nlinarith [one x (subset_tsupport _ z), neg_le_of_abs_le (b _ ⟨x, rfl⟩)]

end Grand.Theta

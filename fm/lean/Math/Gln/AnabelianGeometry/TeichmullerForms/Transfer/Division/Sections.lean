import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Division.Canonical
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Division.Fibres
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FibreDivision

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Submodule Filter
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {K : IntermediateField Qbar F}
  {t e u : Set F} {s : F} {d b : ℕ} {C : Coordinates F d}

namespace Division

theorem chart_eq_divBy (ht : IsLinearSystem K t) (hs : s ∈ t)
    (h : ∀ j, forms C K (e * t ^ j) = sections K (t ^ (b + j))) :
    (chart K t s).toSubmodule = divBy (s ^ b) (chartForms C K t e s) := by
  ext f
  simp only [mem_divBy, mem_chartForms ht hs, h, mul_assoc, ← pow_add, add_comm b]
  exact ⟨fun hf => ((tendsto_add_atTop_nat b).eventually (eventually_mul_pow_mem_sections ht hs hf)).exists,
    fun ⟨_, hj⟩ => mem_chart_of_mul_pow_mem ht hs hj⟩

theorem exists_finite_generators (ht : IsLinearSystem K t) {a : ℕ}
    (h : ∀ (z : Point F) s, z.InChart t s → ∃ f ∈ u, z (f / s ^ a) ≠ 0) :
    ∃ u' ⊆ u, u'.Finite ∧ t ^ a ⊆ sections ⊤ u' := by
  choose s hs using ht.exists_inChart
  choose f hf hz using fun z => h z _ (hs z)
  obtain ⟨I, hI⟩ := Point.exists_finite_cover Set.finite_empty (fun z => (ht.pow a).finite.image (· / f z))
    fun z _ => ⟨z, Set.image_subset_iff.2 fun τ hτ => by
      have := z.div_mem (((hs z).pow a).2 τ hτ) (hz z)
      rwa [div_div_div_cancel_right₀ (pow_ne_zero a (ht.ne_zero (hs z).1))] at this⟩
  refine ⟨f '' I, Set.image_subset_iff.2 fun z _ => hf z, I.finite_toSet.image _,
    fun τ hτ => subset_span ⟨trivial, fun z => ?_⟩⟩
  obtain ⟨i, hi, h⟩ := hI z.ring z.algebraMap_mem (Set.empty_subset _)
  exact ⟨_, ⟨i, hi, rfl⟩, _, h ⟨τ, hτ, rfl⟩,
    (div_mul_cancel₀ _ (div_ne_zero_iff.1 (i.ne_zero_of_value_ne_zero (hz i))).1).symm⟩

variable (A : PeriodMap p F) (hS : Skoda F) (hU : Siegel.Uniqueness p (Fin A.genus))
include hS hU

theorem exists_skodaOn : ∃ (d : ℕ) (C : Coordinates F d) (e : Set F) (b : ℕ), SkodaOn C A.tower A.t ∧
    IsFree A.tower A.t e ∧ ∀ j, forms C A.tower (e * A.t ^ j) = sections A.tower (A.t ^ (b + j)) := by
  obtain ⟨d, C, hx⟩ := A.isSmoothLevel.exists_coordinates
  obtain ⟨e, b, h⟩ := exists_forms_eq_sections A hx A.le_tower fun z _ =>
    (A.isUnramified_tower hU z).isEtaleAt A.isLinearSystem A.le_tower
  refine ⟨d, C, e, b, skodaOn_tower hS (fun i => A.le_tower (hx i)) fun S hS hSA => ?_, h⟩
  have : ∀ᶠ n in atTop, ∀ f ∈ S, f ∈ A.level n := hS.eventually_all.2 fun f hf =>
    eventually_atTop.2 ((A.mem_tower.1 (hSA hf)).imp fun _ hn _ hm => A.level_mono hm hn)
  obtain ⟨n, hn⟩ := this.exists
  exact ⟨_, A.level_le_tower n, A.isSmoothLevel_level hU n, hn⟩

theorem eventually_chart_le_sup : ∀ᶠ w in atTop, ∀ s ∈ A.t, ∀ z : Point F, (chart A.tower A.t s).toSubmodule ≤
    divBy (s ^ w) (sections A.tower (A.t ^ w)) ⊔ fibreEquations A.t s z * (chart A.tower A.t s).toSubmodule := by
  obtain ⟨d, C, e, b, h, he, hb⟩ := exists_skodaOn A hS hU
  filter_upwards [eventually_ge_atTop (b + (d + 2))] with w hw s hs z
  obtain ⟨j, rfl⟩ : ∃ j, w = b + j := ⟨w - b, by omega⟩
  have : divBy (s ^ (b + j)) (sections A.tower (A.t ^ (b + j))) =
      divBy (s ^ b) (poleForms C A.tower A.t e s j) := by
    ext f
    simp only [mem_divBy, mem_poleForms, hb, mul_assoc, ← pow_add]
  simp only [this, chart_eq_divBy h.isLinearSystem hs hb, divBy_eq (pow_ne_zero b (h.isLinearSystem.ne_zero hs))]
  rw [mul_left_comm, ← Submodule.mul_sup]
  exact mul_le_mul' le_rfl (h.chartForms_le_sup he hs z (by omega))

end Division

open Division
variable (A : PeriodMap p F) (hS : Skoda F) (hU : Siegel.Uniqueness p (Fin A.genus))
include hS hU

theorem PeriodMap.division : A.Division := by
  obtain ⟨d, C, e, b, h, he, hb⟩ := exists_skodaOn A hS hU
  have ht := h.isLinearSystem
  intro a
  filter_upwards [eventually_ge_atTop (b + (a * (d + 1) + 1))] with j hj u hu hz
  refine le_antisymm (fun f hf => ?_) (mul_le.2 fun g hg f hf => by
    simpa only [pow_add] using mul_mem_sections (span_le.2 hu hg) hf)
  obtain ⟨i, rfl⟩ : ∃ i, j = b + (i + (a * (d + 1) + 1)) := ⟨j - (b + (a * (d + 1) + 1)), by omega⟩
  obtain ⟨u', hu'u, hu', hsec⟩ := exists_finite_generators ht hz
  rw [show a + (b + (i + (a * (d + 1) + 1))) = b + (i + 1 + a * (d + 2)) by ring, ← hb, pow_add, pow_succ,
    pow_mul, ← mul_assoc, ← mul_assoc] at hf
  rw [← hb, pow_add, ← mul_assoc]
  exact mul_le_mul' (span_mono hu'u) le_rfl <| h.forms_le (he.mul ht (ht.isFree.pow ht i)) hu' (hu'u.trans hu)
    ⟨C.topForms_le (mul_subset_sections (subset_sections_top _) (pow_subset_sections hsec _)) hf.1, hf.2⟩

theorem PeriodMap.fibreDivision : A.FibreDivision := by
  obtain ⟨d, C, e, b, h, he, hb⟩ := exists_skodaOn A hS hU
  have ht := h.isLinearSystem
  filter_upwards [eventually_ge_atTop (b + (d + 2 + d))] with j hj z s hs f hf hzero
  obtain ⟨j, rfl⟩ : ∃ i, j = b + i := ⟨j - b, by omega⟩
  have hs₀ := ht.ne_zero hs.1
  set U := span Qbar (Set.range fun y => A.θ y - z (A.θ y / s) • s)
  have hUt : U ≤ sections A.tower A.t := span_le.2 <| Set.range_subset_iff.2 fun y => by
    refine sub_mem ((mem_sections ht.nonempty).2 ⟨A.θ_mem_tower y, fun z' => ?_⟩)
      (smul_mem _ _ (subset_sections ht.subset hs.1))
    obtain ⟨s', hs'⟩ := ht.exists_inChart z'
    exact ⟨s', hs'.1, _, hs'.chart_le (A.θ_mem s' hs'.1 y), (div_mul_cancel₀ _ (ht.ne_zero hs'.1)).symm⟩
  have hl : span Qbar (linearEquations A.t s z) ≤ U := span_mono <| by
    rintro _ ⟨s', hs', rfl⟩
    obtain ⟨y, rfl⟩ := A.subset_range hs'
    exact ⟨y, rfl⟩
  have hf' : f ∈ forms C A.tower (e * A.t ^ (j + 1)) := (hb _).ge hf
  rw [← hb]
  refine h.mem_mul_forms he hs.1 (w := 0) (z := z) (by omega) (by simpa using hUt)
    (by rwa [span_mul_span, pow_zero, mul_one]) hf' ?_
  rw [zero_add, pow_one]
  refine mem_mul_chartForms ht hs.1 (fun g hg => mem_chart_of_mul_pow_mem (j := 1) ht hs.1 (by simpa using hUt hg))
    (divBy_mono hl) (div_mem_chartForms ht hs.1 hf') fun z' hz' hzU => ⟨?_, 1 * s ^ b,
      (chart_eq_divBy ht hs.1 hb).le (Subalgebra.one_mem _), _, hz'.mem_stalk ((mem_sections_pow ht).1 hf s hs.1),
      hzero z' hz' fun y => ?_, by field⟩
  · exact (A.exists_isEtaleAt C hz').imp fun _ =>
      And.imp_left ((A.isUnramified_tower hU z').isEtaleAt A.isLinearSystem A.le_tower)
  · rw [← sub_eq_zero, ← value_sub_algebraMap (hz'.chart_le (A.θ_mem s hs.1 y))]
    apply hzU
    rw [mem_divBy, sub_mul, div_mul_cancel₀ _ hs₀, ← Algebra.smul_def]
    exact subset_span ⟨y, rfl⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer

import Gln.AnabelianGeometry.TeichmullerForms.Transfer.DivisionStatement
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.TopForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Division
open Submodule
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {K W : IntermediateField Qbar F} {t t' e u u' : Set F}
  {f g : F} {d : ℕ} {C : Coordinates F d}

theorem subset_sections (h : t ⊆ K) : t ⊆ sections K t := fun _ hs => mem_sections_of_mem hs (h hs)

theorem subset_sections_top (t : Set F) : t ⊆ sections ⊤ t := subset_sections fun _ _ => trivial

theorem mul_subset_sections (h : u ⊆ sections K t) (h' : u' ⊆ sections K t') :
    u * u' ⊆ sections K (t * t') :=
  Set.mul_subset_iff.2 fun _ hf _ hg => mul_mem_sections (h hf) (h' hg)

theorem pow_subset_sections (h : u ⊆ sections K t) (n : ℕ) : u ^ n ⊆ sections K (t ^ n) := by
  induction n with
  | zero => exact subset_sections isLinearSystem_one.subset
  | succ n ih => simpa only [pow_succ] using mul_subset_sections ih h

theorem exists_missed_value (C : Coordinates F d) {ι : Type} [Finite ι] (y : ι → F) (h : d < Nat.card ι) :
    ∃ c : ι → Qbar, ∀ z : Point F, ∃ i, y i - algebraMap Qbar F (c i) ∉ z.ring.nonunits := by
  have hy : ¬ AlgebraicIndependent Qbar y := fun hy => by
    have := hy.cardinalMk_le_trdeg
    rw [← C.isTranscendenceBasis.cardinalMk_eq_trdeg, ← Nat.cast_card, Cardinal.mk_fin] at this
    exact h.not_ge (by exact_mod_cast this)
  rw [algebraicIndependent_iff] at hy
  push Not at hy
  obtain ⟨P, hP, hP₀⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, MvPolynomial.eval c P ≠ 0 := by
    by_contra! hc
    exact hP₀ (MvPolynomial.funext (by simpa using hc))
  refine ⟨c, fun z => ?_⟩
  by_contra! hz
  have hy : ∀ i, y i ∈ z.ring := fun i => by
    simpa using add_mem (z.ring.nonunits_subset (hz i)) (z.algebraMap_mem (c i))
  have := z.value_aeval hy P
  rw [hP, funext fun i => (z.value_eq_iff (hy i)).2 (hz i)] at this
  exact hc (by simpa using this.symm)

theorem exists_projection (C : Coordinates F d) (hu : u.Finite) (h : 0 ∈ u ∨ d + 1 < u.ncard) :
    ∃ u' : Set F, u'.Finite ∧ u'.ncard < u.ncard ∧ u' ⊆ span Qbar u ∧ u ⊆ sections ⊤ u' := by
  by_cases h₀ : 0 ∈ u
  · refine ⟨u \ {0}, hu.sdiff, Set.ncard_sdiff_singleton_lt_of_mem h₀ hu, fun f hf => subset_span hf.1,
      fun f hf => ?_⟩
    rcases eq_or_ne f 0 with rfl | hf₀
    exacts [zero_mem _, subset_sections_top _ ⟨hf, hf₀⟩]
  replace h := h.resolve_left h₀
  obtain ⟨s, hs⟩ := Set.nonempty_of_ncard_ne_zero (s := u) (by omega)
  have hs₀ : s ≠ 0 := ne_of_mem_of_not_mem hs h₀
  have : Finite ↥(u \ {s}) := hu.sdiff.to_subtype
  have hcard : Nat.card ↥(u \ {s}) = u.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hs
  obtain ⟨c, hc⟩ := exists_missed_value C (fun f : ↥(u \ {s}) => f.1 / s) (by omega)
  set π := fun f : ↥(u \ {s}) => f.1 - c f • s
  have hsπ : s ∈ sections ⊤ (Set.range π) := subset_span ⟨trivial, fun z => by
    obtain ⟨i, hi⟩ := hc z
    rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hi
    refine ⟨_, ⟨i, rfl⟩, _, hi.2, ?_⟩
    rw [eq_inv_mul_iff_mul_eq₀ hi.1, sub_mul, div_mul_cancel₀ _ hs₀, ← Algebra.smul_def]⟩
  refine ⟨Set.range π, Set.finite_range _, (Finite.card_range_le π).trans_lt (by omega), ?_, fun f hf => ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact sub_mem (subset_span f.2.1) (smul_mem _ _ (subset_span hs))
  · rcases eq_or_ne f s with rfl | hfs
    · exact hsπ
    · exact (sub_mem_iff_left _ (smul_mem _ (c ⟨f, hf, hfs⟩) hsπ)).1
        (subset_sections_top _ ⟨⟨f, hf, hfs⟩, rfl⟩)

theorem exists_reduction (C : Coordinates F d) (hu : u.Finite) : ∃ u' : Set F,
    u'.Finite ∧ 0 ∉ u' ∧ u'.ncard ≤ d + 1 ∧ u' ⊆ span Qbar u ∧ u ⊆ sections ⊤ u' := by
  induction hn : u.ncard using Nat.strong_induction_on generalizing u with | _ n ih =>
  by_cases! h : 0 ∈ u ∨ d + 1 < u.ncard
  · obtain ⟨u₁, hu₁, hlt, hspan, hsec⟩ := exists_projection C hu h
    obtain ⟨u', hu', h₀, hle, hspan', hsec'⟩ := ih _ (hn ▸ hlt) hu₁ rfl
    exact ⟨u', hu', h₀, hle, hspan'.trans (span_le.2 hspan), hsec.trans (sections_le_of_subset hsec')⟩
  · exact ⟨u, hu, h.1, h.2, subset_span, subset_sections_top u⟩

abbrev forms (C : Coordinates F d) (K : IntermediateField Qbar F) (e : Set F) : Submodule Qbar F :=
  C.topForms e ⊓ K.toSubalgebra.toSubmodule

@[simp] theorem forms_top : forms C ⊤ e = C.topForms e := inf_eq_left.2 fun _ _ => trivial

theorem forms_mono (h : W ≤ K) : forms C W e ≤ forms C K e := fun _ hf => ⟨hf.1, h hf.2⟩

theorem mul_mem_forms (hg : g ∈ sections K u) (hf : f ∈ forms C K e) : g * f ∈ forms C K (e * u) :=
  ⟨mul_comm f g ▸ C.mul_mem_topForms hf.1 hg, K.mul_mem (mem_of_mem_sections hg) hf.2⟩

theorem sections_mul_forms_le (a j : ℕ) :
    sections K (t ^ a) * forms C K (e * t ^ j) ≤ forms C K (e * t ^ (j + a)) :=
  mul_le.2 fun _ hg _ hf => by simpa only [pow_add, mul_assoc] using mul_mem_forms hg hf

structure SkodaOn (C : Coordinates F d) (K : IntermediateField Qbar F) (t : Set F) : Prop where
  isLinearSystem : IsLinearSystem K t
  x_mem : ∀ i, C.x i ∈ K
  forms_le : ∀ {e u : Set F} {a : ℕ}, IsFree K t e → u.Finite → u ⊆ sections K (t ^ a) →
    forms C K (e * t * u ^ (d + 2)) ≤ span Qbar u * forms C K (e * t ^ (a * (d + 1) + 1))

theorem skodaOn_level (hS : Skoda F) (hW : IsSmoothLevel W t) (hx : ∀ i, C.x i ∈ W) : SkodaOn C W t := by
  refine ⟨hW.isLinearSystem, hx, fun {e u a} he hu hut f hf => ?_⟩
  obtain ⟨u', hu', h₀, hle, hspan, hsec⟩ := exists_reduction C hu
  have hf' : f ∈ C.topForms (e * t * u' ^ (d + 2)) :=
    C.topForms_le (mul_subset_sections (subset_sections_top _) (pow_subset_sections hsec _)) hf.1
  rcases u'.eq_empty_or_nonempty with rfl | hne
  · obtain rfl : f = 0 := by simpa [Coordinates.topForms] using hf'
    exact zero_mem _
  have hut' : u' ⊆ sections W (t ^ a) := hspan.trans (span_le.2 hut)
  exact mul_le_mul' (span_le.2 hspan) le_rfl <| hS d C W t e u' a (d + 1) hW.fg hx hW.isLinearSystem
    hW.smooth hW.isAlgebraic he ⟨hu', hne, h₀, fun _ h => mem_of_mem_sections (hut' h)⟩ hut' hle f hf' hf.2

theorem skodaOn_tower (hS : Skoda F) (hx : ∀ i, C.x i ∈ K)
    (hK : ∀ S : Set F, S.Finite → S ⊆ K → ∃ W ≤ K, IsSmoothLevel W t ∧ S ⊆ W) : SkodaOn C K t := by
  refine ⟨?_, hx, fun {e u a} he hu hut f hf => ?_⟩
  · obtain ⟨W, hWK, hW, -⟩ := hK ∅ Set.finite_empty (Set.empty_subset _)
    exact hW.isLinearSystem.mono hWK
  obtain ⟨W, hWK, hW, h⟩ := hK (insert f (Set.range C.x ∪ (e ∪ u)))
    (((Set.finite_range _).union (he.1.finite.union hu)).insert f)
    (Set.insert_subset hf.2 (Set.union_subset (Set.range_subset_iff.2 hx)
      (Set.union_subset he.1.subset fun _ h => mem_of_mem_sections (hut h))))
  simp only [Set.insert_subset_iff, Set.union_subset_iff, Set.range_subset_iff] at h
  obtain ⟨hfW, hxW, heW, huW⟩ := h
  have he' : IsFree W t e := ⟨{ he.1 with subset := heW }, fun z => by
    obtain ⟨s, hs, h⟩ := he.2 z
    exact ⟨s, hs, fun s' hs' =>
      Point.mem_stalk_of_mem hW.isLinearSystem (h s' hs') (div_mem (heW hs') (heW hs))⟩⟩
  exact mul_le_mul' le_rfl (forms_mono hWK) <| (skodaOn_level hS hW hxW).forms_le he' hu
    (fun g hg => mem_sections_of_le (hut hg) (huW hg)) ⟨hf.1, hfW⟩

theorem SkodaOn.forms_add (h : SkodaOn C K t) (he : IsFree K t e) {j : ℕ} (hj : d + 2 ≤ j) (k : ℕ) :
    forms C K (e * t ^ (j + k)) = span Qbar (t ^ k) * forms C K (e * t ^ j) := by
  have ht := h.isLinearSystem
  refine le_antisymm ?_ ((mul_le_mul' (span_le.2 (subset_sections (ht.pow k).subset)) le_rfl).trans
    (sections_mul_forms_le k j))
  induction k with
  | zero => rw [pow_zero, ← one_eq_span_one_set, one_mul, add_zero]
  | succ k ih =>
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' (hj.trans (j.le_add_right k))
    have := h.forms_le (a := 1) (he.mul ht (ht.isFree.pow ht i)) ht.finite
      (by simpa using subset_sections ht.subset)
    rw [mul_assoc e, mul_assoc e, mul_assoc e, ← pow_succ, ← pow_add, ← pow_add,
      show i + 1 + (d + 2) = j + (k + 1) by omega, show i + (1 * (d + 1) + 1) = j + k by omega] at this
    rw [pow_succ', ← span_mul_span, mul_assoc]
    exact this.trans (mul_le_mul' le_rfl ih)

end MainClauses.AnabelianReciprocity.Forms.Transfer.Division

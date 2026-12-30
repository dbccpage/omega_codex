import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.InertiaSubgroup

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem exists_isInertiaElement_of_agree_on_finsets (x : GaloisClosureAutGroup E A) (hx1 : x ≠ 1)
    (h : ∀ s : Finset A, ∃ W : ValuationSubring A, ∃ i : GaloisClosureAutGroup E A,
      IsInertiaElement i W ∧ ∀ a ∈ s, i a = x a) :
    ∃ W : ValuationSubring A, W ≠ ⊤ ∧ IsInertiaElement x W := by
  classical
  choose Wf If hI hag using h
  let U : Ultrafilter (Finset A) := Ultrafilter.of Filter.atTop
  have hD : ∀ a : A, {s : Finset A | a ∈ s} ∈ U := by
    intro a
    have h0 : ∀ᶠ s in (Filter.atTop : Filter (Finset A)), ({a} : Finset A) ≤ s :=
      Filter.eventually_ge_atTop _
    have h1 := Ultrafilter.of_le (Filter.atTop : Filter (Finset A)) h0
    exact Filter.mem_of_superset h1 (fun s hs => by
      exact hs (Finset.mem_singleton_self a))
  let C : A → Set (Finset A) := fun a => {s | a ∈ Wf s}
  have hsub : ∀ (S T : Set (Finset A)), S ∈ U → S ⊆ T → T ∈ U :=
    fun S T hS hST => Filter.mem_of_superset hS hST
  have hinter : ∀ (S T : Set (Finset A)), S ∈ U → T ∈ U → S ∩ T ∈ U :=
    fun S T hS hT => Filter.inter_mem hS hT
  let W : ValuationSubring A :=
    { carrier := {a | C a ∈ U}
      zero_mem' := hsub Set.univ _ Filter.univ_mem (fun s _ => (Wf s).zero_mem)
      one_mem' := hsub Set.univ _ Filter.univ_mem (fun s _ => (Wf s).one_mem)
      add_mem' := fun {a b} ha hb =>
        hsub _ _ (hinter _ _ ha hb) (fun s hs => (Wf s).add_mem _ _ hs.1 hs.2)
      mul_mem' := fun {a b} ha hb =>
        hsub _ _ (hinter _ _ ha hb) (fun s hs => (Wf s).mul_mem _ _ hs.1 hs.2)
      neg_mem' := fun {a} ha => hsub _ _ ha (fun s hs => (Wf s).neg_mem _ hs)
      mem_or_inv_mem' := by
        intro a
        rcases U.mem_or_compl_mem (C a) with h1 | h1
        · exact Or.inl h1
        · right
          exact hsub _ _ h1 (fun s hs => ((Wf s).mem_or_inv_mem a).resolve_left hs) }
  have hmemW : ∀ a : A, a ∈ W ↔ C a ∈ U := fun a => Iff.rfl
  have hnot : ∀ a : A, a ∉ W ↔ (C a)ᶜ ∈ U := fun a => by
    rw [hmemW, Ultrafilter.compl_mem_iff_notMem]
  have hfix : ∀ a : A, x a ∈ W ↔ a ∈ W := by
    intro a
    have key : ∀ s ∈ {s : Finset A | a ∈ s}, (x a ∈ Wf s ↔ a ∈ Wf s) := by
      intro s hs
      rw [← hag s a hs]
      exact fixesValuationSubring_iff.mp (hI s).1 a
    rw [hmemW, hmemW]
    constructor
    · intro h1
      exact hsub _ _ (hinter _ _ h1 (hD a)) (fun s hs => (key s hs.2).mp hs.1)
    · intro h1
      exact hsub _ _ (hinter _ _ h1 (hD a)) (fun s hs => (key s hs.2).mpr hs.1)
  have hval : ∀ a : A, a ∈ W → x a - a ∈ W ∧ (x a - a = 0 ∨ (x a - a)⁻¹ ∉ W) := by
    intro a ha
    have key : ∀ s ∈ C a ∩ {s : Finset A | a ∈ s},
        x a - a ∈ Wf s ∧ (x a - a = 0 ∨ (x a - a)⁻¹ ∉ Wf s) := by
      intro s hs
      have := (valuation_lt_one_iff_mem_and_eq_zero_or (Wf s) _).mp ((hI s).2 a hs.1)
      rwa [hag s a hs.2] at this
    have hU := hinter _ _ ha (hD a)
    refine ⟨hsub _ _ hU (fun s hs => (key s hs).1), ?_⟩
    by_cases hz : x a - a = 0
    · exact Or.inl hz
    · right
      rw [hnot]
      exact hsub _ _ hU (fun s hs => ((key s hs).2.resolve_left hz))
  have hIx : IsInertiaElement x W := by
    refine ⟨fixesValuationSubring_iff.mpr hfix, fun a ha => ?_⟩
    exact (valuation_lt_one_iff_mem_and_eq_zero_or W _).mpr (hval a ha)
  refine ⟨W, ?_, hIx⟩
  intro htop
  apply hx1
  ext b
  by_contra hb
  have hb' : x b - b ≠ 0 := sub_ne_zero.mpr hb
  have := ((hval b (by rw [htop]; exact ValuationSubring.mem_top b)).2).resolve_left hb'
  apply this
  rw [htop]; exact ValuationSubring.mem_top _

end G
end PadicSections

import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDefs


namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

theorem mem_rankThreeSymbolSubgroup_iff {g : ℕ} (hg : 1 ≤ g) (f : IntWordComb (SL g)) : f ∈ rankThreeSymbolSubgroup g hg ↔
    ((∀ l, ¬ SNormal hg l → f l = 0) ∧ f [] = 0) ∧ ∀ d, 2 ≤ d →
      Finsupp.mapDomain (fun l : List (SL g) => (l : Multiset (SL g)))
        (f.filter (fun l => l.length = d)) = 0 := by
  simp only [rankThreeSymbolSubgroup, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker,
    AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.applyAddHom_apply]
  unfold Finsupp.filterAddHom
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.filter_eq_zero_iff]

theorem rankThreeLetter_injective (g : ℕ) (hg : 3 ≤ g) : Function.Injective (rankThreeLetter g hg) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [rankThreeLetter, Prod.ext_iff, Fin.ext_iff]

theorem mem_rankThreeSymbolSubgroup_of_length_filter {g : ℕ} (hg : 1 ≤ g) (q : ℕ → Prop) [DecidablePred q] (f k : IntWordComb (SL g))
    (hf : f ∈ rankThreeSymbolSubgroup g hg) (hk : ∀ l, k l = if q l.length then f l else 0) : k ∈ rankThreeSymbolSubgroup g hg := by
  rw [mem_rankThreeSymbolSubgroup_iff] at hf ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hf
  refine ⟨⟨fun l hl => by rw [hk, h1 l hl]; simp, by rw [hk, h2]; simp⟩, fun d hd => ?_⟩
  have e : k.filter (fun l => l.length = d) =
      if q d then f.filter (fun l => l.length = d) else 0 := by
    ext l
    rw [Finsupp.filter_apply, hk]
    by_cases hl : l.length = d
    · subst hl; split_ifs <;> simp_all [Finsupp.filter_apply]
    · split_ifs <;> simp_all [Finsupp.filter_apply]
  rw [e]
  split_ifs
  · exact h3 d hd
  · simp

theorem wordLengthPart_mem_rankThreeSymbolSubgroup {g : ℕ} (hg : 1 ≤ g) (f : IntWordComb (SL g)) (hf : f ∈ rankThreeSymbolSubgroup g hg) (d : ℕ) :
    wordLengthPart d f ∈ rankThreeSymbolSubgroup g hg :=
  mem_rankThreeSymbolSubgroup_of_length_filter hg (fun n => n = d) f _ hf (fun l => by simp [wordLengthPart, Finsupp.filter_apply])

theorem wordWeightPart_mem {g : ℕ} (hg : 1 ≤ g) (w : ℕ) (f : IntWordComb (SL g)) (hf : f ∈ rankThreeSymbolSubgroup g hg) (n : ℕ) :
    wordWeightPart (fun _ : SL g => w) n f ∈ rankThreeSymbolSubgroup g hg :=
  mem_rankThreeSymbolSubgroup_of_length_filter hg (fun d => d * w = n) f _ hf (fun l => by
    simp [wordWeightPart, listWeight, Finsupp.filter_apply, List.map_const', List.sum_replicate])

theorem mem_rankThreeSymbolSubgroup_of_prime_smul_mem {g : ℕ} (hg : 1 ≤ g) (p : ℕ) [Fact p.Prime] (f : IntWordComb (SL g))
    (hf : (p : ℤ) • f ∈ rankThreeSymbolSubgroup g hg) : f ∈ rankThreeSymbolSubgroup g hg := by
  have hp' : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast hp'
  rw [mem_rankThreeSymbolSubgroup_iff] at hf ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hf
  refine ⟨⟨fun l hl => ?_, ?_⟩, fun d hd => ?_⟩
  · have := h1 l hl
    simpa [hp, hp'] using this
  · simpa [hp, hp'] using h2
  · have := h3 d hd
    rw [Finsupp.filter_smul, Finsupp.mapDomain_smul] at this
    exact (smul_eq_zero.mp this).resolve_left hp

theorem single_letter_mem_rankThreeSymbolSubgroup {g : ℕ} (hg : 1 ≤ g) (e : SL g) (c : ℤ) :
    Finsupp.single [e] c ∈ rankThreeSymbolSubgroup g hg := by
  rw [mem_rankThreeSymbolSubgroup_iff]
  refine ⟨⟨fun l hl => ?_, by simp⟩, fun d hd => ?_⟩
  · rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hl trivial
  · have : (Finsupp.single [e] c).filter (fun l : List (SL g) => l.length = d) = 0 := by
      rw [Finsupp.filter_eq_zero_iff]
      intro l hl
      rw [Finsupp.single_apply, if_neg]
      rintro rfl
      simp at hl; omega
    rw [this]; simp

theorem apply_nil_of_mem_rankThreeSymbolSubgroup {g : ℕ} (hg : 1 ≤ g) (f : IntWordComb (SL g)) (hf : f ∈ rankThreeSymbolSubgroup g hg) : f [] = 0 :=
  ((mem_rankThreeSymbolSubgroup_iff hg f).1 hf).1.2

end MagnusRankThree
end PadicSections

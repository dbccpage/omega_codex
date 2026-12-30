import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.WordOperator
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitWords.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) [NeZero (qq X)]

def FinLastElement : Fin (qq X) := ⟨qq X - 1, Nat.sub_lt (NeZero.pos _) one_pos⟩

def BaseLetter (j : Fin X.J) : LetterTuple X := fun i =>
  match i with
  | Sum.inl (j', c) => if j' = j then FinLastElement X else if c = 0 then ⟨0, NeZero.pos _⟩ else FinLastElement X
  | Sum.inr _ => ⟨0, NeZero.pos _⟩

theorem exists_update_baseLetter_mem (hq : 3 ≤ qq X) (j : Fin X.J) (i : Idx X.J X.t) :
    ∃ a : Fin (qq X), Function.update (BaseLetter X j) i a ∈ Slj X j ∧
      (a : ℕ) ≠ (BaseLetter X j i : ℕ) := by
  have h1 : 1 < qq X := by omega
  rcases i with ⟨j', c⟩ | r
  · by_cases hj : j' = j
    · subst hj
      refine ⟨⟨1, h1⟩, ?_, ?_⟩
      · refine ⟨?_, fun j'' hj'' => ?_⟩
        · fin_cases c <;> simp [prj, GapLetters, BaseLetter, FinLastElement, Function.update_apply]
        · simp [prj, BackgroundLetterSet, BaseLetter, FinLastElement, Function.update_apply, hj'']
      · simp [BaseLetter, FinLastElement]; omega
    · by_cases hc : c = 0
      · subst hc
        refine ⟨⟨1, h1⟩, ?_, ?_⟩
        · refine ⟨?_, fun j'' hj'' => ?_⟩
          · simp [prj, GapLetters, BaseLetter, FinLastElement, Function.update_apply, Ne.symm hj]
          · by_cases h2 : j'' = j' <;> simp [prj, BackgroundLetterSet, BaseLetter, FinLastElement, Function.update_apply, hj'', h2]
        · simp [BaseLetter, hj]
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · refine ⟨?_, fun j'' hj'' => ?_⟩
          · simp [prj, GapLetters, BaseLetter, FinLastElement, Function.update_apply, Ne.symm hj]
          · by_cases h2 : j'' = j'
            · subst h2
              fin_cases c
              · exact absurd rfl hc
              · simp [prj, BackgroundLetterSet, BaseLetter, FinLastElement, Function.update_apply, hj'']
              · simp [prj, BackgroundLetterSet, BaseLetter, FinLastElement, Function.update_apply, hj'']
            · simp [prj, BackgroundLetterSet, BaseLetter, FinLastElement, Function.update_apply, hj'', h2]
        · simp [BaseLetter, FinLastElement, hj, hc]; omega
  · refine ⟨⟨1, h1⟩, ?_, ?_⟩
    · refine ⟨?_, fun j'' hj'' => ?_⟩
      · simp [prj, GapLetters, BaseLetter, FinLastElement, Function.update_apply]
      · simp [prj, BackgroundLetterSet, BaseLetter, FinLastElement, Function.update_apply, hj'']
    · simp [BaseLetter]

theorem baseLetter_mem_letters (hq : 3 ≤ qq X) (j : Fin X.J) : BaseLetter X j ∈ Slj X j := by
  refine ⟨?_, fun j'' hj'' => ?_⟩
  · simp [prj, GapLetters, BaseLetter, FinLastElement]
  · simp [prj, BackgroundLetterSet, BaseLetter, FinLastElement, hj'']

open Classical in
def LetterNatFinset (j : Fin X.J) : Finset (Idx X.J X.t → ℕ) :=
  (Finset.univ.filter (fun d : LetterTuple X => d ∈ Slj X j)).image (LetterToNat X)

theorem letterToNat_mem_letterNatFinset (j : Fin X.J) (d : LetterTuple X) (hd : d ∈ Slj X j) : LetterToNat X d ∈ LetterNatFinset X j := by
  classical
  unfold LetterNatFinset
  exact Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, rfl⟩

theorem span_sub_letterNatFinset_eq_top (hq : 3 ≤ qq X) (j : Fin X.J) :
    Submodule.span ℚ {v : Idx X.J X.t → ℚ | ∃ d ∈ LetterNatFinset X j, ∃ d' ∈ LetterNatFinset X j,
      v = fun i => ((d i : ℚ) - d' i)} = ⊤ := by
  classical
  set S := Submodule.span ℚ {v : Idx X.J X.t → ℚ | ∃ d ∈ LetterNatFinset X j, ∃ d' ∈ LetterNatFinset X j,
      v = fun i => ((d i : ℚ) - d' i)} with hS
  have he : ∀ i, (Pi.single i 1 : Idx X.J X.t → ℚ) ∈ S := by
    intro i
    obtain ⟨a, ha, hne⟩ := exists_update_baseLetter_mem X hq j i
    set c : ℚ := ((BaseLetter X j i : ℕ) : ℚ) - (a : ℕ) with hc
    have hc0 : c ≠ 0 := by
      rw [hc, sub_ne_zero]; exact_mod_cast (Ne.symm hne)
    have hv : (fun i' => ((LetterToNat X (BaseLetter X j) i' : ℚ) -
        LetterToNat X (Function.update (BaseLetter X j) i a) i')) = c • Pi.single i 1 := by
      funext i'
      by_cases h : i' = i
      · subst h; simp [LetterToNat, hc]
      · simp [LetterToNat, Function.update_of_ne h, Pi.single_apply, h]
    have hm : c • (Pi.single i 1 : Idx X.J X.t → ℚ) ∈ S := by
      rw [← hv]
      exact Submodule.subset_span ⟨_, letterToNat_mem_letterNatFinset X j _ (baseLetter_mem_letters X hq j), _,
        letterToNat_mem_letterNatFinset X j _ ha, rfl⟩
    have := S.smul_mem c⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  rw [eq_top_iff]
  intro x _
  rw [pi_eq_sum_univ x]
  refine S.sum_mem fun i _ => S.smul_mem _ ?_
  have : (fun j' => if i = j' then (1 : ℚ) else 0) = Pi.single i 1 := by
    funext j'; simp [Pi.single_apply, eq_comm]
  rw [this]; exact he i

end

end Hzk
end G
end PadicSections

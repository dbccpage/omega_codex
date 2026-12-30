import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.NonunitPlace

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel B

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) [NeZero (qq X)] [Finite X.k]

theorem exists_infix_not_dvd_linearForm (hq3 : 3 ≤ qq X) (j : Fin X.J) (ι : Type) [Fintype ι] (l : ι → Idx X.J X.t → ℤ)
    (hl : ∀ o, l o ≠ 0) :
    ∃ w1 : List (LetterTuple X), (∀ d ∈ w1, d ∈ Slj X j) ∧ ∀ w : List (LetterTuple X), (∀ d ∈ w, d ∈ Slj X j) → w1.IsInfix w →
      ∀ o, ¬ (((qq X ^ w.length - 1 : ℕ) : ℤ) ∣
        ∑ i, l o i * (DigitWordValue (qq X) (w.map (LetterToNat X)) i : ℤ)) := by
  classical
  set e := Fintype.equivFin ι
  have hdig : ∀ d ∈ LetterNatFinset X j, ∀ i, d i < qq X := by
    intro d hd i
    unfold LetterNatFinset at hd
    obtain ⟨d', -, rfl⟩ := Finset.mem_image.1 hd
    exact (d' i).2
  obtain ⟨w', hw'S, hw'⟩ := K4_holds (Idx X.J X.t) (qq X) (by omega) (LetterNatFinset X j) hdig
    (span_sub_letterNatFinset_eq_top X hq3 j) (Fintype.card ι) (fun r => l (e.symm r)) (fun r => hl _)
  have hpre : ∀ d ∈ w', ∃ d' : LetterTuple X, d' ∈ Slj X j ∧ LetterToNat X d' = d := by
    intro d hd
    have := hw'S d hd
    unfold LetterNatFinset at this
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 this
    exact ⟨d', (Finset.mem_filter.1 hd').2, rfl⟩
  let pre : (Idx X.J X.t → ℕ) → LetterTuple X := fun d =>
    if h : ∃ d' : LetterTuple X, d' ∈ Slj X j ∧ LetterToNat X d' = d then Classical.choose h else fun _ => ⟨0, NeZero.pos _⟩
  have hpre2 : ∀ d ∈ w', pre d ∈ Slj X j ∧ LetterToNat X (pre d) = d := by
    intro d hd
    have h := hpre d hd
    simp only [pre, dif_pos h]
    exact Classical.choose_spec h
  refine ⟨w'.map pre, ?_, ?_⟩
  · intro d hd
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
    exact (hpre2 d0 hd0).1
  · intro w hw hinf o
    have hmap : (w'.map pre).map (LetterToNat X) = w' := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id w']
      exact List.map_congr_left fun d hd => (hpre2 d hd).2
    have hinf2 : w'.IsInfix (w.map (LetterToNat X)) := by
      rw [← hmap]; exact hinf.map _
    have hwS : ∀ d ∈ w.map (LetterToNat X), d ∈ LetterNatFinset X j := by
      intro d hd
      obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
      exact letterToNat_mem_letterNatFinset X j d0 (hw d0 hd0)
    have h := hw' _ hwS hinf2 (e o)
    simp only [Equiv.symm_apply_apply, List.length_map, digitWordIntValue_eq_natCast_digitWordValue] at h
    have hc : ((qq X ^ w.length - 1 : ℕ) : ℤ) = (qq X : ℤ) ^ w.length - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (NeZero.pos _))]
      push_cast; rfl
    rw [hc]
    exact h

end

end Hzk
end G
end PadicSections

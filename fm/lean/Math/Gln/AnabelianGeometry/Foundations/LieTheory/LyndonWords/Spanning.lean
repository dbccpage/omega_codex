import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.IntermediateStatementsKey

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PadicSections
namespace G

private theorem isLyndon_singleton {X : Type} [LinearOrder X] (x : X) : LyndonWordBrackets.IsLyndon [x] :=
  ⟨by simp, fun k hk hk1 => by simp at hk1; omega⟩

private theorem std_single {X : Type} [LinearOrder X] {L : Type} [LieRing L]
    (f : X → L) (x : X) : LyndonWordBrackets.std f [x] = f x := rfl

theorem LyndonWordBrackets.spanOf (hK : LyndonWordBrackets.KeySt) : LyndonWordBrackets.SpanSt := by
  intro R _ X _ L _ _ f j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  match j, ih with
  | 0, _ => simp [LyndonWordBrackets.D]
  | 1, _ =>
    show Submodule.span R (Set.range f) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    apply Submodule.subset_span
    exact ⟨[x], ⟨isLyndon_singleton x, rfl⟩, std_single f x⟩
  | j + 2, ih =>
    show Submodule.span R {c | ∃ x, ∃ b ∈ LyndonWordBrackets.D R f (j + 1), c = ⁅f x, b⁆} ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨x, b, hb, rfl⟩
    have hb' := ih (j + 1) (by omega) hb
    clear hb
    induction hb' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, ⟨hw, hlen⟩, rfl⟩ := hy
      rcases lt_trichotomy [x] w with h | h | h
      · have := hK R X L f [x] w (isLyndon_singleton x) hw h
        rw [std_single] at this
        have e : ([x] : List X).length + w.length = j + 2 := by simp [hlen]; omega
        rw [e] at this
        exact this
      · subst h
        rw [std_single, lie_self]
        exact Submodule.zero_mem _
      · have := hK R X L f w [x] hw (isLyndon_singleton x) h
        rw [std_single] at this
        have e : w.length + ([x] : List X).length = j + 2 := by simp [hlen]
        rw [e] at this
        rw [← lie_skew]
        exact Submodule.neg_mem _ this
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [lie_add]; exact Submodule.add_mem _ hy hz
    | smul t y _ hy => rw [lie_smul]; exact Submodule.smul_mem _ t hy

end G
end PadicSections

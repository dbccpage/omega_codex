import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace LaminarIntervalHull

variable {I J : Type}

def H (j : J ↪ I) (o : I ↪ ℝ) (B : Set J) : Set I :=
  {i | ∃ b ∈ B, ∃ b' ∈ B, o (j b) ≤ o i ∧ o i ≤ o (j b')}

lemma pre_H (j : J ↪ I) (o : I ↪ ℝ) (B : Set J) (hB : Itv (j.trans o) B) :
    j ⁻¹' H j o B = B := by
  ext x; constructor
  · rintro ⟨b, hb, b', hb', h1, h2⟩
    exact hB b hb b' hb' x h1 h2
  · intro hx; exact ⟨x, hx, x, hx, le_rfl, le_rfl⟩

lemma interval_hull (j : J ↪ I) (o : I ↪ ℝ) (B : Set J) : Itv o (H j o B) := by
  rintro i ⟨b, hb, -, -, h1, -⟩ k ⟨-, -, b', hb', -, h2⟩ m hm1 hm2
  exact ⟨b, hb, b', hb', h1.trans hm1, hm2.trans h2⟩

lemma key (j : J ↪ I) (o : I ↪ ℝ) (B : Set J) (A : Set I) (hA : Itv o A)
    (x : I) (hx : x ∈ A) (hxH : x ∈ H j o B) (y : I) (hy : y ∈ A) (hyH : y ∉ H j o B) :
    ∃ b ∈ B, j b ∈ A := by
  obtain ⟨b, hb, b', hb', h1, h2⟩ := hxH
  by_cases c1 : o (j b) ≤ o y
  · have c2 : ¬ o y ≤ o (j b') := fun c2 => hyH ⟨b, hb, b', hb', c1, c2⟩
    rw [not_le] at c2
    exact ⟨b', hb', hA x hx y hy _ h2 c2.le⟩
  · rw [not_le] at c1
    exact ⟨b, hb, hA y hy x hx _ c1.le h1⟩

def C (j : J ↪ I) (o : I ↪ ℝ) (L : List (Set I)) (B : Set J) : Set I :=
  {i | i ∈ H j o B ∨ ∃ A ∈ L, (j ⁻¹' A).Nonempty ∧ j ⁻¹' A ⊆ B ∧ i ∈ A}

lemma pre_C (j : J ↪ I) (o : I ↪ ℝ) (L : List (Set I)) (B : Set J) (hB : Itv (j.trans o) B) :
    j ⁻¹' C j o L B = B := by
  ext x; constructor
  · rintro (h | ⟨A, -, -, hAB, hx⟩)
    · have : x ∈ j ⁻¹' H j o B := h
      rwa [pre_H j o B hB] at this
    · exact hAB hx
  · intro hx; exact Or.inl ⟨x, hx, x, hx, le_rfl, le_rfl⟩

lemma cover (j : J ↪ I) (o : I ↪ ℝ) (L : List (Set I)) (B : Set J) (hA : ∀ A ∈ L, Itv o A)
    (i : I) (hi : i ∈ C j o L B) :
    ∃ S : Set I, Itv o S ∧ i ∈ S ∧ S ⊆ C j o L B ∧ ∃ h ∈ S, h ∈ H j o B := by
  rcases hi with h | ⟨A, hAL, ⟨x, hx⟩, hAB, hiA⟩
  · exact ⟨H j o B, interval_hull j o B, h, fun k hk => Or.inl hk, i, h, h⟩
  · refine ⟨A, hA A hAL, hiA, fun k hk => Or.inr ⟨A, hAL, ⟨x, hx⟩, hAB, hk⟩, j x, hx, ?_⟩
    exact ⟨x, hAB hx, x, hAB hx, le_rfl, le_rfl⟩

lemma interval_laminar_closure (j : J ↪ I) (o : I ↪ ℝ) (L : List (Set I)) (B : Set J) (hA : ∀ A ∈ L, Itv o A) :
    Itv o (C j o L B) := by
  intro i hi k hk m hm1 hm2
  obtain ⟨S, hS, hiS, hSC, hi', hi'S, hi'H⟩ := cover j o L B hA i hi
  obtain ⟨T, hT, hkT, hTC, hk', hk'T, hk'H⟩ := cover j o L B hA k hk
  by_cases c1 : o m ≤ o hi'
  · exact hSC (hS i hiS hi' hi'S m hm1 c1)
  by_cases c2 : o hk' ≤ o m
  · exact hTC (hT hk' hk'T k hkT m c2 hm2)
  rw [not_le] at c1 c2
  exact Or.inl (interval_hull j o B hi' hi'H hk' hk'H m c1.le c2.le)

lemma Cp_C_of_Cp_preimage (j : J ↪ I) (o : I ↪ ℝ) (L : List (Set I)) (B : Set J) (hL : Lam L)
    (hAs : ∀ A ∈ L, Itv o A) (hB : Itv (j.trans o) B)
    (A : Set I) (hAL : A ∈ L) (hcp : AreCompatibleSets (j ⁻¹' A) B) : AreCompatibleSets A (C j o L B) := by
  by_cases h1 : j ⁻¹' A ⊆ B
  · by_cases hne : (j ⁻¹' A).Nonempty
    · exact Or.inl fun i hi => Or.inr ⟨A, hAL, hne, h1, hi⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have noj : ∀ x, j x ∉ A := fun x hx => by
      have : x ∈ j ⁻¹' A := hx
      rw [hne] at this; exact this
    by_cases hm : ∃ x ∈ A, x ∈ H j o B
    · obtain ⟨x, hxA, hxH⟩ := hm
      refine Or.inl fun y hy => Or.inl ?_
      by_contra hyH
      obtain ⟨b, -, hb⟩ := key j o B A (hAs A hAL) x hxA hxH y hy hyH
      exact noj b hb
    by_cases hA' : ∃ A' ∈ L, (j ⁻¹' A').Nonempty ∧ j ⁻¹' A' ⊆ B ∧ A ⊆ A'
    · obtain ⟨A', hA'L, hne', hA'B, hAA'⟩ := hA'
      exact Or.inl fun i hi => Or.inr ⟨A', hA'L, hne', hA'B, hAA' hi⟩
    refine Or.inr (Or.inr (Set.disjoint_left.mpr ?_))
    rintro i hiA (hiH | ⟨A', hA'L, ⟨x, hx⟩, hA'B, hiA'⟩)
    · exact hm ⟨i, hiA, hiH⟩
    · rcases hL A hAL A' hA'L with h | h | h
      · exact hA' ⟨A', hA'L, ⟨x, hx⟩, hA'B, h⟩
      · exact noj x (h hx)
      · exact Set.disjoint_left.mp h hiA hiA'
  rcases hcp with h | h | h
  · exact absurd h h1
  ·
    refine Or.inr (Or.inl ?_)
    rintro i (⟨b, hb, b', hb', h2, h3⟩ | ⟨A', hA'L, ⟨x, hx⟩, hA'B, hiA'⟩)
    · exact hAs A hAL (j b) (h hb) (j b') (h hb') i h2 h3
    · rcases hL A' hA'L A hAL with h' | h' | h'
      · exact h' hiA'
      · exact absurd (fun y hy => hA'B (h' hy)) h1
      · exact absurd (h (hA'B hx)) (Set.disjoint_left.mp h' hx)
  ·
    obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp h1
    have hxH : j x ∉ H j o B := fun hh => by
      have : x ∈ j ⁻¹' H j o B := hh
      rw [pre_H j o B hB] at this; exact hxB this
    refine Or.inr (Or.inr (Set.disjoint_left.mpr ?_))
    rintro i hiA (hiH | ⟨A', hA'L, ⟨y, hy⟩, hA'B, hiA'⟩)
    · obtain ⟨b, hb, hbA⟩ := key j o B A (hAs A hAL) i hiA hiH (j x) hxA hxH
      exact Set.disjoint_left.mp h hbA hb
    · rcases hL A hAL A' hA'L with h' | h' | h'
      · exact hxB (hA'B (h' hxA))
      · exact Set.disjoint_left.mp h (h' hy) (hA'B hy)
      · exact Set.disjoint_left.mp h' hiA hiA'

end LaminarIntervalHull

theorem LaminarIntervalHull.main : ModuliFrameLemmas.CompatibleIntervalsLift := by
  intro I J _ j o L B hL hAs hB hcp
  exact ⟨LaminarIntervalHull.C j o L B, LaminarIntervalHull.pre_C j o L B hB, LaminarIntervalHull.interval_laminar_closure j o L B hAs,
    fun A hAL => LaminarIntervalHull.Cp_C_of_Cp_preimage j o L B hL hAs hB A hAL (hcp A hAL)⟩

end PadicSections.GrothendieckTeichmullerTheory
end

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceNormalForm.NormalForm

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceNormalForm

section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (ch : G →* Multiplicative (ZMod p))

lemma exists_pairMoveRelated_second_pair_value_zero (h q : G × G) (l : List (G × G)) (h1 : zmodCharacterValue ch h.1 = 1) (h2 : zmodCharacterValue ch h.2 = 0) :
    ∃ h' z : G × G, pairMoveRelated (h :: q :: l) (h' :: z :: l) ∧ zmodCharacterValue ch h'.1 = 1 ∧ zmodCharacterValue ch h'.2 = 0 ∧
      zmodCharacterValue ch z.1 = 0 ∧ zmodCharacterValue ch z.2 = 0 := by
  by_cases hq : zmodCharacterValue ch q.1 = 0 ∧ zmodCharacterValue ch q.2 = 0
  · exact ⟨h, q, pairMoveRelated_refl _, h1, h2, hq.1, hq.2⟩
  obtain ⟨q1, r1, a1, b1⟩ := exists_pairMoveRelated_value_one_zero ch q l hq
  obtain ⟨q2, r2, a2, b2⟩ := exists_pairMoveRelated_value_zero_neg_one ch q1 l a1 b1
  have r3 := moveRel_mixingMove h q2 l
  have r4 := pairMoveRelated_snd_mul_fst_zpow 1 (h.1, mixingElement h q2 * h.2)
    ((mixingElement h q2 * q2.1 * (mixingElement h q2)⁻¹, q2.2 * (mixingElement h q2)⁻¹) :: l)
  refine ⟨_, _, pairMoveRelated_trans (pairMoveRelated_cons h (pairMoveRelated_trans r1 r2)) (pairMoveRelated_trans r3 r4), h1, ?_, ?_, ?_⟩
  · simp [mixingElement, h1, h2, a2, b2]
  · simp [a2]
  · simp [mixingElement, h1, h2, a2, b2]

lemma exists_pairMoveRelated_tail_value_zero (rest : List (G × G)) : ∀ h : G × G, zmodCharacterValue ch h.1 = 1 → zmodCharacterValue ch h.2 = 0 →
    ∃ (x : G × G) (r : List (G × G)), pairMoveRelated (h :: rest) (x :: r) ∧ zmodCharacterValue ch x.1 = 1 ∧
      zmodCharacterValue ch x.2 = 0 ∧ ∀ y ∈ r, zmodCharacterValue ch y.1 = 0 ∧ zmodCharacterValue ch y.2 = 0 := by
  induction rest with
  | nil => intro h h1 h2; exact ⟨h, [], pairMoveRelated_refl _, h1, h2, by simp⟩
  | cons q rest ih =>
    intro h h1 h2
    obtain ⟨h', z, r1, a1, b1, c1, d1⟩ := exists_pairMoveRelated_second_pair_value_zero ch h q rest h1 h2
    have r2 := moveRel_swap h' z rest
    obtain ⟨x, r, r3, a3, b3, c3⟩ := ih h' a1 b1
    have r4 := pairMoveRelated_cons (pairCommutator h' * z.1 * (pairCommutator h')⁻¹, pairCommutator h' * z.2 * (pairCommutator h')⁻¹) r3
    have r5 := moveRel_swap (pairCommutator h' * z.1 * (pairCommutator h')⁻¹, pairCommutator h' * z.2 * (pairCommutator h')⁻¹) x r
    refine ⟨_, _, pairMoveRelated_trans r1 (pairMoveRelated_trans r2 (pairMoveRelated_trans r4 r5)), ?_, ?_, ?_⟩
    · simpa using a3
    · simpa using b3
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · simp [c1, d1]
      · exact c3 y hy

lemma exists_moveRel_cons_ne_zero (l : List (G × G)) (hl : ∃ y ∈ l, ¬ (zmodCharacterValue ch y.1 = 0 ∧ zmodCharacterValue ch y.2 = 0)) :
    ∃ (x : G × G) (r : List (G × G)), pairMoveRelated l (x :: r) ∧ ¬ (zmodCharacterValue ch x.1 = 0 ∧ zmodCharacterValue ch x.2 = 0) := by
  induction l with
  | nil => simp at hl
  | cons y l ih =>
    by_cases hy : zmodCharacterValue ch y.1 = 0 ∧ zmodCharacterValue ch y.2 = 0
    · obtain ⟨z, hz, hz'⟩ := hl
      rcases List.mem_cons.1 hz with rfl | hz
      · exact absurd hy hz'
      · obtain ⟨x, r, hr, hx⟩ := ih ⟨z, hz, hz'⟩
        exact ⟨_, y :: r, pairMoveRelated_trans (pairMoveRelated_cons y hr) (moveRel_swap y x r), by simpa using hx⟩
    · exact ⟨y, l, pairMoveRelated_refl _, hy⟩

theorem exists_pairMoveRelated_normalForm (l : List (G × G)) (hl : ∃ y ∈ l, ¬ (zmodCharacterValue ch y.1 = 0 ∧ zmodCharacterValue ch y.2 = 0)) :
    ∃ (x : G × G) (r : List (G × G)), pairMoveRelated l (x :: r) ∧ zmodCharacterValue ch x.1 = 1 ∧
      zmodCharacterValue ch x.2 = 0 ∧ ∀ y ∈ r, zmodCharacterValue ch y.1 = 0 ∧ zmodCharacterValue ch y.2 = 0 := by
  obtain ⟨x, r, r1, hx⟩ := exists_moveRel_cons_ne_zero ch l hl
  obtain ⟨y, r2, a2, b2⟩ := exists_pairMoveRelated_value_one_zero ch x r hx
  obtain ⟨z, s, r3, h3⟩ := exists_pairMoveRelated_tail_value_zero ch r y a2 b2
  exact ⟨z, s, pairMoveRelated_trans r1 (pairMoveRelated_trans r2 r3), h3⟩

end

end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceNormalForm

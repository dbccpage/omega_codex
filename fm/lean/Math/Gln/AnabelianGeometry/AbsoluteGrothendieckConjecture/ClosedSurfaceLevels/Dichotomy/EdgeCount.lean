import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Dichotomy.OrbitRepresentatives

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem existsUnique_vertex_flag_representative (c : LowerLevelCombinatorics π x N N') {a : ℕ} {V : Fin a → Subgroup π.ker} (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V) {m : Fin a → ℕ}
    {X : ∀ i : Fin a, Fin (m i) → Subgroup π.ker}
    (h2 : ∀ i : Fin a, ∀ Y ∈ LevelFlags₂ π x N', Y ≤ V i → ∃! j : Fin (m i), ∃ s ∈ N ⊓ nz (V i), Y = cj s (X i j))
    {W Y : Subgroup π.ker} (hW : W ∈ LevelVertices₂ π x N') (hY : Y ∈ LevelFlags₂ π x N') (l : Y ≤ W) :
    ∃! σ : Σ i : Fin a, Fin (m i), ∃ u ∈ N, W = cj u (V σ.1) ∧ Y = cj u (X σ.1 σ.2) := by
  obtain ⟨i, ⟨u, hu, rfl⟩, ui⟩ := hV.2 W hW
  obtain ⟨j, ⟨s, hs, e⟩, uj⟩ := h2 i _ (cj_mem_Fg c (N.inv_mem hu) hY) (by rw [← cj_le_cj_iff (f := u), cj_cj_inv₂]; exact l)
  refine ⟨⟨i, j⟩, ⟨u * s, N.mul_mem hu hs.1, by rw [cj_mul_left, mem_normaliser_iff_conj_eq.1 hs.2], by rw [cj_mul_left, ← e, cj_cj_inv₂]⟩, ?_⟩
  rintro ⟨i', j'⟩ ⟨v, hv, e1, e2⟩
  obtain rfl : i' = i := ui _ ⟨v, hv, e1⟩
  obtain rfl : j' = j := uj _ ⟨u⁻¹ * v, ⟨N.mul_mem (N.inv_mem hu) hv, mem_normaliser_iff_conj_eq.2 (by
    rw [cj_mul_left, ← e1, cj_inv_cj₂])⟩, by rw [cj_mul_left, ← e2]⟩
  rfl
theorem mem_Ed_of_mem_Fg (c : LowerLevelCombinatorics π x N N') {Y : Subgroup π.ker} (hY : Y ∈ LevelFlags₂ π x N') : Y ∈ LevelEdges₂ π x N' :=
  hY.resolve_right (by rw [c.auxiliaryCondition₂]; exact id)
open Classical in
theorem flag_count_noninverted_add_inverted (c : LowerLevelCombinatorics π x N N') {a b : ℕ} {V : Fin a → Subgroup π.ker} {C : Fin b → Subgroup π.ker}
    (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V) (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C) {m : Fin a → ℕ} (P : Subgroup π.ker → Prop)
    (hP : ∀ u ∈ N, ∀ Y : Subgroup π.ker, P (cj u Y) ↔ P Y)
    {X : ∀ i : Fin a, Fin (m i) → Subgroup π.ker} (h1 : ∀ (i : Fin a) (j : Fin (m i)), X i j ∈ LevelFlags₂ π x N' ∧ X i j ≤ V i)
    (h2 : ∀ i : Fin a, ∀ Y ∈ LevelFlags₂ π x N', Y ≤ V i → ∃! j : Fin (m i), ∃ s ∈ N ⊓ nz (V i), Y = cj s (X i j)) :
    ∑ i : Fin a, (Finset.univ.filter fun j : Fin (m i) => P (X i j)).card =
      2 * (Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ P (C j)).card +
        (Finset.univ.filter fun j : Fin b => Inv π x N N' (C j) ∧ P (C j)).card := by
  let rel : (Σ i : Fin a, Fin (m i)) → Fin b → Prop := fun σ k =>
    P (C k) ∧ ∃ u ∈ N, X σ.1 σ.2 = cj u (C k)
  have k1 : ∀ σ : Σ i : Fin a, Fin (m i), (Finset.univ.filter (rel σ)).card =
      if P (X σ.1 σ.2) then 1 else 0 := by
    intro σ
    split_ifs with d
    · obtain ⟨k, ⟨u, hu, e⟩, uk⟩ := hC.2 _ (mem_Ed_of_mem_Fg c (h1 _ _).1)
      refine Finset.card_eq_one.2 ⟨k, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun k' hk => uk _ (Finset.mem_filter.1 hk).2.2⟩⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hP u hu _).1 (e ▸ d), u, hu, e⟩
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
      rintro k - ⟨d', u, hu, e⟩
      exact d (e ▸ (hP u hu _).2 d')
  have k2 : ∀ k : Fin b, (Finset.univ.filter fun σ => rel σ k).card =
      2 * (if ¬ Inv π x N N' (C k) ∧ P (C k) then 1 else 0) + if Inv π x N N' (C k) ∧ P (C k) then 1 else 0 := by
    intro k
    by_cases d : P (C k)
    swap
    · simp [rel, d]
    obtain ⟨W1, W2, en, q⟩ := c.ends _ (hC.1 k)
    obtain ⟨σ1, ⟨u1, m1, a1, b1⟩, w1⟩ := existsUnique_vertex_flag_representative c hV h2 en.2.1 (Or.inl en.1) en.2.2.2.2.1
    obtain ⟨σ2, ⟨u2, m2, a2, b2⟩, w2⟩ := existsUnique_vertex_flag_representative c hV h2 en.2.2.1 (Or.inl en.1) en.2.2.2.2.2
    have e : (Finset.univ.filter fun σ => rel σ k) = {σ1, σ2} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, rel, d]
      constructor
      · rintro ⟨u, hu, e⟩
        have e' : C k = cj u⁻¹ (X σ.1 σ.2) := by rw [e, cj_inv_cj₂]
        refine (q _ (c.tV _ (N.inv_mem hu) _ (hV.1 σ.1)) (e' ▸ cj_le_cj_iff.2 (h1 _ _).2)).imp
          (fun h => w1 _ ⟨_, N.inv_mem hu, h.symm, e'⟩) (fun h => w2 _ ⟨_, N.inv_mem hu, h.symm, e'⟩)
      · rintro (rfl | rfl)
        · exact ⟨_, N.inv_mem m1, by rw [b1, cj_inv_cj₂]⟩
        · exact ⟨_, N.inv_mem m2, by rw [b2, cj_inv_cj₂]⟩
    rw [e]
    by_cases iv : Inv π x N N' (C k)
    · obtain ⟨o, ho, c1, c2⟩ := exists_conj_swap_ends_lowerLevel c iv en
      have : σ1 = σ2 := w2 _ ⟨o * u1, N.mul_mem (proPResidual_le₂ N ho) m1, by rw [cj_mul_left, ← a1, c2],
        by rw [cj_mul_left, ← b1, c1]⟩
      simp [iv, d, this]
    · have : σ1 ≠ σ2 := by
        rintro rfl
        refine iv ⟨u2 * u1⁻¹, N.mul_mem m2 (N.inv_mem m1), W1, W2, en, ?_, by rw [cj_mul_left, a1, cj_inv_cj₂, a2]⟩
        conv_lhs => rw [cj_mul_left, b1, cj_inv_cj₂, ← b2]
      simp [iv, d, Finset.card_pair this]
  have s1 : ∑ σ : Σ i : Fin a, Fin (m i), (Finset.univ.filter (rel σ)).card =
      ∑ k : Fin b, (Finset.univ.filter fun σ => rel σ k).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  simp only [k1, k2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter] at s1
  rw [← s1, Finset.card_filter, Fintype.sum_sigma]
  simp only [Finset.card_filter]
open Classical in
theorem sum_flags_add_card_inverted_eq_two_mul (c : LowerLevelCombinatorics π x N N') {a b : ℕ} {V : Fin a → Subgroup π.ker} {C : Fin b → Subgroup π.ker}
    (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V) (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C) {m : Fin a → ℕ}
    {X : ∀ i : Fin a, Fin (m i) → Subgroup π.ker} (h1 : ∀ (i : Fin a) (j : Fin (m i)), X i j ∈ LevelFlags₂ π x N' ∧ X i j ≤ V i)
    (h2 : ∀ i : Fin a, ∀ Y ∈ LevelFlags₂ π x N', Y ≤ V i → ∃! j : Fin (m i), ∃ s ∈ N ⊓ nz (V i), Y = cj s (X i j)) :
    ∑ i : Fin a, m i + (Finset.univ.filter fun j : Fin b => Inv π x N N' (C j)).card = 2 * b := by
  have k := flag_count_noninverted_add_inverted c hV hC (fun _ => True) (fun _ _ _ => Iff.rfl) h1 h2
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun j : Fin b => Inv π x N N' (C j)
  simp only [and_true, Finset.filter_true, Finset.card_fin] at k this
  omega
open Classical in
theorem level_edge_count (c : LowerLevelCombinatorics π x N N') {a b : ℕ} {V : Fin a → Subgroup π.ker} {C : Fin b → Subgroup π.ker}
    (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V) (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C) {m : Fin a → ℕ}
    {X : ∀ i : Fin a, Fin (m i) → Subgroup π.ker} (h1 : ∀ (i : Fin a) (j : Fin (m i)), X i j ∈ LevelFlags₂ π x N' ∧ X i j ≤ V i)
    (h2 : ∀ i : Fin a, ∀ Y ∈ LevelFlags₂ π x N', Y ≤ V i → ∃! j : Fin (m i), ∃ s ∈ N ⊓ nz (V i), Y = cj s (X i j)) :
    ∑ i : Fin a, (Finset.univ.filter fun j : Fin (m i) => Im p N (X i j) = Op p N).card =
      2 * (Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card +
        (Finset.univ.filter fun j : Fin b => Inv π x N N' (C j)).card := by
  have k := flag_count_noninverted_add_inverted c hV hC (fun Y => Im p N Y = Op p N) (fun _ hu Y => Im_cj_eq_Op_iff (mem_normaliser_of_mem_level hu) Y) h1 h2
  rw [Finset.filter_congr (p := fun j : Fin b => Inv π x N N' (C j) ∧ Im p N (C j) = Op p N)
    (q := fun j : Fin b => Inv π x N N' (C j)) fun j _ => and_iff_left_of_imp (c.d1 _)] at k
  exact k

end
end AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy

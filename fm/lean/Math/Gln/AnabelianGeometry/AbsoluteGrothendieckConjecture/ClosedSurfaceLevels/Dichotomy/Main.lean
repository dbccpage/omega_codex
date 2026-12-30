import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Dichotomy.OpenImageRank

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem vertexStabilizerImageDichotomy_of_invertedEdgeVanishes (hR : OpenSubgroupRank p) (hL : LevelTrees p) (hE : LevelNodeIffTree p) (hO : OneCaseStatement p) (hT : TwistedConjugationAction p)
    (hD : InvertedEdgeVanishes p) (hB : B1_Cut p) (hF : TowerQuotientByStabiliser p) (hA : A_Cut p) : VertexStabilizerImageDichotomy p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH N N' _ h1 h2 h3
  have c := lowerLevelCombinatorics_of_hypA hL hE hO hD hp hH h1 h2 h3
  obtain ⟨_, _, fE⟩ := c.finE
  obtain ⟨_, _, fV⟩ := c.finV
  obtain ⟨b, C, hC⟩ := LevelTreeComparison.Ch.exists_isConjugacyRepresentatives fE
  obtain ⟨a, V, hV⟩ := LevelTreeComparison.Ch.exists_isConjugacyRepresentatives fV
  choose γ m ρ al X q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 using fun i : Fin a => exists_vertexInvariantTuple hT hF hp hH h1 h2 h3 (hV.1 i)
  have k1 := hA hp Γ E π g n α β x hH N N' h1 h2 h3 a b V C _ hV hC q6
  have k2 := level_edge_count c hV hC q1 q2
  have k3 := sum_two_mul_add_sub_one_add_card (γ := γ) q3
  have k4 : ∑ i : Fin a, _ = ∑ i : Fin a, m i := Finset.sum_congr rfl fun i _ => q4 i
  rw [Finset.sum_add_distrib, k2] at k4
  have hS : 2 * ∑ i : Fin a, γ i + ∑ i : Fin a, al i + 2 * (Finset.univ.filter fun j : Fin b =>
      ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card ≤ N.index * (2 * g + n - 2) + 2 * a := by omega
  by_cases hal : ∃ A : Subgroup π.ker, HasNontrivialFlagStabiliser π x N N' A
  · refine Or.inl ⟨hal, fun W hW ho => ?_⟩
    obtain ⟨A, hA'⟩ := hal
    obtain ⟨w, ⟨u, hu, rfl⟩, -⟩ := hV.2 W hW
    have ho' : IsOpen (Im p N (V w) : Set π.ker) := by
      have := isOpen_cE (π := π) ((u⁻¹ : π.ker) : E) ho
      rwa [cE_coe_eq_cj, Im_cj_of_mem_nz (mem_normaliser_of_mem_level hu), cj_inv_cj₂] at this
    refine rank_bounds_false_of_large_rank hS ?_ q8 q9 w (rank_image_ge_and_image_eq_of_le hR hH ho' (q7 w)).1
    rw [Finset.filter_congr fun i _ => q5 i]
    exact card_not_alive_le_card_noninverted_trivial_edges c hV hC hA'
  · have hal' := not_exists.1 hal
    have g0 := le_card_noninverted_trivial_edges_add_one c hV hC hal'
    have a0 : ∀ i : Fin a, al i = 0 := fun i => (q5 i).2 (hal' _)
    refine Or.inr ⟨hal', ?_⟩
    by_cases ho : ∃ w : Fin a, IsOpen (Im p N (V w) : Set π.ker)
    · obtain ⟨w, ho⟩ := ho
      obtain ⟨o1, o2⟩ := rank_image_ge_and_image_eq_of_le hR hH ho (q7 w)
      have s : γ w ≤ ∑ i : Fin a, γ i := Finset.single_le_sum (fun i _ => Nat.zero_le (γ i)) (Finset.mem_univ w)
      have := q8 w (a0 w)
      refine ⟨V w, hV.1 w, o2 (by omega), fun O γ' m' z X' l r => ?_⟩
      have e1 : m w ≤ m' := card_conj_representatives_le (S := fun Y => Y ∈ LevelFlags₂ π x N' ∧ Y ≤ V w) (q1 w) (fun j => ⟨(l.1 j).1, (l.1 j).2.1⟩)
        (fun Y h => q2 w Y h.1 h.2) fun Y h => (l.2 Y h.1 h.2).exists
      have e2 : m' ≤ m w := card_conj_representatives_le (S := fun Y => Y ∈ LevelFlags₂ π x N' ∧ Y ≤ V w) (fun j => ⟨(l.1 j).1, (l.1 j).2.1⟩) (q1 w)
        (fun Y h => l.2 Y h.1 h.2) fun Y h => (q2 w Y h.1 h.2).exists
      have e3 := Nat.pow_right_injective (Fact.out : p.Prime).two_le (r.symm.trans (q6 w))
      have := q3 w
      omega
    · exfalso
      have k5 := hB hp Γ E π g n α β x hH N N' h1 h2 h3 a b V C ρ hV hC q7
      rw [Finset.filter_congr (q := fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N) fun j _ =>
        (and_iff_left (by
          obtain ⟨W1, W2, en, -⟩ := c.ends _ (hC.1 j)
          by_contra ne
          exact hal' W1 ⟨en.2.1, _, Or.inl en.1, en.2.2.2.2.1, ne⟩)).symm] at k5
      exact rank_bounds_false_of_le_add_one (γ := γ) (by omega) g0 k5 fun i => q10 i (fun h => ho ⟨i, h⟩) (a0 i)

end
end AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy

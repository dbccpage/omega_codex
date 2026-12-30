import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.Equality

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem add_le_sum_two_mul_genus_add_valence {a r d iv : ℕ} {γ ρ al m dd : Fin a → ℕ}
    (h1 : ∀ i : Fin a, 1 ≤ m i ∧ dd i + al i = m i ∧ (al i = 0 → ρ i = 0) ∧ (1 ≤ al i → ρ i + 1 = 2 * γ i + al i))
    (hG : ∑ i : Fin a, dd i = 2 * d + iv) (hN : (Finset.univ.filter fun i : Fin a => al i = 0).card = d)
    (hB : r + a = ∑ i : Fin a, ρ i + d) : r + a + iv ≤ ∑ i : Fin a, (2 * γ i + m i - 1) := by
  let t : Fin a → ℕ := fun i => if al i = 0 then 1 else 0
  have le : ∀ i ∈ Finset.univ, ρ i + dd i ≤ (2 * γ i + m i - 1) + t i := fun i _ => by
    obtain ⟨b1, b2, b3, b4⟩ := h1 i
    simp only [t]
    split_ifs with q
    · have := b3 q; omega
    · omega
  have s := Finset.sum_le_sum le
  have ht : ∑ i : Fin a, t i = (Finset.univ.filter fun i : Fin a => al i = 0).card := (Finset.card_filter _ _).symm
  simp only [Finset.sum_add_distrib] at s
  omega
theorem exists_vertexInvariants (hL : LevelTrees p) (hT : TwistedConjugationAction p) (hF : Fld_Cut p) (hp : p ≠ 2) [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {g : ℕ} {α β : Fin g → π.ker} (hH : IsClosedSurfaceWeightExtension p π α β x) [Fact (HasFiniteProcyclicOrbit π N)] [Fact (HasFiniteProcyclicOrbit π N')]
    (h1 : IsOpen (N' : Set π.ker)) (h2 : N' ≤ N) (h3 : N ≤ nz N') {W : Subgroup π.ker} (hW : W ∈ LevelVertices₂ π x N') :
    ∃ γ ρ al : ℕ, hasVertexInvariants π x N N' W γ ρ al := by
  obtain ⟨⟨KK, _, _, ac, tw⟩, -⟩ := hT hp Γ E π g n α β x hH N' h1 W hW
  obtain ⟨-, ⟨L, hL'⟩, -⟩ := hL hp Γ E π g n α β x hH N (Subgroup.isOpen_mono h2 h1)
  obtain ⟨-, γ, m, ρ, al, z, X, a, q1, q2, q3, q4, q5, q6, -, q8, q9⟩ :=
    hF hp Γ E π g n α β x hH N N' h1 h2 h3 W hW KK ac tw L.F1 L.q hL'.2.1
  exact ⟨γ, ρ, al, hasVertexInvariants_of_rank_bounds hW q1 q2 q3 q4 q5 q6 q8 fun h => (q9 h).1⟩
theorem orbitCountBound_of_hypotheses (hL : LevelTrees p) (hE : LevelNodeIffTree p) (hO : OneCaseStatement p) (hT : TwistedConjugationAction p) (hD : InvertedEdgeVanishes p) (hA : A_Cut p)
    (hB : B_Cut p) (hAl : Alv_Cut p) (hF : Fld_Cut p) : OrbitCountBound p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH N N' _ _ h1 h2 h3 a b V C hV hC
  choose γ ρ al hd using fun i : Fin a => exists_vertexInvariants hL hT hF hp hH h1 h2 h3 (hV.1 i)
  exact (card_not_alive_eq_card_collapsedEdges hA hB hp hH (twoLevelCombinatorics_of_isOpen₂ hL hO hE hD hAl hp hH h1 h2 h3) hV hC hd).2.1.symm
theorem compatibleCharacterCountEq_of_hypotheses (hL : LevelTrees p) (hE : LevelNodeIffTree p) (hO : OneCaseStatement p) (hT : TwistedConjugationAction p) (hD : InvertedEdgeVanishes p) (hA : A_Cut p)
    (hB : B_Cut p) (hAl : Alv_Cut p) (hF : Fld_Cut p) : CompatibleCharacterCountEq p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH N N' _ _ h1 h2 h3 a b V C h hV hC hh
  refine le_antisymm (hA hp Γ E π g n α β x hH N N' h1 h2 h3 a b V C h hV hC hh) ?_
  have c := twoLevelCombinatorics_of_isOpen₂ hL hO hE hD hAl hp hH h1 h2 h3
  choose γ ρ al hd using fun i : Fin a => exists_vertexInvariants hL hT hF hp hH h1 h2 h3 (hV.1 i)
  obtain ⟨k1, k2, k3⟩ := card_not_alive_eq_card_collapsedEdges hA hB hp hH c hV hC hd
  choose m X q1 q2 q3 q4 q5 q6 _ using hd
  have e : (Finset.univ.filter fun i : Fin a => al i = 0) = Finset.univ.filter fun i : Fin a => ¬ HasNontrivialFlagStabiliser π x N N' (V i) :=
    Finset.filter_congr fun i _ => q5 i
  have := add_le_sum_two_mul_genus_add_valence (γ := γ) (fun i => ⟨q3 i, q4 i, fun q => ((k1 i).1 ((q5 i).1 q)).1, (k1 i).2⟩)
    (card_collapsedFlags_eq c hV hC q1 q2) (by rw [e]; exact k2) (by rw [← k2]; exact k3)
  refine this.trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le ((q6 i).symm.trans (hh i))

end
end AbsoluteGrothendieck.ClosedGroupLevels.Ch

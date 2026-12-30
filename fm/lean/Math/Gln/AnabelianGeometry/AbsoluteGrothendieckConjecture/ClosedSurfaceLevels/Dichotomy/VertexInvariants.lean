import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Dichotomy.EdgeCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.UpperBoundTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.VertexNumbers

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

open Classical in
variable (π x N N') in
def IsVertexInvariantTuple (W : Subgroup π.ker) (γ m ρ al : ℕ) (X : Fin m → Subgroup π.ker) : Prop :=
  (∀ j : Fin m, X j ∈ LevelFlags₂ π x N' ∧ X j ≤ W) ∧
  (∀ Y ∈ LevelFlags₂ π x N', Y ≤ W → ∃! j : Fin m, ∃ s ∈ N ⊓ nz W, Y = cj s (X j)) ∧ 1 ≤ m ∧
  (Finset.univ.filter fun j : Fin m => Im p N (X j) = Op p N).card + al = m ∧ (al = 0 ↔ ¬ HasNontrivialFlagStabiliser π x N N' W) ∧
  HasCharacterRank p (Op p N') (N ⊓ nz W) (2 * γ + m - 1) ∧ HasCharacterRank p (Op p N) (Im p N W) ρ ∧
  (al = 0 → ρ ≤ 2 * γ) ∧ (1 ≤ al → ρ + 1 ≤ 2 * γ + al ∧ 2 ≤ 2 * γ + al) ∧
  (¬ IsOpen (Im p N W : Set π.ker) → al = 0 → ρ + 1 ≤ 2 * γ ∨ (γ = 0 ∧ ρ = 0))
theorem exists_vertexInvariantTuple (hT : TwistedConjugationAction p) (hF : TowerQuotientByStabiliser p) (hp : p ≠ 2) [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {g : ℕ} {α β : Fin g → π.ker} (hH : IsClosedSurfaceWeightExtension p π α β x) [Fact (HasFiniteProcyclicOrbit π N')]
    (h1 : IsOpen (N' : Set π.ker)) (h2 : N' ≤ N) (h3 : N ≤ nz N') {W : Subgroup π.ker} (hW : W ∈ LevelVertices₂ π x N') :
    ∃ (γ m ρ al : ℕ) (X : Fin m → Subgroup π.ker), IsVertexInvariantTuple π x N N' W γ m ρ al X := by
  classical
  have := LevelTreeComparison.CharacterCounting₂.compactSpace_ker_of_continuous p hH.2.1
  obtain ⟨⟨KK, _, _, ac, tw⟩, -⟩ := hT hp Γ E π g n α β x hH N' h1 W hW
  obtain ⟨F1, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.ProLQuotients.gr_up p π.ker N (Subgroup.isOpen_mono h2 h1)).1
  obtain ⟨-, γ, m, ρ, al, z, X, a, h, m1, ha, hx, r1, r2, -, c1, c2, c3, -⟩ :=
    hF hp Γ E π g n α β x hH N N' h1 h2 h3 W hW KK ac tw F1 q hq
  refine ⟨γ, m, ρ, al, X, fun j => ⟨(h.1 j).1, (h.1 j).2.1⟩, h.2, m1, ?_, ⟨?_, fun na => ?_⟩, r1, r2, c1, c2,
    fun o e => (c3 o e).imp_right fun k => ⟨k.1, k.2.1⟩⟩
  · have e : (Finset.univ.filter fun j : Fin m => ¬ Im p N (X j) = Op p N) = Finset.univ.image a := by
      ext j; simpa using hx j
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j : Fin m => Im p N (X j) = Op p N)
    rw [e, Finset.card_image_of_injective _ ha] at this
    simpa using this
  · rintro rfl ⟨-, Y, hY, l, ne⟩
    obtain ⟨j, ⟨s, hs, rfl⟩, -⟩ := h.2 Y hY l
    obtain ⟨i, -⟩ := (hx j).1 fun e => ne ((Im_cj_eq_Op_iff (mem_normaliser_of_mem_level hs.1) _).2 e)
    exact i.elim0
  · by_contra ne
    exact na ⟨hW, _, (h.1 _).1, (h.1 _).2.1, (hx _).2 ⟨⟨0, Nat.pos_of_ne_zero ne⟩, rfl⟩⟩
theorem sum_two_mul_add_sub_one_add_card {a : ℕ} {γ m : Fin a → ℕ} (h : ∀ i : Fin a, 1 ≤ m i) :
    ∑ i : Fin a, (2 * γ i + m i - 1) + a = 2 * ∑ i : Fin a, γ i + ∑ i : Fin a, m i := by
  have : ∑ i : Fin a, (2 * γ i + m i - 1 + 1) = ∑ i : Fin a, (2 * γ i + m i) :=
    Finset.sum_congr rfl fun i _ => by have := h i; omega
  simpa [Finset.sum_add_distrib, Finset.mul_sum] using this
theorem dichotomy_A (hL : LevelTrees p) (hE : LevelNodeIffTree p) (hO : OneCaseStatement p) (hT : TwistedConjugationAction p) (hD : InvertedEdgeVanishes p) (hA : CompatibleCharactersExtend p)
    (hF : TowerQuotientByStabiliser p) : A_Cut p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH N N' _ h1 h2 h3 a b V C h hV hC hh
  have c := lowerLevelCombinatorics_of_hypA hL hE hO hD hp hH h1 h2 h3
  choose γ m ρ al X q1 q2 q3 _ _ q6 _ using fun i : Fin a => exists_vertexInvariantTuple hT hF hp hH h1 h2 h3 (hV.1 i)
  have k := hA hp Γ E π g n α β x hH N N' h1 h2 h3 a b V C h hV hC hh
  have e : ∑ i : Fin a, h i = ∑ i : Fin a, (2 * γ i + m i - 1) := Finset.sum_congr rfl fun i _ =>
    Nat.pow_right_injective (Fact.out : p.Prime).two_le ((hh i).symm.trans (q6 i))
  have k2 := sum_flags_add_card_inverted_eq_two_mul c hV hC q1 q2
  have k3 := sum_two_mul_add_sub_one_add_card (γ := γ) q3
  have k4 : N.index * (2 * g + n - 2) = 2 * (N.index * (g - 1)) := by
    rw [show 2 * g + n - 2 = 2 * (g - 1) by have := hH.2.2.2.1; omega]; ring
  omega

end
end AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy

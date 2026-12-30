import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.VertexNumbers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.GraphCount

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ch (vertexNumbers_eq_of_sum_bounds exists_isConjugacyRepresentatives Rp_of_cj_representatives)
end AbsoluteGrothendieck.ClosedGroupLevels.Ch

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

open Classical in
variable (π x N N') in
def hasVertexInvariants (W : Subgroup π.ker) (γ ρ al : ℕ) : Prop := ∃ (m : ℕ) (X : Fin m → Subgroup π.ker),
  (∀ j : Fin m, X j ∈ LevelFlags₂ π x N' ∧ X j ≤ W) ∧
  (∀ Y ∈ LevelFlags₂ π x N', Y ≤ W → ∃! j : Fin m, ∃ s ∈ N ⊓ nz W, Y = cj s (X j)) ∧ 1 ≤ m ∧
  (Finset.univ.filter fun j : Fin m => Im p N (X j) = Op p N).card + al = m ∧ (al = 0 ↔ ¬ HasNontrivialFlagStabiliser π x N N' W) ∧
  HasCharacterRank p (Op p N') (N ⊓ nz W) (2 * γ + m - 1) ∧ HasCharacterRank p (Op p N) (Im p N W) ρ ∧
  (al = 0 → ρ + 1 ≤ 2 * γ ∨ (γ = 0 ∧ ρ = 0 ∧ Im p N W = Op p N)) ∧ (1 ≤ al → ρ + 1 ≤ 2 * γ + al)
theorem hasVertexInvariants_of_rank_bounds {W O : Subgroup π.ker} {γ m ρ al : ℕ} {z : Fin m → (N ⊓ nz W : Subgroup π.ker)}
    {X : Fin m → Subgroup π.ker} {a : Fin al → Fin m} (hW : W ∈ LevelVertices₂ π x N') (h : LsF π x N' W (N ⊓ nz W) O z X)
    (m1 : 1 ≤ m) (ha : Function.Injective a) (hx : ∀ j : Fin m, Im p N (X j) ≠ Op p N ↔ ∃ i : Fin al, a i = j)
    (r1 : HasCharacterRank p (Op p N') (N ⊓ nz W) (2 * γ + m - 1)) (r2 : HasCharacterRank p (Op p N) (Im p N W) ρ)
    (c1 : al = 0 → ρ + 1 ≤ 2 * γ ∨ (γ = 0 ∧ ρ = 0 ∧ Im p N W = Op p N)) (c2 : 1 ≤ al → ρ + 1 ≤ 2 * γ + al) :
    hasVertexInvariants π x N N' W γ ρ al := by
  classical
  refine ⟨m, X, fun j => ⟨(h.1 j).1, (h.1 j).2.1⟩, h.2, m1, ?_, ⟨?_, fun na => ?_⟩, r1, r2, c1, c2⟩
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

end
end AbsoluteGrothendieck.ClosedGroupLevels.Ch

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.LargeGenusSubgroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem multiplicative_zmod_isPGroup : IsPGroup p (Multiplicative (ZMod p)) := by
  apply IsPGroup.of_card (n := 1)
  rw [pow_one]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)

theorem exists_open_index_p_of_surfSys {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (hV : IsOpen (V : Set F))
    (h : ℕ) (a b : Fin (h + 1) → V) (hS : SurfSys p V (h + 1) a b) :
    ∃ U : Subgroup F, IsOpen (U : Set F) ∧ IsIndexPKernel p V U := by
  classical
  obtain ⟨ch, ⟨hlc, ha, -⟩, -⟩ := hS.2.2 (Multiplicative (ZMod p)) (multiplicative_zmod_isPGroup p)
    (fun _ => Multiplicative.ofAdd 1) (fun _ => 1) (by simp)
  refine ⟨ch.ker.map V.subtype, ?_, Subgroup.map_subtype_le _, ch, hlc, fun z => ?_, fun x => ?_⟩
  · have h1 : IsOpen ((ch.ker : Subgroup V) : Set V) := by
      have := hlc.isOpen_fiber 1
      convert this using 1
      ext x
      simp [MonoidHom.mem_ker]
    rw [Subgroup.coe_map]
    exact hV.isOpenMap_subtype_val _ h1
  · refine ⟨a 0 ^ (Multiplicative.toAdd z).val, ?_⟩
    rw [map_pow, ha, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rfl
  · exact (Subgroup.mem_map_iff_mem V.subtype_injective (x := x)).trans MonoidHom.mem_ker

theorem exists_open_surfSys_genus_ge {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F))
    (hS : SurfSys p ⊤ g a b) (B : ℕ) :
    ∃ (V : Subgroup F) (g1 : ℕ) (a1 b1 : Fin g1 → V), IsOpen (V : Set F) ∧ B ≤ g1 ∧
      SurfSys p V g1 a1 b1 := by
  induction B with
  | zero => exact ⟨⊤, g, a, b, isOpen_univ, Nat.zero_le _, hS⟩
  | succ B ih =>
    obtain ⟨V, g1, a1, b1, hV, hB, hS1⟩ := ih
    obtain ⟨h, rfl⟩ : ∃ h, g1 = h + 1 := ⟨g1 - 1, by have := hS1.1; omega⟩
    obtain ⟨U, hU, hI⟩ := exists_open_index_p_of_surfSys p V hV h a1 b1 hS1
    obtain ⟨a2, b2, hS2⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_of_index_p p V U h a1 b1 hI hS1
    refine ⟨U, p * h + 1, a2, b2, hU, ?_, hS2⟩
    have h1 : 1 ≤ h := by have := hS1.1; omega
    have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    nlinarith
end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.LargeGenusSubgroups

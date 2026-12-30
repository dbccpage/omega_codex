import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part27

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem ker_orbifold_condition_of_finiteIndexLocalAction {p : ℕ} [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {E' : Type} [Group E'] [TopologicalSpace E'] [Pf E'] {j' : Y.Q →* E'} {κ' : E' →* MulAut Y.Q} {r' : E' →* padicAbsGaloisGroup p} (hA' : IsFiniteIndexLocalAction j' κ' r') : ∃ _ : Pf r'.ker, OrbifoldSurfaceGroup.NotVirtuallyCommutative r'.ker := by
  obtain ⟨-, -, c, i, d, -, e, -⟩ := hA'
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  have : CompactSpace r'.ker := isCompact_iff_compactSpace.1 (isClosed_eq d continuous_const).isCompact
  have : Pf Y.Q := {}
  obtain ⟨_, ⟨S⟩⟩ := SO.U.exists_isProPSurfaceGroup_genus_add_two Y
  refine ⟨{}, fun U => ?_⟩
  obtain ⟨x, a, y, b, n⟩ := OrbifoldSurfaceGroup.surfaceGroup_Nv_of_genus_ge_two S (U.comap (j'.codRestrict r'.ker (DFunLike.congr_fun e)) (c.subtype_mk _))
  exact ⟨_, a, _, b, fun o => n (i ((map_mul j' x y).trans ((congrArg Subtype.val o).trans (map_mul j' y x).symm)))⟩
end ProPGrothendieck.MotivicMarkedExtensions.W

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ExampleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.EquivariantEmbeddingUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Examples
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Stability

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)
theorem cofinal_levels_of_fullTower {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)} (hS : IsOddProPSurfaceGroup p a b) (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g) : Cof p T := by
  intro N hN
  have := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := N.finiteIndex_of_finite_quotient
  have hV : IsOpen (N.normalCore : Set Q) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (N.normalCore_isClosed (N.isClosed_of_isOpen hN))
  refine ⟨N.normalCore, N.normalCore_le, hV, inferInstance, ?_⟩
  generalize N.normalCore = V at hV
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨n, a', b', T', e, -, hS', hT', hE⟩ := exists_fullTower_restrict_openSubgroup inF hS T hT V hV
  refine ⟨V, _, _, inferInstance, inferInstance, inferInstance, inferInstance, n, a', b', MonoidHom.id _, T', e.toAlgHom, hS',
    continuous_id, Function.surjective_id, hT', ⟨hE, fun y => ⟨fun _ v hv => ?_, fun _ => e.surjective y⟩⟩, ?_⟩
  · obtain rfl : v = 1 := hv
    simp
  · rw [MonoidHom.ker_id]
    refine le_antisymm bot_le (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) isClosed_singleton)
    rintro v ⟨O, hO⟩
    exact Subtype.ext (hT.2 O v hO)

theorem fullTowerLevelsExample_holds : FullTowerLevelsExample := by
  intro p _ hp g hg
  obtain ⟨-, hs, Q, _, _, _, _, _, _, a, b, T, h1, h2, -, -, -, h3, -⟩ :=
    tower_example_of_stable_of_inertia (fun p _ Q _ _ _ _ _ _ _ a b => sta_holds p Q a b) (fun p _ => ine_holds₂ p) p hp g hg
  refine ⟨Q, _, _, ‹_›, ‹_›, ‹_›, ‹_›, a, b, T, hs, h1, h2, cofinal_levels_of_fullTower h1 T h2, h3, fun _ _ => rfl,
    fun y => ⟨fun _ v hv => ?_, fun _ => ⟨y, rfl⟩⟩⟩
  have e : (v : Q) = 1 := hv
  rw [e, map_one]
  rfl
end ProPGrothendieck

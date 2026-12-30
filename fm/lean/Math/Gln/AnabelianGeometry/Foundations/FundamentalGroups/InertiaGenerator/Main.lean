import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.CanonicalGenerator
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

namespace PadicSections
namespace G

open PadicSections.B

theorem canonical_inertia_generators_of_isProL (hG : GaloisTowerGroupIsProL) : CanonicalGeneratorExistsUnique := by
  intro k L A _ _ _ _ _ l S hb z hz W
  obtain ⟨hgal, hcomp, -, hN⟩ := hG k L A l S hb
  obtain ⟨hk0, hL, -, -, hl, hlk⟩ := hb
  haveI := hgal; haveI := hcomp; haveI := hk0
  have hmain := existsUnique_canonical_decomposition_generator (T := twT k L A l S) hL hl hlk hN hz W.1 W.2.1 (fun c => W.2.2 c)
  have hstab : twStab W = valuationDecompositionGroup (F' := L) W.1 := Subgroup.ext fun _ => Iff.rfl
  rw [hstab]
  exact hmain

theorem canonical_inertia_generators : CanonicalGeneratorExistsUnique := canonical_inertia_generators_of_isProL galois_towerGroup_isProL

end G
end PadicSections

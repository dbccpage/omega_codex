import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.FreeProLGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.ExtensionAlongEmbedding

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums Classical

namespace GeometricPartFixesCompositum

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K} {L : Type} [Field L]
  [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)] {S : Set (HPlace (kF (K := K) p) L)}
  {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}

theorem mem_geometricPart_of_fixes_compositum (hc : ∀ c : kF (K := K) p, algebraMap L (HE.Cl K) (algebraMap _ L c) = (c : HE.Cl K))
    (hrs : ∀ g t, ((rs g t : twT _ L (HE.Cl K) l S) : HE.Cl K) = g.1 t) (k : X.G)
    (hk : ∀ r : L, rs k (algebraMap L (twT (kF (K := K) p) L (HE.Cl K) l S) r) = algebraMap L _ r) :
    k.1 ∈ HE.barPart (K := K) p X.G := by
  refine ⟨k.2, fun c hcS => ?_⟩
  have hmem : c ∈ kF (K := K) p := by rw [kF]; exact Subfield.subset_closure hcS
  have h1 := congrArg (fun t : twT (kF (K := K) p) L (HE.Cl K) l S => (t : HE.Cl K))
    (hk (algebraMap (kF (K := K) p) L ⟨c, hmem⟩))
  simp only [hrs] at h1
  have h2 : ((algebraMap L (twT (kF (K := K) p) L (HE.Cl K) l S) (algebraMap (kF (K := K) p) L ⟨c, hmem⟩) :
      twT (kF (K := K) p) L (HE.Cl K) l S) : HE.Cl K) = c := by
    exact hc _
  rw [h2] at h1
  exact h1

theorem fixes_compositum_of_mem_geometricPart (hR : (algebraMap L (HE.Cl K)).fieldRange = Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p))
    (g : X.G) (hg : g.1 ∈ HE.barPart (K := K) p X.G) (r : L) : g.1 (algebraMap L (HE.Cl K) r) = algebraMap L (HE.Cl K) r := by
  have hm : algebraMap L (HE.Cl K) r ∈ Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) := by
    rw [← hR]; exact ⟨r, rfl⟩
  suffices key : ∀ x ∈ Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p), g.1 x = x from key _ hm
  intro x hx
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.2 x hx
    · exact hg.2 x hx
  | one => exact map_one _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | neg x _ hx => rw [map_neg, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]

end GeometricPartFixesCompositum
end AffineCurveCorrespondences
end G
end PadicSections

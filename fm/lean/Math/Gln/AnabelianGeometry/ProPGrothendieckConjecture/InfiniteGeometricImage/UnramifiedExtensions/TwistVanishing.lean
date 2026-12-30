import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Steps.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.InvariantFormVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Semisimplicity.InvariantMaps

noncomputable section
namespace ProPGrothendieck.SO.W
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut ProPGrothendieck.SO.SurfaceGraphMultiplier Filter
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
theorem twistVanishing_normalizesUnramified (ce : GraphCentralizerStatement) (re : IR.SingleIrreducibleLayer.WeightedBaseAllDimensions) (k0 : K0 NormalizesUnramifiedExtension) : TV' NormalizesUnramifiedExtension := twistVanishing_of ce k0 (by
  rintro p _ F E _ _ _ _ _ _ _ _ _ _ _ j κ Γ - ⟨K, Ω, _, _, _, _, _, A, _, π, pt, ⟨cπ, oπ, cΓ, -, le, fi⟩, -, -, -, -, ie⟩ D l cD a φ cφ ad z b
  obtain ⟨O, o1, o2⟩ := S.exists_nhds_one_subset_map_of_relIndex π cπ (Ge _) cD (relIndex_ne_zero_of_eventually_mem₂ cΓ a) fi
  obtain ⟨S₀, h0⟩ := hs_fin o1
  obtain ⟨S₁, h1⟩ := hs_fin (image_mem_nhds_one_of_isOpen_range cπ oπ _ b)
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  exact StableComplement.invariant_map_eq_zero (k := algebraicClosure K Ω) re (fun x o => ⟨⟨x, mem_algebraicClosure_iff.2 o⟩, rfl⟩) pt π cπ _ cD φ cφ ad (fun d m o => z d m (ie d (l m) o)) (fun d m => le ⟨d, l m, rfl⟩) S₀ S₁ (fun s a b => o2 s (h0 s b) a)
    fun s o => (h1 s o).imp fun _ => And.symm)
end ProPGrothendieck.SO.W

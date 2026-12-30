import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.Statements
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedNormalWords.SymplecticCoefficients

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration

theorem span_toZMod_abelianisation_gen_eq_top (p : ℕ) [Fact p.Prime] (g : ℕ) {F : Type} (ab : F → (SL g → ℤ_[p]))
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (gen : SL g → F)
    (hgen : ∀ a, κ (ab (gen a)) = Pi.single a 1) :
    Submodule.span (ZMod p) (Set.range fun b i => PadicInt.toZMod (ab (gen b) i)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hab : ∀ b, ab (gen b) = κ.symm (Pi.single b 1) := fun b => by
    rw [← hgen b, LinearEquiv.symm_apply_apply]
  let V : SL g → ℤ_[p] := fun i => ((v i).val : ℤ_[p])
  have hv : v = ∑ b, PadicInt.toZMod (κ V b) • (fun i => PadicInt.toZMod (ab (gen b) i)) := by
    funext i
    have e := linearMap_apply_eq_sum_single₂ p g κ.symm.toLinearMap (κ V) i
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at e
    have e2 : PadicInt.toZMod (V i) = v i := by simp [V]
    rw [Finset.sum_apply, ← e2, e, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, Pi.smul_apply, smul_eq_mul, hab]
  rw [hv]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

theorem rankThreeGeneratorRaising_of_steps (hS : SurfaceStepFiltration) : RankThreeGeneratorRaising := by
  intro p _ hp g hg F _ _ x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg φ hφ v hv m hm f hf
  exact (hS p hp g (by omega) F x hF ab hab hadd hx w (by omega)).2.2.2.2.2.2.2.2.2 (SL g) gen
    (span_toZMod_abelianisation_gen_eq_top p g ab κ gen hgen) φ hφ v hv m hm f hf

end MagnusRankThree
end PadicSections

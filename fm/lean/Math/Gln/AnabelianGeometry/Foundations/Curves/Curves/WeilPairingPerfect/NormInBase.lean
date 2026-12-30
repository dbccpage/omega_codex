import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Defs

namespace PadicSections
namespace K

open B V

theorem kummerCoverNormMemBase_holds : KummerCoverNormMemBase := by
  intro k F F' _ _ _ _ _ _ _ _ l f D c hstd h
  have := c.hfin
  have := c.hgal
  have hfix : ∀ σ : F' ≃ₐ[F] F', σ (ConjugateProduct F h) = ConjugateProduct F h := by
    intro σ
    unfold ConjugateProduct
    rw [finprod_eq_prod_of_fintype, map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)
  obtain ⟨n, hn⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (ConjugateProduct F h)).2 hfix
  exact ⟨n, hn⟩

end K
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.ValuationSubringTrace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem stabilizer_fixes_smaller_tower (hU : TowerUnramifiedOutside) (hB : twBase k L A l) {S S' : Set (HPlace k L)}
    (hSS : S ⊆ S') (W : towerPlace k L A l S')
    (hW : ∃ V ∈ S' \ S, W.1.comap (algebraMap L _) = V.1) (σ : towerGaloisGroup₂ k L A l S')
    (hσ : σ ∈ twStab W) :
    ∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) →
      ((σ y' : twT k L A l S') : A) = (y' : A) := by
  have hle := proLTower_mono_places k L A l S S' hSS
  have : IsGalois L (twT k L A l S) := tower_isGalois k L A l S
  obtain ⟨V, ⟨hVS', hVS⟩, hWV⟩ := hW
  have hk : ∀ c : k, algebraMap L (twT k L A l S) (algebraMap k L c) ∈ valuationSubringTrace hle W.1 := by
    intro c
    rw [valuationSubringTrace_mem, valuationSubringTrace_alg]
    exact W.2.2 c
  have hne : valuationSubringTrace hle W.1 ≠ ⊤ := by
    intro htop
    apply V.2.2
    rw [← hWV, ← valuationSubringTrace_L hle W.1, htop]
    ext x
    exact iff_of_true (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
  let W₀ : towerPlace k L A l S := ⟨valuationSubringTrace hle W.1, hne, hk⟩
  have hoff : ¬ twOverSet k L S _ W₀.1 := by
    rintro ⟨V', hV', hV'e⟩
    have : V' = V := Subtype.ext (by rw [← hV'e, ← hWV]; exact valuationSubringTrace_L hle W.1)
    exact hVS (this ▸ hV')
  have hst : restrictNormalOfLE hle σ ∈ twStab W₀ := valuationSubringTrace_stab hle W.1 σ hσ
  have h1 : restrictNormalOfLE hle σ = 1 := by
    have := (hU k L A l S hB).2.1 W₀ hoff
    rw [this] at hst
    exact hst
  exact (restrictNormalOfLE_ker hle σ).1 h1

end G
end PadicSections

end

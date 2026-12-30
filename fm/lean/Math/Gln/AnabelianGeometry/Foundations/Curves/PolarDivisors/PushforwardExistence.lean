import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants

noncomputable section

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B

theorem exists_divisor_pushforward : PhE := by
  intro k F' E _ _ _ _ _ _ _ b D'
  classical
  refine ⟨D'.sum fun W n => if h : (∀ c : k, algebraMap k F' c ∈ W.1.comap b.toRingHom) ∧
      W.1.comap b.toRingHom ≠ ⊤ then Finsupp.single (⟨W.1.comap b.toRingHom, h⟩ : HPlace k F') n
      else 0, ?_⟩
  intro V
  rw [Finsupp.sum_apply]
  refine Finsupp.sum_congr fun W _ => ?_
  split_ifs with h1 h2 h2
  · exact Finsupp.single_apply.trans (if_pos (Subtype.ext h2))
  · exact Finsupp.single_apply.trans (if_neg (fun h => h2 (congrArg Subtype.val h)))
  · exact absurd (h2 ▸ V.2) h1
  · rfl

end PadicSections.G.ZarhinThetaJacobians

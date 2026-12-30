import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Lifting
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Sums
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.HodgeTateLimit

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Motives
open AnabelianReciprocityLaw.DeRham

variable {p : ℕ} [Fact p.Prime] {B : DeRhamRing p}

theorem isDeRham_of_isCurveRep (hp : p ≠ 2) (tate : AxSenTate p) (approximation : Approximation)
    (homology : HomologyIsSum) (constituents : ConstituentsAreDeRham B) {N : ℕ} {τ : LocalRep p N}
    (h : IsCurveRep N τ) : B.IsDeRham τ := by
  have lift := lifting B tate
  obtain ⟨G, hτ, near⟩ := approximation p N τ hp h
  have limit (ε : ℝ) (hε : 0 < ε) :
      ∃ τ', IsRep G τ' ∧ B.IsDeRham τ' ∧ ∀ g ∈ G, ∀ i j, ‖τ' g i j - τ g i j‖ < ε := by
    obtain ⟨L, _, _, ρ, e, hρ, hg⟩ := near ε hε
    obtain ⟨s, A, hA⟩ := homology L p N ρ hρ
    refine ⟨localRep ρ e, isRep_localRep ρ e fun g h => (hg g h).imp fun _ => And.left,
      sumsAreDeRham tate lift constituents L N s ρ A hA e, fun g h => ?_⟩
    obtain ⟨σ, hσ, lt⟩ := hg g h
    rwa [localRep_eq ρ hσ]
  exact limitIsDeRham tate (weightDescent p) lift N G τ hτ
    (isHodgeTate_of_limit tate (weightDescent p) hτ fun ε hε =>
      (limit ε hε).imp fun _ h => ⟨h.1, h.2.1.isHodgeTate, h.2.2⟩) limit

end MainClauses.AnabelianReciprocity.ProP.Motives

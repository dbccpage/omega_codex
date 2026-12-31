import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.IndependenceOfNumberField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Uniqueness

open NumberField RamanujanSelberg

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open GeneralLinearForms.LocalBijection

namespace Canon
theorem rankOne {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {v : Pl K} {a ε} {par par' : Map v t}
    (h : IsCorrespondence a ε par) (h' : IsCorrespondence a ε par') (π : Irr v 1) : par' π = par π := by
  obtain ⟨r, -, hr⟩ := h.parameter π
  obtain ⟨r', -, hr'⟩ := h'.parameter π
  have := π.irr
  have : Nontrivial π.V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    exact bot_ne_top (α := Subrepresentation π.ρ) (Subrepresentation.ext (Subsingleton.elim _ _))
  funext g
  have e := (h'.determinants 1 π r' hr' g).symm.trans (h.determinants 1 π r hr g)
  rw [← hr, ← hr', Matrix.trace_fin_one, Matrix.trace_fin_one, ← Matrix.det_fin_one (r g), ← Matrix.det_fin_one (r' g)]
  exact smul_left_injective ℂ one_ne_zero e
end Canon

theorem s_canon [Footing] : St_canon := fun K _ _ p t v a ε par R k ha hε h hR => by
  obtain ⟨par₀, h₀, g, -⟩ := s_correspondence K p t v a ε k ha hε
  have e : @par = @par₀ := funext fun n => funext (s_unique K p t v ε par₀ par k ha.1 h₀.toIsBijection h.toIsBijection (Canon.rankOne h₀ h)
    (fun n => ⟨h₀.factors _ _, h.factors _ _⟩) n)
  exact e ▸ g R hR

end GeneralLinearForms.LocalLanglandsComparisonSteps

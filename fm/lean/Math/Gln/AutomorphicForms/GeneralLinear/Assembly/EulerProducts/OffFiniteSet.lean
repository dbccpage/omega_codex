import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem s_off : St_off := by
  rintro nd move S a ⟨β, μ, hβ, hμ, hC, hev⟩ ha
  obtain ⟨e, he⟩ := rational_places_aux_one
  have hS : ∀ᶠ p in cofinite, e p ∉ S := e.injective.tendsto_cofinite.eventually S.eventually_cofinite_notMem
  obtain ⟨H, hE, hH⟩ := move β (fun p => if e p ∈ S then 0 else a (e p)) μ
    (fun p z hz => by
      rcases Multiset.mem_add.1 hz with hz | hz
      · exact (hβ p z hz).le
      · by_cases h : e p ∈ S
        · simp [h] at hz
        · exact (ha _ h z (by simpa [h] using hz)).le)
    ((hS.and hev).mono fun p ⟨h, h'⟩ => by
      rw [if_neg h]
      exact h' _ ((((he p).2 p).1).2 dvd_rfl))
    (nd β μ hC)
  refine ⟨μ, H, hμ, hE, fun s hs => ?_⟩
  have key : HasProd (Set.mulIndicator {v | v ∉ S} fun v => (eulerFactorPolynomial (a v) (qs v s))⁻¹) (H s) := by
    rw [← e.hasProd_iff]
    convert hH s hs using 2 with p
    by_cases h : e p ∈ S
    · simp [h]
    · simp [h, eulerFactorPolynomial, qs, q, (he p).1, Multiset.prod_map_inv]
  exact hasProd_subtype_iff_mulIndicator.2 key

end GeneralLinearForms.LanglandsGroupStatements

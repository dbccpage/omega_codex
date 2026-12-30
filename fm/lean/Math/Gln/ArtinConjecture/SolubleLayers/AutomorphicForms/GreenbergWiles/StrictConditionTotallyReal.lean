import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.AdjointSelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.TotallyReal
namespace ArtinSoluble.X.TotallyRealGreenbergWiles
open PoitouTate₃ GreenbergWiles₃

theorem greenbergWilesTotallyReal_holds : ArtinGalois.Sel.GreenbergWilesTotallyReal := by
  classical
  intro p _ M M' A _ _ _ ρ ρ' B U ι _ v a odd h d t real
  obtain ⟨inv, b⟩ := ClassicalResults.brauer_proof p
  have hv : ALevel p U v := ⟨h.isOpen, .inr odd, h.inj, h.over_p⟩
  have := @Fintype.ofFinite _ (U.quotient_finite_of_isOpen h.isOpen)
  have e : ar U (res U ρ') = a ^ U.index := by
    rw [archimedeanFactor_totallyReal odd (fun g => (real g).1) d, Subgroup.index, Nat.card_eq_fintype_card]
    exact Finset.prod_eq_pow_card fun x _ => (real (sec x)⁻¹).2
  have := (b.base.greenberg_wiles_formula hv d t .univ (b.count hv d t)).le
  rwa [e, Finset.compl_univ, Finset.prod_empty, mul_one] at this

end ArtinSoluble.X.TotallyRealGreenbergWiles

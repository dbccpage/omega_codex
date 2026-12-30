import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.EtalePropertiesLemmas
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
theorem etIn (l : ℕ) [Fact l.Prime] : PerfectRingCohomology.EtIn (W l) where
  real := ⟨adicLimitToWeil, span_range_adicLimitToWeil, exists_limit_pb_adicLimitToWeil_eq_pull⟩
  cyc := fun _ d hf _ n => exists_generator_top_torsionCohomology hf n _ (two_mul d).symm
  nd := fun _ d hf _ _ _ h x hx => eq_zero_of_forall_ext_comp_eq_zero hf h (two_mul d).symm x hx
  van := fun _ d hf i hi => rationalAdicCohomology_subsingleton hf i (by omega)
  sum := torsionCohomology_eq_zero_of_pb_cover
  dual := fun k _ w _ f d i j hf h => exists_pairing_gal_equivariant (W l) k w f d i j hf
    fun _ _ hF => exists_pairing_pull_equivariant hF (h.trans (two_mul d).symm)

end EtaleCohomologyTheory

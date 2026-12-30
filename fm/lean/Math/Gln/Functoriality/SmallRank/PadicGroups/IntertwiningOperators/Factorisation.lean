import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.WhittakerCompatibility
namespace SymplecticTransfer
theorem t5Fact : T5Fact := fun _ _ _ _ _ _ _ hn _ _ _ _ B 𝔣 hA => IntertwiningOperatorMajorants.stFact hn B.2.1 (B.2.2.2 𝔣) hA
theorem whittakerOfRankOneFactorization_holds : WhittakerOfRankOneFactorization := fun _ _ _ _ _ _ _ _ _ _ _ _ B 𝔣 hA _ hE h22 _ _ =>
  IntertwiningOperatorMajorants.whittakerIntertwiningConvergence_of_whittakerBoundGL B.2.1 (B.2.2.2 𝔣) hA hE h22
end SymplecticTransfer

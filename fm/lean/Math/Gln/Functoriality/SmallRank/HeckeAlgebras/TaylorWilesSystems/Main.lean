import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelHeckeMatrices
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GaloisConjugacy
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TameLogarithm
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelPolarisedLifts
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ChangeOfCoefficients
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.LocalisedConstituents
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.CharactersSeparatePoints
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ResidualFormsOperators
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section

theorem taylorWilesSystemsExist_of_conditionAtDatum (hFm : T.FormsFiniteFreeBaseChange) (hLoc : T.LocalisationIdempotentBaseChange) (hH1 : T.H1) (hH2 : T.H2) (hTW : T.TaylorWilesLevelResidual) (hRc : T.LocalReciprocityProperties)
    (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) (hQ : ∀ (c : TaylorWilesLevels.Ctx) (d : TaylorWilesLevels.TaylorWilesLevelData₃ c), TaylorWilesLevels.TaylorWilesLevelData₃.TaylorWilesConditionAtDatum c d) : T.TaylorWilesSystemsExist := by
  intro l a _ E F L _ T ρb Γ _ U Δ' D ι _ _ κ _ τ 𝒜 S hres heig hcard hcong hS hex
  let c : TaylorWilesLevels.Ctx := ⟨l, a, E, F, L, T, ρb, Γ, U, Δ', D, ι, κ, τ, 𝒜, S, hres, heig, hcard, hcong, hS, hex, hFm, hLoc,
    ParahoricHeckeTheory.finIdx, hH1, hH2, hTW, hRc, hHM, TaylorWilesLevels.splitDense, TaylorWilesLevels.lift, TaylorWilesLevels.jointTri, TaylorWilesLevels.hkS, TaylorWilesLevels.hkC, TaylorWilesLevels.groupRingCompleteLocal_restated,
    TaylorWilesLevels.commonEig, TaylorWilesLevels.nilRed, TaylorWilesLevels.hyp, TaylorWilesLevels.tameLog, TaylorWilesLevels.tW0unr, TaylorWilesLevels.tW0ram, TaylorWilesLevels.irrGen, TaylorWilesLevels.galConj⟩
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  refine ⟨c.dd, c.M0, ⟨TaylorWilesLevels.baseLevelRankPos₂ c, TaylorWilesLevels.m0Base c, ⟨a, fun N hN q Q hOk => ?_⟩⟩, fun k => TaylorWilesLevels.baseLevelOccurrence₂ c k⟩
  exact hQ c ⟨q, N, Q, hOk, TaylorWilesLevels.galQ, (Nat.lt_pow_self hl).le.trans (Nat.pow_le_pow_right (by omega) hN)⟩

end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section

theorem TaylorWilesLevels.TaylorWilesLevelData₃.taylorWilesForPiece₂ (c : TaylorWilesLevels.Ctx) (d : TaylorWilesLevels.TaylorWilesLevelData₃ c) : TaylorWilesLevels.TaylorWilesLevelData₃.TaylorWilesForPiece c d := by
  intro τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i
  by_cases h : ψ (d.groupRingFactorGenerator i) = 1
  · exact TaylorWilesLevels.TaylorWilesLevelData₃.taylorWilesForPieceCases_true c d τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i ⟨fun _ => rfl, fun _ => h⟩
  · exact TaylorWilesLevels.TaylorWilesLevelData₃.taylorWilesForPieceCases_false c d τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i
      ⟨fun h' => absurd h' h, fun h' => absurd h' Bool.false_ne_true⟩

theorem TaylorWilesLevels.TaylorWilesLevelData₃.taylorWilesConditionAtDatum₂ (c : TaylorWilesLevels.Ctx) (d : TaylorWilesLevels.TaylorWilesLevelData₃ c) : TaylorWilesLevels.TaylorWilesLevelData₃.TaylorWilesConditionAtDatum c d :=
  TaylorWilesLevels.CharacterDecomposition₂.heckeModule_of_taylorWilesForPiece (TaylorWilesLevels.TaylorWilesLevelData₃.taylorWilesForPiece₂ c d) (TaylorWilesLevels.TaylorWilesLevelData₃.tauEx c d) (TaylorWilesLevels.TaylorWilesLevelData₃.qLoc c d (TaylorWilesLevels.TaylorWilesLevelData₃.trsBij c d))

theorem taylorWilesSystemsExist₂ (hFm : T.FormsFiniteFreeBaseChange) (hLoc : T.LocalisationIdempotentBaseChange) (hH1 : T.H1) (hH2 : T.H2) (hTW : T.TaylorWilesLevelResidual) (hRc : T.LocalReciprocityProperties)
    (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) : T.TaylorWilesSystemsExist :=
  taylorWilesSystemsExist_of_conditionAtDatum hFm hLoc hH1 hH2 hTW hRc hHM TaylorWilesLevels.TaylorWilesLevelData₃.taylorWilesConditionAtDatum₂

end
end TameTaylorWilesSystems
end

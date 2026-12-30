import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.Conclusions
namespace SymmetricPowerDeduction
open Loc AutomorphicData
def SymmetricPowerIsobaricLift (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (π ω : W.Cusp K), W.rank π = 2 → W.rank ω = 1 →
  W.tw (W.dual π) ω = π → ∃ V : ℕ → W.IsobaricSumRealShifts K, (∀ k, Unitary (V k) ∧ isobaricRank (V k) = k + 1) ∧
    isobaricParameter (V 0) = W.par (W.one K) ∧ isobaricParameter (V 1) = W.par π ∧
    ∀ k, tensorFamily₂ (W.par π) (isobaricParameter (V (k + 1))) = isobaricParameter (V (k + 2)) + tensorFamily₂ (isobaricParameter (V k)) (W.par ω)
end SymmetricPowerDeduction

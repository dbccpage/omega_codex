import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
open NumberField Filter
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def paddingConverseDatum {k : Fld} [NumberField k] (S : Finset (AutomorphicTensorProduct.Pl k)) (A : ℝ) : CD S 1 where
  D v := {ch (nu _ (-(A : ℂ)))}
  gen v _ := ⟨fun a ha => by
      rw [Multiset.mem_singleton] at ha; subst ha
      exact ⟨by rw [dim_charClass (nu_cont _)]; exact one_pos, LocalHarmonicAnalysis.LinkedSegments.Cu.gp (WeilDeligneTheory.F.psi_good _) (cuspidal_charClass (nu_cont _))⟩,
    by simp [rk, dim_charClass (nu_cont _)]⟩
  unr := ⟨|A|, Filter.Eventually.of_forall fun v a ha => ⟨-(A : ℂ), by simp, Multiset.mem_singleton.1 ha⟩⟩
def EpsFin : Prop := ∀ (k : Fld) [NumberField k] (S : Finset (AutomorphicTensorProduct.Pl k)) (n : ℕ) (φ : CD S n) (N : ℕ)
  (τ : Cusp k (Fin N)) P Pd ε, 0 < N → φ.LE τ P Pd ε → ∀ s : ℂ,
  (Function.mulSupport fun v : {v // v ∉ S} => ((φ.D v).map fun a => ε v a s).prod).Finite
def PadNice : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (m : ℕ) (T : Types k (2 * m + 1)) (l : ArithProgressionWeights k)
  (A : ℝ), IsUnramifiedCMField k → 1 ≤ m → (2 * m + 1).Prime → 0 ≤ A → IsNiceConverseDatum T l (paddingConverseDatum T.S A) (A + 2)
end BaseChangeAndInduction

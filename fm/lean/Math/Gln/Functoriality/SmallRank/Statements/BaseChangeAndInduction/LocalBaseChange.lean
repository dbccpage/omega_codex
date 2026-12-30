import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
def LocBC2 : Prop := ForallCyclicUnramifiedCM fun k k' _ _ _ _ d _ _ η C => ∀ (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k'), ov C.le v = {w} →
  ∃ B : Cl (ptV k v) → Multiset (Cl (ptV k' w)),
    (∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → isobaricSupport A' w = (isobaricSupport A v).bind B) ∧
    (∀ a, Cu a → AllCuspidal (B a) ∧ rk (B a) = dm a ∧ ∀ χ : Chr (ptV k v), Continuous χ → B (tw χ a) = (B a).map (tw (cN C.le w χ))) ∧
    (∀ a b, Cu a → Cu b → ip (B a) (B b) = ((Finset.range d).filter fun j => a = tw (lch η v ^ j) b).card) ∧
    (∀ χ : Chr (ptV k v), Continuous χ → B (ch χ) = {ch (cN C.le w χ)}) ∧
    ∀ a, Cu a → ((∀ u, ‖(cc a u : ℂ)‖ = 1) → ∀ b ∈ B a, ∀ u, ‖(cc b u : ℂ)‖ = 1) ∧ B (mirrorClass a) = (B a).map mirrorClass ∧
      (tw (lch η v) a = a → ∀ b ∈ B a, dm a = d * dm b)
end BaseChangeAndInduction

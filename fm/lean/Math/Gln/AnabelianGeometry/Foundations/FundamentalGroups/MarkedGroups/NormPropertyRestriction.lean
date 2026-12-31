import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.NormPropertyTransport

noncomputable section

namespace PadicSections
namespace G

open B

def CanonicalGeneratorRestricts : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S S' : Set (HPlace k L)), twBase k L A l → S ⊆ S' → ∀ z : ℕ → k, twRoots k l z →
    ∀ (W' : towerPlace k L A l S') (si : towerGaloisGroup₂ k L A l S') (g : towerGaloisGroup₂ k L A l S), twCan z W' si →
      (∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) →
        ((g y : twT k L A l S) : A) = ((si y' : twT k L A l S') : A)) →
      ∃ W : towerPlace k L A l S, W.1.comap (algebraMap L _) = W'.1.comap (algebraMap L _) ∧
        twCan z W g

def TowerGroupNormProperty : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S → ∀ z : ℕ → k, twRoots k l z →
    ∀ (r : ℕ) (Wc : Fin r → towerPlace k L A l S) (c : Fin r → towerGaloisGroup₂ k L A l S),
      (∀ i, ∃ V ∈ S, (Wc i).1.comap (algebraMap L _) = V.1) →
      (∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1) →
      (∀ i, twCan z (Wc i) (c i)) →
      MarkedGroupNormProperty.markedGroupNormProperty₂ l (towerGaloisGroup₂ k L A l S) c

theorem datum_normProperty_of_restriction (hEb : TowerQuotientByInertia) (hRC : CanonicalGeneratorRestricts) (hN : TowerGroupNormProperty) :
    DatumNormProperty := by
  intro k L A _ _ _ _ _ l S x z W r Wc de c hc ht hp hf hyp
  obtain ⟨-, eb, heb⟩ := hEb k L A l S x z W r Wc de c hc ht hp hf hyp
  obtain ⟨hT, hx, hz, hW, hWc, hWu, hde, hci⟩ := hyp
  have hB : twBase k L A l :=
    ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩
  set D := twSdDat l (insert x S) hc ht hp hf r de c
  let c' : Fin r → towerGaloisGroup₂ k L A l S := fun i => eb (quotientPlaceGenerators D i)
  have hres : ∀ i, ∃ Wi : towerPlace k L A l S,
      Wi.1.comap (algebraMap L _) = (Wc i).1.comap (algebraMap L _) ∧ twCan z Wi (c' i) :=
    fun i => hRC k L A l S (insert x S) hB (Set.subset_insert x S) z hz (Wc i) (c i) (c' i)
      (hci i) (fun y y' hy => heb (c i) y y' hy)
  choose Wr hWr hcan using hres
  rw [MarkedGroupNormProperty.normProperty_iff_markedGroupNormProperty]
  refine MarkedGroupNormTransport.markedGroupNormProperty_of_equiv eb (quotientPlaceGenerators D) c' (fun i => rfl) ?_
  refine hN k L A l S hT z hz r Wr c' (fun i => ?_) (fun V hV => ?_) hcan
  · rw [hWr i]; exact hWc i
  · simp only [hWr]; exact hWu V hV

end G
end PadicSections

end

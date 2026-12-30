import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward

noncomputable section

namespace PadicSections
namespace G

open B

def TwDatumC : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (x : HPlace k L), twTowHyp k L A l S → x ∉ S →
    ∀ z : ℕ → k, twRoots k l z →
    ∀ (W : towerPlace k L A l (insert x S)), W.1.comap (algebraMap L _) = x.1 →
    ∀ (r : ℕ) (Wc : Fin r → towerPlace k L A l (insert x S)),
      (∀ i, ∃ V ∈ S, (Wc i).1.comap (algebraMap L _) = V.1) →
      (∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1) →
      ∃ (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hr : D.r = r)
        (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S),
        (∀ (g : D.E) (y : twT k L A l S) (y' : twT k L A l (insert x S)), (y' : A) = (y : A) →
          ((eb (g : DatumQuotientGroup D) y : twT k L A l S) : A) = ((e g y' : twT k L A l (insert x S)) : A)) ∧
        twCan z W (e D.de) ∧ (∀ i, twCan z (Wc i) (e (D.c (Fin.cast hr.symm i)))) ∧
        (twStab W = (Subgroup.zpowers (e D.de)).topologicalClosure) ∧
        (∀ i, twStab (Wc i) =
          (Subgroup.zpowers (e (D.c (Fin.cast hr.symm i)))).topologicalClosure) ∧
        ((sdJ D).map e.toMulEquiv.toMonoidHom =
          (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure) ∧
        freeRankFormulaByCharacters D ∧ sdRes D ∧ sdNm D ∧ characterLiftRankFormula D

def TwEigC : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S →
    ∀ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph →
    ∀ (ga : towerGaloisGroup₂ k L A l S) (s : ℕ), 1 ≤ s →
    ∀ σ : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S,
      (∀ g, twIsConj (ph ^ s) g (ga⁻¹ * σ g * ga)) → CgEigF l σ

def TwBlockOneC : Prop := TwDatumC ∧ TwEigC ∧ ExistsNormalLayerGenusTwoLe

end G
end PadicSections

end

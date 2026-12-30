import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms

noncomputable section

namespace PadicSections
namespace G

open B

def twTowHyp (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) : Prop :=
  IsAlgClosed k ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ IsFunField k L ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧
    l.Prime ∧ (l : k) ≠ 0 ∧ twHypS S

def twRoots (k : Type) [Field k] (l : ℕ) (z : ℕ → k) : Prop :=
  ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a

def twCan {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (z : ℕ → k) (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S) : Prop :=
  si ∈ twStab W ∧ ∀ V : HPlace k L, W.1.comap (algebraMap L _) = V.1 → ∀ t : L, IsUnif V t →
    ∀ (a : ℕ) (m : ℤ) (y : twT k L A l S), y ≠ 0 →
      W.1.valuation (y ^ (l ^ a) * algebraMap L _ t ^ (-m)) = 1 →
      W.1.valuation (si y / y - algebraMap L _ (algebraMap k L (z a)) ^ m) < 1

def TowerDatumExists : Prop :=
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
        sdFr D ∧ sdRes D ∧ sdNm D ∧ sdRk D

def FrobeniusNoFixedAbelianVector : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S →
    ∀ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph →
    ∀ (H : Subgroup (towerGaloisGroup₂ k L A l S)), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    ∀ (ga : towerGaloisGroup₂ k L A l S) (s : ℕ), 1 ≤ s →
      (∀ y ∈ H, ∀ y', twIsConj (ph ^ s) y y' → ga * y' * ga⁻¹ ∈ H) →
      ∀ x ∈ H, ∀ x', twIsConj (ph ^ s) x x' → ga * x' * ga⁻¹ * x⁻¹ ∈ sdComm H → x ∈ sdComm H

def ExistsNormalLayerGenusTwoLe : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      ∃ N ≤ H, N.Normal ∧ IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) ∧
        letI : Algebra k (IntermediateField.fixedField N) :=
          ((algebraMap L (IntermediateField.fixedField N)).comp (algebraMap k L)).toAlgebra
        GenusGeTwo k (IntermediateField.fixedField N)

def TwBlockOne : Prop := TowerDatumExists ∧ FrobeniusNoFixedAbelianVector ∧ ExistsNormalLayerGenusTwoLe

end G
end PadicSections

end

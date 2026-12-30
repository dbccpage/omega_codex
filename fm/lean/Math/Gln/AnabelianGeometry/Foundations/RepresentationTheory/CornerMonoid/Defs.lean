import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.JointEndomorphismFamilies
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.Statement
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)} {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)}
  {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type} [Group G]

structure CornerMonoidData (X : Src K) (om : TeichmullerMapData X.k p) (Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X))
    (Mv : Model W0 (p : W0) (SiV X)) (G PP : Type) [Group G] (j : Fin X.J) where
  Mo : Type
  [mo : Monoid Mo]
  HH : Type
  [gp : Group HH]
  [tp : TopologicalSpace HH]
  [tg : IsTopologicalGroup HH]
  [cp : CompactSpace HH]
  [td : TotallyDisconnectedSpace HH]
  ia : HH →* Mo
  r : ℕ
  s : ℕ
  Rt : Mo →* Matrix (Fin r) (Fin r) (WittRingOfSource X om)
  Ru : Mo →* Matrix (Fin s) (Fin s) (WittRingOfSource X om)
  chM : G → Mo →* (WittRingOfSource X om)ˣ
  laM : PP → Mo →* (WittRingOfSource X om)ˣ
  pi : HH →* Matrix.GeneralLinearGroup (Fin 2) W0
  io : Matrix (Fin r) (Fin s) (WittRingOfSource X om)
  ρ : Representation (WittRingOfSource X om) G (Fin r → WittRingOfSource X om)
  real : Mo → JointEndomorphismFamily X om Md Mu Mt Mv G PP
  e : JointEndomorphismFamily X om Md Mu Mt Mv G PP
  bt : ∀ κ, Module.Basis (Fin r) (Wkk X om κ) (LinearMap.range (e.Bt κ))
  bu : ∀ κ, Module.Basis (Fin s) (Wkk X om κ) (LinearMap.range (e.Bu κ))
  bv : ∀ κ, Module.Basis (Fin 2) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (e.TargetEndomorphism j κ))

attribute [instance] CornerMonoidData.mo CornerMonoidData.gp CornerMonoidData.tp CornerMonoidData.tg CornerMonoidData.cp CornerMonoidData.td

def CornerMonoidData.IsCornerMonoidData {j : Fin X.J} (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ)
    (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)) (iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ)
    (D : CornerMonoidData X om Md Mu Mt Mv G PP j) : Prop :=
  IsInJointWordClosure ch la (Slj X j) D.e ∧ D.e.mul D.e = D.e ∧ (∀ g, D.e.cg g = 1) ∧ (∀ P, D.e.cp P = 1) ∧
  Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (D.e.TargetEndomorphism j 1)) = 2 ∧
  (∀ j', j' ≠ j → Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (D.e.TargetEndomorphism j' 1)) = 1) ∧
  D.real 1 = D.e ∧ (∀ a b, D.real (a * b) = (D.real a).mul (D.real b)) ∧
  (∀ a, D.e.Under (D.real a) ∧ IsInJointWordClosure ch la Set.univ (D.real a)) ∧
  (∀ B, IsInJointWordClosure ch la Set.univ B → D.e.Under B → ∃ a, D.real a = B) ∧
  (∀ h, IsInJointWordClosure ch la (Slj X j) (D.real (D.ia h))) ∧
  (∀ B, IsInJointWordClosure ch la (Slj X j) B → D.e.Under B → ∃ h, D.real (D.ia h) = B) ∧
  (∀ a κ, LinearMap.toMatrix (D.bt κ) (D.bt κ) (IdempotentCornerMaps.cornerMap Mt κ (D.e.Bt κ) ((D.real a).Bt κ) (D.e.Bt κ)) =
    (D.Rt a).map (Ideal.Quotient.mk _)) ∧
  (∀ a κ, LinearMap.toMatrix (D.bu κ) (D.bu κ) (IdempotentCornerMaps.cornerMap Mu κ (D.e.Bu κ) ((D.real a).Bu κ) (D.e.Bu κ)) =
    (D.Ru a).map (Ideal.Quotient.mk _)) ∧
  (∀ h κ, LinearMap.toMatrix (D.bv κ) (D.bv κ)
      (IdempotentCornerMaps.cornerMap Mv κ (D.e.TargetEndomorphism j κ) ((D.real (D.ia h)).TargetEndomorphism j κ) (D.e.TargetEndomorphism j κ)) =
    (D.pi h : Matrix (Fin 2) (Fin 2) W0).map (Ideal.Quotient.mk _)) ∧
  (∀ g a, D.chM g a = (D.real a).cg g) ∧ (∀ P a, D.laM P a = (D.real a).cp P) ∧
  (∀ κ i, iom κ ((D.bu κ i : Mu.L κ) : Mu.A κ) =
    ∑ l, (Ideal.Quotient.mk _ (D.io l i) : Wkk X om κ) • ((D.bt κ l : Mt.L κ) : Mt.A κ)) ∧
  ∀ g κ i, ac κ g ((D.bt κ i : Mt.L κ) : Mt.A κ) =
    ∑ l, (Ideal.Quotient.mk _ (LinearMap.toMatrix' (D.ρ g) l i) : Wkk X om κ) • ((D.bt κ l : Mt.L κ) : Mt.A κ)

end

def WittRingAlgebraicStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → ∀ W0 : Subring (PadicAlgCl p), KummerReductionSourceData.WRing X om W0 →
  ∀ (Mo : Type) [Monoid Mo] (HH : Type) [Group HH] [TopologicalSpace HH] [IsTopologicalGroup HH]
    [CompactSpace HH] [TotallyDisconnectedSpace HH] (ia : HH →* Mo)
    (r s : ℕ) (Rt : Mo →* Matrix (Fin r) (Fin r) (WittRingOfSource X om)) (Ru : Mo →* Matrix (Fin s) (Fin s) (WittRingOfSource X om))
    (G : Type) [Group G] [Fintype G] (PP : Type) [Fintype PP]
    (ch : G → Mo →* (WittRingOfSource X om)ˣ) (la : PP → Mo →* (WittRingOfSource X om)ˣ) (pi : HH →* Matrix.GeneralLinearGroup (Fin 2) W0),
    (∀ i j, Continuous fun h => Rt (ia h) i j) →
    (∀ i j, Continuous fun h => (pi h : Matrix (Fin 2) (Fin 2) W0) i j) →
    (∀ g, Continuous fun h => ((ch g (ia h) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) →
    (∀ P, Continuous fun h => ((la P (ia h) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) →
    (∀ s' : Matrix.SpecialLinearGroup (Fin 2) W0, ∃ h, (pi h : Matrix (Fin 2) (Fin 2) W0) = s') →
  ∀ io : Matrix (Fin r) (Fin s) (WittRingOfSource X om), Function.Injective io.mulVec → (∀ B, io * Ru B = Rt B * io) →
  ∀ ρ : Representation (WittRingOfSource X om) G (Fin r → WittRingOfSource X om),
    (∀ g B x, ρ g ((Rt B).mulVec x) = ((ch g B : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) • (Rt B).mulVec (ρ g x)) →
    (∀ n : ℕ, 1 ≤ n → ∀ E' : Submodule (WittRingOfSource X om) (Fin n → Fin r → WittRingOfSource X om), (∀ m ∈ E', ∀ c, m c ∈ N0M Rt) →
      (∀ h : HH, pi h = 1 → (∀ g, ch g (ia h) = 1) →
        ∀ m ∈ E', (fun c => (Rt (ia h)).mulVec (m c)) ∈ E') →
      ∃ I : ℕ → Set (G → Fin n → WittRingOfSource X om),
        (∀ κ, ∀ i ∈ I κ, ∀ x ∈ N0M Rt, ∃ e ∈ E', ∃ z : Fin n → Fin r → WittRingOfSource X om,
          repSumAction ρ i x = e + (p : WittRingOfSource X om) ^ κ • z) ∧
        ∀ κ κ₁, κ₁ ≤ κ → ∀ ph : Matrix (Fin n) (Fin n) (MonoidAlgebra (WittRingOfSource X om) G),
          (∀ i ∈ I κ, ∀ c, ∃ z : MonoidAlgebra (WittRingOfSource X om) G, ph.mulVec (monoidAlgebraVector i) c = (p : WittRingOfSource X om) ^ κ₁ • z) →
          ∀ m ∈ E', ∃ z : Fin n → Fin r → WittRingOfSource X om, monoidAlgebraMatrixAction ρ ph m = (p : WittRingOfSource X om) ^ κ₁ • z) →
  ∃ k : HH, ¬ IsScal (pi k) ∧ (∀ P, la P (ia k) = 1) ∧
    ∀ B : Mo, Matrix.trace (Ru (B * ia k)) = Matrix.trace (Ru B)

end Hzk
end G
end PadicSections

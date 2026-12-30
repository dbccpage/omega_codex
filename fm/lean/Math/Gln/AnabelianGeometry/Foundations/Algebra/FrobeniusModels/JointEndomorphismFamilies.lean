import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.Decomposition

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p)
  {W0 : Subring (PadicAlgCl p)} (Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X))
  (Mv : Model W0 (p : W0) (SiV X)) (G : Type) (PP : Type)

structure JointEndomorphismFamily where
  Bd : ∀ κ, Md.L κ →ₗ[Wkk X om κ] Md.L κ
  Bu : ∀ κ, Mu.L κ →ₗ[Wkk X om κ] Mu.L κ
  Bt : ∀ κ, Mt.L κ →ₗ[Wkk X om κ] Mt.L κ
  TargetEndomorphism : Fin X.J → ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ
  cg : G → (WittRingOfSource X om)ˣ
  cp : PP → (WittRingOfSource X om)ˣ

variable {X om Md Mu Mt Mv G PP}

def IsInJointWordClosure (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ) (Sl : Set (LetterTuple X))
    (B : JointEndomorphismFamily X om Md Mu Mt Mv G PP) : Prop :=
  ∀ κ₀, ∃ u : List (LetterTuple X), u ≠ [] ∧ (∀ d ∈ u, d ∈ Sl) ∧ (∀ g, B.cg g = wordCharacterProduct ch g u) ∧
    (∀ P, B.cp P = wordCharacterProduct la P u) ∧ ∀ κ ≤ κ₀,
    (∀ x : Md.L κ, (B.Bd κ x : Md.A κ) = Md.ModelWordOperator κ u x) ∧ (∀ x : Mu.L κ, (B.Bu κ x : Mu.A κ) = Mu.ModelWordOperator κ u x) ∧
    (∀ x : Mt.L κ, (B.Bt κ x : Mt.A κ) = Mt.ModelWordOperator κ u x) ∧
    ∀ j' (x : Mv.L κ), (B.TargetEndomorphism j' κ x : Mv.A κ) = Mv.ModelWordOperator κ (u.map (prj X j')) x

def JointEndomorphismFamily.mul (B B' : JointEndomorphismFamily X om Md Mu Mt Mv G PP) : JointEndomorphismFamily X om Md Mu Mt Mv G PP where
  Bd κ := B.Bd κ * B'.Bd κ
  Bu κ := B.Bu κ * B'.Bu κ
  Bt κ := B.Bt κ * B'.Bt κ
  TargetEndomorphism j κ := B.TargetEndomorphism j κ * B'.TargetEndomorphism j κ
  cg g := B.cg g * B'.cg g
  cp P := B.cp P * B'.cp P

def JointEndomorphismFamily.Under (e B : JointEndomorphismFamily X om Md Mu Mt Mv G PP) : Prop := (e.mul B).mul e = B

end

end Hzk
end G
end PadicSections

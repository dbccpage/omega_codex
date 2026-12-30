import Gln.AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.WordCharacters
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.JointEndomorphismFamilies

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem mul_apply_eq_wordOperator_append {W : Type} [CommRing W] {pW : W} {Sg : Type} (M : Model W pW Sg) (κ : ℕ)
    (a b : M.L κ →ₗ[PowerQuotientRing W pW κ] M.L κ) (u v : List Sg) (ha : ∀ x, (a x : M.A κ) = M.ModelWordOperator κ u x)
    (hb : ∀ x, (b x : M.A κ) = M.ModelWordOperator κ v x) : ∀ x, ((a * b) x : M.A κ) = M.ModelWordOperator κ (v ++ u) x := by
  intro x
  rw [Module.End.mul_apply, ha, hb, wordOperator_append]
  rfl

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)} {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)}
  {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type}

def JointFamilyOfWord (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ)
    (hd : ∀ d κ, ∀ x ∈ Md.L κ, Md.T d κ x ∈ Md.L κ) (hu : ∀ d κ, ∀ x ∈ Mu.L κ, Mu.T d κ x ∈ Mu.L κ)
    (ht : ∀ d κ, ∀ x ∈ Mt.L κ, Mt.T d κ x ∈ Mt.L κ) (hv : ∀ d κ, ∀ x ∈ Mv.L κ, Mv.T d κ x ∈ Mv.L κ)
    (u : List (LetterTuple X)) : JointEndomorphismFamily X om Md Mu Mt Mv G PP where
  Bd κ := WordOperatorRestrict Md hd κ u
  Bu κ := WordOperatorRestrict Mu hu κ u
  Bt κ := WordOperatorRestrict Mt ht κ u
  TargetEndomorphism j κ := WordOperatorRestrict Mv hv κ (u.map (prj X j))
  cg g := wordCharacterProduct ch g u
  cp P := wordCharacterProduct la P u

theorem jointEndomorphismFamily_mul_assoc₂ (a b c : JointEndomorphismFamily X om Md Mu Mt Mv G PP) : (a.mul b).mul c = a.mul (b.mul c) := by
  simp only [JointEndomorphismFamily.mul, mul_assoc]

theorem jointEndomorphismFamily_under_mul_mul (e B : JointEndomorphismFamily X om Md Mu Mt Mv G PP) (he : e.mul e = e) :
    e.Under ((e.mul B).mul e) := by
  unfold JointEndomorphismFamily.Under
  rw [← jointEndomorphismFamily_mul_assoc₂ e (e.mul B) e, ← jointEndomorphismFamily_mul_assoc₂ e e B, he, jointEndomorphismFamily_mul_assoc₂ (e.mul B) e e, he]

theorem isInJointWordClosure_mul_jointFamilyOfWord_mul (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ) (Sl : Set (LetterTuple X))
    (hd : ∀ d κ, ∀ x ∈ Md.L κ, Md.T d κ x ∈ Md.L κ) (hu : ∀ d κ, ∀ x ∈ Mu.L κ, Mu.T d κ x ∈ Mu.L κ)
    (ht : ∀ d κ, ∀ x ∈ Mt.L κ, Mt.T d κ x ∈ Mt.L κ) (hv : ∀ d κ, ∀ x ∈ Mv.L κ, Mv.T d κ x ∈ Mv.L κ)
    (e : JointEndomorphismFamily X om Md Mu Mt Mv G PP) (he : IsInJointWordClosure ch la Sl e) (u : List (LetterTuple X)) (hu' : ∀ d ∈ u, d ∈ Sl) :
    IsInJointWordClosure ch la Sl ((e.mul (JointFamilyOfWord ch la hd hu ht hv u)).mul e) := by
  intro κ₀
  obtain ⟨w0, hne, hSl, hcg, hcp, hlev⟩ := he κ₀
  refine ⟨w0 ++ (u ++ w0), by simp [hne], ?_, fun g => ?_, fun P => ?_, fun κ hκ => ?_⟩
  · intro d hdm
    simp only [List.mem_append] at hdm
    rcases hdm with h | h | h
    · exact hSl d h
    · exact hu' d h
    · exact hSl d h
  · show e.cg g * wordCharacterProduct ch g u * e.cg g = _
    rw [hcg, chw_append_eq_mul, chw_append_eq_mul, mul_assoc]
  · show e.cp P * wordCharacterProduct la P u * e.cp P = _
    rw [hcp, chw_append_eq_mul, chw_append_eq_mul, mul_assoc]
  · obtain ⟨h1, h2, h3, h4⟩ := hlev κ hκ
    refine ⟨?_, ?_, ?_, fun j' => ?_⟩
    · exact mul_apply_eq_wordOperator_append Md κ _ _ _ _ (mul_apply_eq_wordOperator_append Md κ _ _ _ _ h1 (fun x => rfl)) h1
    · exact mul_apply_eq_wordOperator_append Mu κ _ _ _ _ (mul_apply_eq_wordOperator_append Mu κ _ _ _ _ h2 (fun x => rfl)) h2
    · exact mul_apply_eq_wordOperator_append Mt κ _ _ _ _ (mul_apply_eq_wordOperator_append Mt κ _ _ _ _ h3 (fun x => rfl)) h3
    · rw [List.map_append, List.map_append]
      exact mul_apply_eq_wordOperator_append Mv κ _ _ _ _ (mul_apply_eq_wordOperator_append Mv κ _ _ _ _ (h4 j') (fun x => rfl)) (h4 j')

end

end Hzk
end G
end PadicSections

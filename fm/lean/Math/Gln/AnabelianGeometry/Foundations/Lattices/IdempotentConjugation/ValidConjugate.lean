import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.IdempotentConjugation.WordRepresentation

noncomputable section

namespace PadicSections
namespace G
namespace ConjugateIdempotentValidity

open TruncatedWittModel KummerReductionSourceData WordOperatorAppend WordRepresentedFamily WordOperatorStatements

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem mul_corner_mul_eq_of_idempotent {M : Type} [Monoid M] (e a : M) (he : e * e = e) :
    e * (e * a * e) * e = e * a * e := by
  have h1 : ∀ b : M, b * e * e = b * e := fun b => by rw [mul_assoc, he]
  simp only [← mul_assoc, he, h1]

theorem valid_conj (Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : Model W0 (p : W0) (SiV X))
    (hA : Md.IsNonemptyWordModel) (j : Fin X.J) (ej : Fin X.J → SourceLatticeEndFamily Md) (ejv : Fin X.J → TargetLatticeEndFamily X Mv)
    (hF : FFm Md Mv (Slj X j) (ej j) (ejv j)) (he : ∀ κ, ej j κ * ej j κ = ej j κ)
    (hev : ∀ j' κ, ejv j j' κ * ejv j j' κ = ejv j j' κ)
    (kk : SourceLatticeEndFamily Md) (kv : TargetLatticeEndFamily X Mv) (hFk : FFm Md Mv (Slj X j) kk kv)
    (htr : ∀ (u : List (LetterTuple X)) κ, ∀ hst : ∀ x ∈ Md.L κ, Md.ModelWordOperator κ u x ∈ Md.L κ,
      LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict hst * kk κ) =
        LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict hst * ej j κ))
    (G H : SourceLatticeEndFamily Md) (Gv Hv : TargetLatticeEndFamily X Mv) (hG : FFm Md Mv (Slj X j) G Gv)
    (hH : FFm Md Mv (Slj X j) H Hv)
    (hHG : ∀ κ, (ej j κ * H κ * ej j κ) * (ej j κ * G κ * ej j κ) = ej j κ) :
    ValidK Md Mv ej ejv j (fun κ => ej j κ * H κ * ej j κ * kk κ * (ej j κ * G κ * ej j κ))
      (fun j' κ => ejv j j' κ * Hv j' κ * ejv j j' κ * kv j' κ * (ejv j j' κ * Gv j' κ * ejv j j' κ)) := by
  refine ⟨?_, fun κ => ?_, fun j' κ => ?_, fun u κ hst => ?_⟩
  · have a1 := family_mul₂ Md Mv _ _ _ _ _ hF hH
    have a2 := family_mul₂ Md Mv _ _ _ _ _ a1 hF
    have a3 := family_mul₂ Md Mv _ _ _ _ _ a2 hFk
    have b1 := family_mul₂ Md Mv _ _ _ _ _ hF hG
    have b2 := family_mul₂ Md Mv _ _ _ _ _ b1 hF
    exact family_mul₂ Md Mv _ _ _ _ _ a3 b2
  · have hr : ∀ b, b * ej j κ * ej j κ = b * ej j κ := fun b => by rw [mul_assoc, he]
    simp only [← mul_assoc, he, hr]
  · have hr : ∀ b, b * ejv j j' κ * ejv j j' κ = b * ejv j j' κ := fun b => by rw [mul_assoc, hev]
    simp only [← mul_assoc, hev, hr]
  · have : Module.Free _ (Md.L κ) := (hA.1 κ).1
    have : Module.Finite _ (Md.L κ) := (hA.1 κ).2.1
    obtain ⟨ue, -, -, hre⟩ := hF κ
    obtain ⟨uG, -, -, hrG⟩ := hG κ
    obtain ⟨uH, -, -, hrH⟩ := hH κ
    set e := ej j κ
    set P := e * H κ * e
    set Q := e * G κ * e
    set T := (Md.ModelWordOperator κ u).restrict hst
    have rP : Rep Md κ P (ue ++ (uH ++ ue)) :=
      rep_mul Md κ (rep_mul Md κ (hre κ le_rfl).1 (hrH κ le_rfl).1) (hre κ le_rfl).1
    have rQ : Rep Md κ Q (ue ++ (uG ++ ue)) :=
      rep_mul Md κ (rep_mul Md κ (hre κ le_rfl).1 (hrG κ le_rfl).1) (hre κ le_rfl).1
    have rT : Rep Md κ T u := fun _ => rfl
    have obj590 := rep_mul Md κ (rep_mul Md κ rQ rT) rP
    have hQTP := rep_ext Md κ obj590 (rep_restrict Md hA κ _)
    have he0 : e * e = e := he κ
    have hPe : P * e = P := by simp only [P, mul_assoc, he0]
    calc LinearMap.trace _ _ (T * (P * kk κ * Q))
        = LinearMap.trace _ _ ((T * P * kk κ) * Q) := by simp only [mul_assoc]
      _ = LinearMap.trace _ _ (Q * (T * P * kk κ)) := LinearMap.trace_mul_comm _ _ _
      _ = LinearMap.trace _ _ ((Q * T * P) * kk κ) := by simp only [mul_assoc]
      _ = LinearMap.trace _ _ ((Q * T * P) * e) := by rw [hQTP]; exact htr _ κ _
      _ = LinearMap.trace _ _ (Q * (T * P)) := by rw [mul_assoc (Q * T), hPe, mul_assoc]
      _ = LinearMap.trace _ _ ((T * P) * Q) := LinearMap.trace_mul_comm _ _ _
      _ = LinearMap.trace _ _ (T * e) := by rw [mul_assoc, hHG κ]

end ConjugateIdempotentValidity
end G
end PadicSections

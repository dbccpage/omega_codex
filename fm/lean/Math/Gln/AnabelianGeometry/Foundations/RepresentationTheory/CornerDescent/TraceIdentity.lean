import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerDescent.WordApproximation
import Gln.AnabelianGeometry.Foundations.Parts.Part02

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)} {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)}
  {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type} [Group G] [Fintype PP]

theorem trivialCharacter_tr {j : Fin X.J} (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ)
    (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)) (iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ)
    (hMd : Md.IsNonemptyWordModel) (hMu : Mu.IsNonemptyWordModel) (hMt : Mt.IsNonemptyWordModel) (hMv : Mv.IsNonemptyWordModel)
    (htr : ∀ κ (u : List (LetterTuple X)), max κ 1 ≤ u.length →
      ∀ (h1 : ∀ x ∈ Md.L κ, Md.ModelWordOperator κ u x ∈ Md.L κ) (h2 : ∀ x ∈ Mu.L κ, Mu.ModelWordOperator κ u x ∈ Mu.L κ),
        LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict h1) =
          LinearMap.trace _ _ ((Mu.ModelWordOperator κ u).restrict h2) -
            ∑ P, Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) ((wordCharacterProduct la P u : (WittRingOfSource X om)ˣ) : WittRingOfSource X om))
    (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (k : D.HH)
    (hk2 : ∀ P, D.laM P (D.ia k) = 1)
    (hk3 : ∀ B : D.Mo, Matrix.trace (D.Ru (B * D.ia k)) = Matrix.trace (D.Ru B)) :
    ∀ (u : List (LetterTuple X)) κ, ∀ hst : ∀ x ∈ Md.L κ, Md.ModelWordOperator κ u x ∈ Md.L κ,
      LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict hst * (D.real (D.ia k)).Bd κ) =
        LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict hst * D.e.Bd κ) := by
  obtain ⟨hJe, hee, -, hcp, -, -, hr1, hrm, hund, hsurj, hHH, -, -, hRu, -, -, hlaM, -, -⟩ := hD
  intro u κ hst
  have hd := hMd.2.1
  have hu := hMu.2.1
  have ht := hMt.2.1
  have hv := hMv.2.1
  have hum : ∀ x ∈ Mu.L κ, Mu.ModelWordOperator κ u x ∈ Mu.L κ := word_operator_apply_mem_lattice Mu hu κ u
  have gen : ∀ (B : JointEndomorphismFamily X om Md Mu Mt Mv G PP) (v : List (LetterTuple X)), AgreesWithWord ch la B v κ →
      max κ 1 ≤ v.length → (∀ P, B.cp P = 1) →
      LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict hst * B.Bd κ) =
        LinearMap.trace _ _ ((Mu.ModelWordOperator κ u).restrict hum * B.Bu κ) -
          ∑ P, Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) ((wordCharacterProduct la P u : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) := by
    intro B v hR hl hc
    have h1 : ∀ x ∈ Md.L κ, Md.ModelWordOperator κ (v ++ u) x ∈ Md.L κ := word_operator_apply_mem_lattice Md hd κ _
    have h2 : ∀ x ∈ Mu.L κ, Mu.ModelWordOperator κ (v ++ u) x ∈ Mu.L κ := word_operator_apply_mem_lattice Mu hu κ _
    have h := htr κ (v ++ u) (by simp only [List.length_append]; omega) h1 h2
    have e1 : (Md.ModelWordOperator κ (v ++ u)).restrict h1 = (Md.ModelWordOperator κ u).restrict hst * B.Bd κ := by
      ext x
      show Md.ModelWordOperator κ (v ++ u) x = Md.ModelWordOperator κ u (B.Bd κ x : Md.A κ)
      rw [(hR.2.2 κ le_rfl).1 x, word_operator_append]; rfl
    have e2 : (Mu.ModelWordOperator κ (v ++ u)).restrict h2 = (Mu.ModelWordOperator κ u).restrict hum * B.Bu κ := by
      ext x
      show Mu.ModelWordOperator κ (v ++ u) x = Mu.ModelWordOperator κ u (B.Bu κ x : Mu.A κ)
      rw [(hR.2.2 κ le_rfl).2.1 x, word_operator_append]; rfl
    have e3 : ∀ P, wordCharacterProduct la P (v ++ u) = wordCharacterProduct la P u := by
      intro P
      rw [word_character_append, ← hR.2.1 P, hc P, one_mul]
    rw [e1, e2] at h
    simp only [e3] at h
    exact h
  obtain ⟨we, hwe0, -, hwe⟩ := hJe κ
  obtain ⟨wk, -, -, hwk⟩ := hHH k κ
  have hKU := (hund (D.ia k)).1
  have hKE : (D.real (D.ia k)).mul D.e = D.real (D.ia k) := by
    conv_lhs => rw [← hKU]
    rw [jointEndomorphismFamily_mul_assoc, hee, hKU]
  have hl : ∀ a : List (LetterTuple X), max κ 1 ≤ ((List.replicate (κ + 1) we).flatten ++ a).length :=
    fun a => le_trans (by omega) (le_length_flatten_replicate_append a we hwe0 (κ + 1))
  rw [gen _ _ (agreesWithWord_pow hwk hwe hKE (κ + 1)) (hl wk) (fun P => by rw [← hlaM, hk2]),
    gen _ _ (agreesWithWord_pow hwe hwe hee (κ + 1)) (hl we) hcp]
  congr 1
  set eB := D.e.Bu κ with heB
  have heeu : eB * eB = eB := congrArg (fun B => B.Bu κ) hee
  have hKu : eB * (D.real (D.ia k)).Bu κ * eB = (D.real (D.ia k)).Bu κ := congrArg (fun B => B.Bu κ) hKU
  have : Module.Free (Wkk X om κ) (Mu.L κ) := (hMu.1 κ).1
  have : Module.Finite (Wkk X om κ) (Mu.L κ) := (hMu.1 κ).2.1
  rw [trace_mul_eq_trace_corner_mul eB _ _ hKu, trace_mul_idempotent_eq_trace_corner eB _ heeu]
  have hJu : IsInJointWordClosure ch la Set.univ D.e := hr1 ▸ (hund 1).2
  obtain ⟨B, hB⟩ := hsurj _ (isInJointWordClosure_mul_mul_of_agreesWithWord (U := WordElement hd hu ht hv ch la u) hJu
    (agreesWithWord_wordElement hd hu ht hv ch la u) (fun _ _ => Set.mem_univ _)) (under_corner_of_idempotent hee)
  have hBu : eB * (Mu.ModelWordOperator κ u).restrict hum * eB = (D.real B).Bu κ := by
    rw [hB]; rfl
  have htrR : ∀ a : D.Mo, LinearMap.trace _ _ ((D.real a).Bu κ) =
      Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) (Matrix.trace (D.Ru a)) := by
    intro a
    have hU : eB * (D.real a).Bu κ * eB = (D.real a).Bu κ := congrArg (fun B => B.Bu κ) (hund a).1
    rw [← hU, trace_corner_eq_trace_toMatrix_cornerMap Mu hMu κ eB _ heeu (D.bu κ), hRu a κ, trace_map_ringHom]
  rw [hBu, htrR B]
  have : (D.real B).Bu κ * (D.real (D.ia k)).Bu κ = (D.real (B * D.ia k)).Bu κ := by
    rw [hrm]; rfl
  rw [this, htrR, hk3]

end

end Hzk
end G
end PadicSections

import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.ContinuousStatement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {W : Type} [CommRing W] {pW : W} {Sg : Type}

theorem foldl_eq_word_operator_mul (M : Model W pW Sg) (κ : ℕ) (u : List Sg) (B : Module.End (PowerQuotientRing W pW κ) (M.A κ)) :
    u.foldl (fun B d => M.T d κ * B) B = M.ModelWordOperator κ u * B := by
  induction u generalizing B with
  | nil => simp [Model.ModelWordOperator]
  | cons d u ih =>
    simp only [List.foldl_cons]
    have h2 : M.ModelWordOperator κ (d :: u) = M.ModelWordOperator κ u * M.T d κ := by
      show List.foldl (fun B d => M.T d κ * B) (M.T d κ * 1) u = _
      rw [ih, mul_one]
    rw [ih, h2, mul_assoc]

theorem word_operator_append (M : Model W pW Sg) (κ : ℕ) (a b : List Sg) :
    M.ModelWordOperator κ (a ++ b) = M.ModelWordOperator κ b * M.ModelWordOperator κ a := by
  rw [Model.ModelWordOperator, List.foldl_append, foldl_eq_word_operator_mul]
  rfl

theorem word_operator_apply_mem_lattice (M : Model W pW Sg) (hT : ∀ d κ, ∀ x ∈ M.L κ, M.T d κ x ∈ M.L κ) (κ : ℕ) :
    ∀ (u : List Sg), ∀ x ∈ M.L κ, M.ModelWordOperator κ u x ∈ M.L κ := by
  intro u
  induction u using List.reverseRecOn with
  | nil => intro x hx; simpa [Model.ModelWordOperator] using hx
  | append_singleton u d ih =>
    intro x hx
    rw [word_operator_append]
    have : M.ModelWordOperator κ [d] = M.T d κ := by simp [Model.ModelWordOperator]
    rw [this]
    exact hT d κ _ (ih x hx)

theorem word_character_append {G : Type} (ch : G → Sg → Wˣ) (g : G) (a b : List Sg) :
    wordCharacterProduct ch g (a ++ b) = wordCharacterProduct ch g a * wordCharacterProduct ch g b := by
  simp [wordCharacterProduct, List.map_append, List.prod_append]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)} {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)}
  {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type}

theorem jointEndomorphismFamily_ext {B C : JointEndomorphismFamily X om Md Mu Mt Mv G PP} (h1 : B.Bd = C.Bd) (h2 : B.Bu = C.Bu)
    (h3 : B.Bt = C.Bt) (h4 : B.TargetEndomorphism = C.TargetEndomorphism) (h5 : B.cg = C.cg) (h6 : B.cp = C.cp) : B = C := by
  cases B; cases C; simp_all

theorem jointEndomorphismFamily_mul_assoc (A B C : JointEndomorphismFamily X om Md Mu Mt Mv G PP) : (A.mul B).mul C = A.mul (B.mul C) :=
  jointEndomorphismFamily_ext (funext fun _ => mul_assoc _ _ _) (funext fun _ => mul_assoc _ _ _)
    (funext fun _ => mul_assoc _ _ _) (funext fun _ => funext fun _ => mul_assoc _ _ _)
    (funext fun _ => mul_assoc _ _ _) (funext fun _ => mul_assoc _ _ _)

def AgreesWithWord (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ)
    (B : JointEndomorphismFamily X om Md Mu Mt Mv G PP) (u : List (LetterTuple X)) (κ₀ : ℕ) : Prop :=
  (∀ g, B.cg g = wordCharacterProduct ch g u) ∧ (∀ P, B.cp P = wordCharacterProduct la P u) ∧ ∀ κ ≤ κ₀,
    (∀ x : Md.L κ, (B.Bd κ x : Md.A κ) = Md.ModelWordOperator κ u x) ∧ (∀ x : Mu.L κ, (B.Bu κ x : Mu.A κ) = Mu.ModelWordOperator κ u x) ∧
    (∀ x : Mt.L κ, (B.Bt κ x : Mt.A κ) = Mt.ModelWordOperator κ u x) ∧
    ∀ j' (x : Mv.L κ), (B.TargetEndomorphism j' κ x : Mv.A κ) = Mv.ModelWordOperator κ (u.map (prj X j')) x

theorem isInJointWordClosure_iff {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ} {Sl : Set (LetterTuple X)}
    {B : JointEndomorphismFamily X om Md Mu Mt Mv G PP} :
    IsInJointWordClosure ch la Sl B ↔ ∀ κ₀, ∃ u, u ≠ [] ∧ (∀ d ∈ u, d ∈ Sl) ∧ AgreesWithWord ch la B u κ₀ := Iff.rfl

theorem agreesWithWord_mul {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
    {B C : JointEndomorphismFamily X om Md Mu Mt Mv G PP} {a b : List (LetterTuple X)} {κ₀ : ℕ}
    (hB : AgreesWithWord ch la B a κ₀) (hC : AgreesWithWord ch la C b κ₀) :
    AgreesWithWord ch la (B.mul C) (b ++ a) κ₀ := by
  obtain ⟨ha1, ha2, ha3⟩ := hB
  obtain ⟨hb1, hb2, hb3⟩ := hC
  refine ⟨fun g => ?_, fun P => ?_, fun κ hκ => ?_⟩
  · show B.cg g * C.cg g = _
    rw [ha1, hb1, word_character_append, mul_comm]
  · show B.cp P * C.cp P = _
    rw [ha2, hb2, word_character_append, mul_comm]
  · obtain ⟨a1, a2, a3, a4⟩ := ha3 κ hκ
    obtain ⟨b1, b2, b3, b4⟩ := hb3 κ hκ
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun j' x => ?_⟩
    · show (B.Bd κ (C.Bd κ x) : Md.A κ) = _
      rw [a1, b1, word_operator_append]; rfl
    · show (B.Bu κ (C.Bu κ x) : Mu.A κ) = _
      rw [a2, b2, word_operator_append]; rfl
    · show (B.Bt κ (C.Bt κ x) : Mt.A κ) = _
      rw [a3, b3, word_operator_append]; rfl
    · show (B.TargetEndomorphism j' κ (C.TargetEndomorphism j' κ x) : Mv.A κ) = _
      rw [a4, b4, List.map_append, word_operator_append]; rfl

def WordElement (hd : ∀ d κ, ∀ x ∈ Md.L κ, Md.T d κ x ∈ Md.L κ) (hu : ∀ d κ, ∀ x ∈ Mu.L κ, Mu.T d κ x ∈ Mu.L κ)
    (ht : ∀ d κ, ∀ x ∈ Mt.L κ, Mt.T d κ x ∈ Mt.L κ) (hv : ∀ d κ, ∀ x ∈ Mv.L κ, Mv.T d κ x ∈ Mv.L κ)
    (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ) (w : List (LetterTuple X)) :
    JointEndomorphismFamily X om Md Mu Mt Mv G PP where
  Bd κ := (Md.ModelWordOperator κ w).restrict (word_operator_apply_mem_lattice Md hd κ w)
  Bu κ := (Mu.ModelWordOperator κ w).restrict (word_operator_apply_mem_lattice Mu hu κ w)
  Bt κ := (Mt.ModelWordOperator κ w).restrict (word_operator_apply_mem_lattice Mt ht κ w)
  TargetEndomorphism j' κ := (Mv.ModelWordOperator κ (w.map (prj X j'))).restrict (word_operator_apply_mem_lattice Mv hv κ _)
  cg g := wordCharacterProduct ch g w
  cp P := wordCharacterProduct la P w

theorem agreesWithWord_wordElement (hd : ∀ d κ, ∀ x ∈ Md.L κ, Md.T d κ x ∈ Md.L κ)
    (hu : ∀ d κ, ∀ x ∈ Mu.L κ, Mu.T d κ x ∈ Mu.L κ)
    (ht : ∀ d κ, ∀ x ∈ Mt.L κ, Mt.T d κ x ∈ Mt.L κ) (hv : ∀ d κ, ∀ x ∈ Mv.L κ, Mv.T d κ x ∈ Mv.L κ)
    (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ) (w : List (LetterTuple X)) (κ₀ : ℕ) :
    AgreesWithWord ch la (WordElement hd hu ht hv ch la w) w κ₀ :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩

theorem agreesWithWord_pow {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
    {B E : JointEndomorphismFamily X om Md Mu Mt Mv G PP} {a b : List (LetterTuple X)} {κ₀ : ℕ}
    (hB : AgreesWithWord ch la B a κ₀) (hE : AgreesWithWord ch la E b κ₀) (hBE : B.mul E = B) :
    ∀ n, AgreesWithWord ch la B ((List.replicate n b).flatten ++ a) κ₀ := by
  intro n
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    have h := agreesWithWord_mul ih hE
    rw [hBE] at h
    simpa [List.replicate_succ, List.flatten_cons, List.append_assoc] using h

theorem le_length_flatten_replicate_append (a b : List (LetterTuple X)) (hb : b ≠ []) (n : ℕ) :
    n ≤ ((List.replicate n b).flatten ++ a).length := by
  have h1 : 1 ≤ b.length := List.length_pos_iff.mpr hb
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul]
  nlinarith

theorem isInJointWordClosure_mul_mul_of_agreesWithWord {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ} {Sl : Set (LetterTuple X)}
    {E U : JointEndomorphismFamily X om Md Mu Mt Mv G PP} {w : List (LetterTuple X)} (hE : IsInJointWordClosure ch la Sl E)
    (hU : ∀ κ₀, AgreesWithWord ch la U w κ₀) (hw : ∀ d ∈ w, d ∈ Sl) :
    IsInJointWordClosure ch la Sl ((E.mul U).mul E) := by
  intro κ₀
  obtain ⟨we, hne, hs, hr⟩ := hE κ₀
  refine ⟨we ++ (w ++ we), by simp [hne], ?_, agreesWithWord_mul (agreesWithWord_mul hr (hU κ₀)) hr⟩
  intro d hd
  simp only [List.mem_append] at hd
  rcases hd with hd | hd | hd
  · exact hs d hd
  · exact hw d hd
  · exact hs d hd

theorem under_corner_of_idempotent {E U : JointEndomorphismFamily X om Md Mu Mt Mv G PP} (hEE : E.mul E = E) :
    E.Under ((E.mul U).mul E) := by
  unfold JointEndomorphismFamily.Under
  simp only [jointEndomorphismFamily_mul_assoc]
  rw [hEE, ← jointEndomorphismFamily_mul_assoc E E, hEE]

end

end Hzk
end G
end PadicSections

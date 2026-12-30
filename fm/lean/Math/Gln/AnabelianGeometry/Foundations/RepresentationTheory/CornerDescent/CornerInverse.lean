import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerDescent.WordApproximation

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem corner_inverse_unique {M : Type} [Monoid M] {e H H' Xa Xb : M} (hee : e * e = e) (hH : e * H * e = H)
    (hH' : e * H' * e = H') (h1 : H * Xa = e) (h2 : Xb * H' = e) (hX : Xa = Xb) : H = H' := by
  have hHe : H * e = H := by rw [← hH, mul_assoc, hee]
  have heH : e * H' = H' := by rw [← hH', ← mul_assoc, ← mul_assoc, hee]
  rw [← hHe, ← h2, ← hX, ← mul_assoc, h1, heH]

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)} {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)}
  {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type}

theorem cornerInverse_inv (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ) (Sl : Set (LetterTuple X))
    (hd : ∀ d κ, ∀ x ∈ Md.L κ, Md.T d κ x ∈ Md.L κ) (hu : ∀ d κ, ∀ x ∈ Mu.L κ, Mu.T d κ x ∈ Mu.L κ)
    (ht : ∀ d κ, ∀ x ∈ Mt.L κ, Mt.T d κ x ∈ Mt.L κ) (hv : ∀ d κ, ∀ x ∈ Mv.L κ, Mv.T d κ x ∈ Mv.L κ)
    (Mo : Type) [Monoid Mo] (HH : Type) [Group HH] (ia : HH →* Mo)
    (real : Mo → JointEndomorphismFamily X om Md Mu Mt Mv G PP) (e : JointEndomorphismFamily X om Md Mu Mt Mv G PP)
    (hJe : IsInJointWordClosure ch la Sl e) (hee : e.mul e = e) (hr1 : real 1 = e)
    (hrm : ∀ a b, real (a * b) = (real a).mul (real b)) (hund : ∀ a, e.Under (real a))
    (hHH : ∀ h, IsInJointWordClosure ch la Sl (real (ia h)))
    (hHs : ∀ B, IsInJointWordClosure ch la Sl B → e.Under B → ∃ h, real (ia h) = B)
    (g : ∀ κ, Md.L κ →ₗ[Wkk X om κ] Md.L κ) (gv : Fin X.J → ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ)
    (hg : FFm Md Mv Sl g gv) :
    ∃ h hv, FFm Md Mv Sl h hv ∧ ∀ κ, (e.Bd κ * h κ * e.Bd κ) * (e.Bd κ * g κ * e.Bd κ) = e.Bd κ ∧
      ∀ j', (e.TargetEndomorphism j' κ * hv j' κ * e.TargetEndomorphism j' κ) * (e.TargetEndomorphism j' κ * gv j' κ * e.TargetEndomorphism j' κ) = e.TargetEndomorphism j' κ := by
  classical
  let Xw : List (LetterTuple X) → JointEndomorphismFamily X om Md Mu Mt Mv G PP :=
    fun w => (e.mul (WordElement hd hu ht hv ch la w)).mul e
  have key : ∀ w : List (LetterTuple X), (∀ d ∈ w, d ∈ Sl) → ∃ H : JointEndomorphismFamily X om Md Mu Mt Mv G PP,
      IsInJointWordClosure ch la Sl H ∧ e.Under H ∧ H.mul (Xw w) = e ∧ (Xw w).mul H = e := by
    intro w hw
    obtain ⟨h0, h0e⟩ := hHs (Xw w) (isInJointWordClosure_mul_mul_of_agreesWithWord hJe (agreesWithWord_wordElement hd hu ht hv ch la w) hw)
      (under_corner_of_idempotent hee)
    refine ⟨real (ia h0⁻¹), hHH _, hund _, ?_, ?_⟩
    · rw [← h0e, ← hrm, ← map_mul, inv_mul_cancel, map_one, hr1]
    · rw [← h0e, ← hrm, ← map_mul, mul_inv_cancel, map_one, hr1]
  let u : ℕ → List (LetterTuple X) := fun κ => Classical.choose (hg κ)
  have hus : ∀ κ, u κ ≠ [] ∧ (∀ d ∈ u κ, d ∈ Sl) ∧ ∀ κ' ≤ κ,
      (∀ x : Md.L κ', (g κ' x : Md.A κ') = Md.ModelWordOperator κ' (u κ) x) ∧
      ∀ j (x : Mv.L κ'), (gv j κ' x : Mv.A κ') = Mv.ModelWordOperator κ' ((u κ).map (prj X j)) x :=
    fun κ => Classical.choose_spec (hg κ)
  let Hk : ℕ → JointEndomorphismFamily X om Md Mu Mt Mv G PP := fun κ => Classical.choose (key (u κ) (hus κ).2.1)
  have hHk : ∀ κ, IsInJointWordClosure ch la Sl (Hk κ) ∧ e.Under (Hk κ) ∧ (Hk κ).mul (Xw (u κ)) = e ∧
      (Xw (u κ)).mul (Hk κ) = e := fun κ => Classical.choose_spec (key (u κ) (hus κ).2.1)
  have hUd : ∀ κ κ₀, κ ≤ κ₀ → (Xw (u κ₀)).Bd κ = e.Bd κ * g κ * e.Bd κ := by
    intro κ κ₀ hκ
    show e.Bd κ * (Md.ModelWordOperator κ (u κ₀)).restrict (word_operator_apply_mem_lattice Md hd κ (u κ₀)) * e.Bd κ = _
    congr 2
    ext x
    simp only [LinearMap.coe_restrict_apply]
    exact ((hus κ₀).2.2 κ hκ).1 x |>.symm
  have hUv : ∀ κ κ₀, κ ≤ κ₀ → ∀ j', (Xw (u κ₀)).TargetEndomorphism j' κ = e.TargetEndomorphism j' κ * gv j' κ * e.TargetEndomorphism j' κ := by
    intro κ κ₀ hκ j'
    show e.TargetEndomorphism j' κ * (Mv.ModelWordOperator κ ((u κ₀).map (prj X j'))).restrict (word_operator_apply_mem_lattice Mv hv κ _) * e.TargetEndomorphism j' κ = _
    congr 2
    ext x
    simp only [LinearMap.coe_restrict_apply]
    exact ((hus κ₀).2.2 κ hκ).2 j' x |>.symm
  have heed : ∀ κ, e.Bd κ * e.Bd κ = e.Bd κ := fun κ => congrArg (fun B => B.Bd κ) hee
  have heev : ∀ κ j', e.TargetEndomorphism j' κ * e.TargetEndomorphism j' κ = e.TargetEndomorphism j' κ := fun κ j' => congrArg (fun B => B.TargetEndomorphism j' κ) hee
  have hHd : ∀ κ₁ κ, e.Bd κ * (Hk κ₁).Bd κ * e.Bd κ = (Hk κ₁).Bd κ :=
    fun κ₁ κ => congrArg (fun B => B.Bd κ) (hHk κ₁).2.1
  have hHv : ∀ κ₁ κ j', e.TargetEndomorphism j' κ * (Hk κ₁).TargetEndomorphism j' κ * e.TargetEndomorphism j' κ = (Hk κ₁).TargetEndomorphism j' κ :=
    fun κ₁ κ j' => congrArg (fun B => B.TargetEndomorphism j' κ) (hHk κ₁).2.1
  have hagd : ∀ κ κ₀, κ ≤ κ₀ → (Hk κ).Bd κ = (Hk κ₀).Bd κ := fun κ κ₀ hκ =>
    corner_inverse_unique (heed κ) (hHd κ κ) (hHd κ₀ κ) (congrArg (fun B => B.Bd κ) (hHk κ).2.2.1)
      (congrArg (fun B => B.Bd κ) (hHk κ₀).2.2.2) (by rw [hUd κ κ le_rfl, hUd κ κ₀ hκ])
  have hagv : ∀ κ κ₀, κ ≤ κ₀ → ∀ j', (Hk κ).TargetEndomorphism j' κ = (Hk κ₀).TargetEndomorphism j' κ := fun κ κ₀ hκ j' =>
    corner_inverse_unique (heev κ j') (hHv κ κ j') (hHv κ₀ κ j') (congrArg (fun B => B.TargetEndomorphism j' κ) (hHk κ).2.2.1)
      (congrArg (fun B => B.TargetEndomorphism j' κ) (hHk κ₀).2.2.2) (by rw [hUv κ κ le_rfl, hUv κ κ₀ hκ])
  refine ⟨fun κ => (Hk κ).Bd κ, fun j' κ => (Hk κ).TargetEndomorphism j' κ, ?_, fun κ => ⟨?_, fun j' => ?_⟩⟩
  · intro κ₀
    obtain ⟨v, hne, hs, hrep⟩ := (hHk κ₀).1 κ₀
    refine ⟨v, hne, hs, fun κ hκ => ⟨fun x => ?_, fun j' x => ?_⟩⟩
    · show ((Hk κ).Bd κ x : Md.A κ) = _
      rw [hagd κ κ₀ hκ]
      exact (hrep.2.2 κ hκ).1 x
    · show ((Hk κ).TargetEndomorphism j' κ x : Mv.A κ) = _
      rw [hagv κ κ₀ hκ j']
      exact (hrep.2.2 κ hκ).2.2.2 j' x
  · show (e.Bd κ * (Hk κ).Bd κ * e.Bd κ) * (e.Bd κ * g κ * e.Bd κ) = e.Bd κ
    rw [hHd, ← hUd κ κ le_rfl]
    exact congrArg (fun B => B.Bd κ) (hHk κ).2.2.1
  · show (e.TargetEndomorphism j' κ * (Hk κ).TargetEndomorphism j' κ * e.TargetEndomorphism j' κ) * (e.TargetEndomorphism j' κ * gv j' κ * e.TargetEndomorphism j' κ) = e.TargetEndomorphism j' κ
    rw [hHv, ← hUv κ κ le_rfl]
    exact congrArg (fun B => B.TargetEndomorphism j' κ) (hHk κ).2.2.1

end

end Hzk
end G
end PadicSections

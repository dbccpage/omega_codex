import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FiniteLevel

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem act_eq_self_of_isFrobeniusAt {g : GK K} {u : ValuationSubring (Cl K)} {n : ℕ} (hF : Fr p g u n) :
    act g u = u := by
  ext a
  show g.symm a ∈ u ↔ a ∈ u
  have := hF.2.1 (g.symm a)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem rootsField_smul_mem (b : ℕ) (g : GK K) {z : D.Om} (hz : z ∈ rootsField D.Om l b) :
    g • z ∈ rootsField D.Om l b := by
  have hle : rootsField D.Om l b ≤
      (rootsField D.Om l b).comap (MulSemiringAction.toRingHom (GK K) D.Om g) := by
    rw [rootsField, Subfield.closure_le]
    intro r hr
    simp only [Set.mem_setOf_eq] at hr
    show g • r ∈ Subfield.closure _
    apply Subfield.subset_closure
    show (g • r) ^ (l ^ b) = 1
    rw [← smul_pow', hr, smul_one]
  exact hle hz

theorem frobenius_fixes_ev_of_smul_eq {i : ℕ} {u : ValuationSubring (Cl K)} (G : EvaluationClauseAt p D i u) {ph : GK K}
    {n : ℕ} (hF : Fr p ph u n) {x : D.Om} (hx : x ∈ D.R i) (hfx : ph • x = x) :
    ph (D.ev i u x) = D.ev i u x := by
  have := G.2.2.2.2 ph x hx
  rw [act_eq_self_of_isFrobeniusAt hF, hfx] at this
  exact this.symm

theorem frobenius_fixes_compositum (hO : OmAx l D) {i : ℕ} {u : ValuationSubring (Cl K)} (G : EvaluationClauseAt p D i u)
    {m b : ℕ} (hFb : ∀ z ∈ rootsField D.Om l b, z ∈ D.R i) {ph : GK K} (hph : ph ∈ GLa l D m b)
    {n : ℕ} (hF : Fr p ph u n) : ∀ x ∈ LevelCompositumField l D m b, ph • x = x := by
  have hfix : ∀ y ∈ D.Km m ⊔ adjRoots (K := K) l b, ph y = y :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hph
  have hKm : ph ∈ (D.Km m).fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun y hy => hfix y (le_sup_left (a := D.Km m) hy)
  have h1 : D.Omm m ≤ FixedBy.subfield D.Om ph := fun x hx => hO.2.2.2.2.2.2.2.2.1 m ph hKm x hx
  have h2 : rootsField D.Om l b ≤ FixedBy.subfield D.Om ph := by
    rw [rootsField, Subfield.closure_le]
    intro r hr
    have hr' : r ∈ rootsField D.Om l b := Subfield.subset_closure hr
    simp only [Set.mem_setOf_eq] at hr
    show ph • r = r
    have hs := rootsField_smul_mem (D := D) b ph hr'
    apply evaluationClauseAt_ev_injOn G _ hFb hs hr'
    have e1 := G.2.2.2.2 ph r (hFb r hr')
    rw [act_eq_self_of_isFrobeniusAt hF] at e1
    rw [e1]
    apply hfix
    apply le_sup_right (a := D.Km m)
    apply IntermediateField.subset_adjoin
    show D.ev i u r ^ (l ^ b) = 1
    rw [← evaluationClauseAt_ev_pow G (hFb r hr'), hr, G.1]
  intro x hx
  exact (sup_le h1 h2 : LevelCompositumField l D m b ≤ _) hx

theorem ev_pow_eq_self_of_frobenius_smul_eq [Fact p.Prime] [CharP (Cl K) p] {i : ℕ} {u : ValuationSubring (Cl K)}
    (G : EvaluationClauseAt p D i u) {ph : GK K} {n : ℕ} (hF : Fr p ph u n) {x : D.Om} (hx : x ∈ D.R i)
    (hfx : ph • x = x) : D.ev i u x ^ (p ^ n) = D.ev i u x := by
  rw [← frobenius_eq_pow_on_kSet p hF (G.2.2.1 x hx), frobenius_fixes_ev_of_smul_eq G hF hx hfx]

end HE
end G
end PadicSections

import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.PushForward
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.LiftingIteration

theorem full_mem {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) {ι : Type} {φ : ι → G} (h : S.Full φ) (i : ι) :
    φ i ∈ Gal (kF S.δ S.F) ∧ φ i S.s ≠ S.s := by
  obtain ⟨g, ⟨_, hgW, hgs⟩, ⟨hk', _, _⟩, _⟩ := h.1 i
  have e : φ i = g * (g⁻¹ * φ i) := by rw [mul_inv_cancel_left]
  have h1 : g ∈ Gal (kF S.δ S.F) := gal_anti (S.mod.w.k.trans le_sup_left) hgW
  have h2 : g⁻¹ * φ i ∈ Gal (kF S.δ S.F) := gal_anti (sup_le_sup_left (IntermediateField.adjoin.mono ℚ _ _
    (by simp)) _) hk'
  refine ⟨?_, ?_⟩
  · rw [e]; exact mul_mem h1 h2
  · rw [e, AlgEquiv.mul_apply, gal_fix hk' (SetLike.le_def.1 le_sup_right
      (IntermediateField.subset_adjoin ℚ _ (by simp)))]
    exact hgs

theorem base (hP : ProjFacts) {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) {n : ℕ} {ι : Type} (Q : FrobeniusTameData ι)
    (hQ : Q.Ok p n S.F) (hfull : S.Full Q.φ) (𝔟 : Ideal S.B.R) :
    ∃ ρ : Rep p (S.B.R ⧸ (𝔟 ⊔ pa p (S.m + 2 * S.ν) S.𝔞)),
      S.IsTameProjectorLift Q _ ρ ∧ Agree (Gal S.F) _ _ (𝔟 ⊔ pa p S.m S.𝔞) ρ S.r' := by
  set J : Ideal S.B.R := 𝔟 ⊔ pa p (S.m + 2 * S.ν) S.𝔞 with hJdef
  have hJ : pa p (2 * S.ν + 1 + 2 * S.ν) S.𝔞 ≤ J := le_sup_right
  set f := Ideal.Quotient.factor hJ
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective hJ
  refine ⟨push f S.r', ⟨lift_push S.lift f hf, unr_push S.unr f fun P h => Or.inl h, ?_, fun i => ?_⟩, ?_⟩
  · have := std_push S.std f
    rwa [Ideal.Quotient.factor_comp_mk] at this
  · have he : ∃ e, IsProj (push f S.r' (Q.φ i)) e := by
      rcases subsingleton_or_nontrivial (S.B.R ⧸ J) with hs | hs
      · exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _, fun a b => by
          rw [Subsingleton.elim (_ - _) (0 : S.B.R ⧸ J)]; exact zero_mem _⟩
      · have hB : IsCompleteNoetherianLocal₅ p S.B.R := completeLocal_of_surjective_target S.B.complete _ Ideal.Quotient.mk_surjective S.mod.ringComplete
        obtain ⟨h1, h2⟩ := full_mem S hfull i
        obtain ⟨e, -, he, -⟩ := (hP p S.δ S.s S.F _ _ S.mod.p7 S.mod.ok
          (completeLocal_of_surjective hB (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective) (lift_push S.lift f hf)).1 _ h1 h2
        exact ⟨e, he⟩
    obtain ⟨e, he⟩ := he
    refine ⟨1, by simp, e, he, ?_⟩
    have hτ := (S.unr (Q.P i) (hQ.max i).1 (hQ.max i).2 _ (hQ.tame i).1).1
    simp [push, hτ]
  · exact agree_factor hJ (sup_le_sup_left (pa_le_pa_of_le p _ (Nat.le_add_right _ _)) _) S.r'

end ArtinGaloisProofs.LiftingIteration

theorem ArtinGalois.DeformationLinkStatements.n_b73_holds : ArtinGalois.DeformationLinkStatements.N_b73 := by
  intro hP hStep p _ S n ι _ Q 𝔟 hn hQ hfull hb hfin hfree
  suffices h : ∀ i, S.m + 2 * S.ν ≤ i → i ≤ n → ∃ ρ : Rep p (S.B.R ⧸ (𝔟 ⊔ pa p i S.𝔞)),
      S.IsTameProjectorLift Q _ ρ ∧ Agree (Gal S.F) _ _ (𝔟 ⊔ pa p S.m S.𝔞) ρ S.r' from h n hn le_rfl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => ArtinGaloisProofs.LiftingIteration.base hP S Q hQ hfull 𝔟
  | succ i hi ih =>
    intro hin
    obtain ⟨ρ, hρ, ha⟩ := ih (Nat.le_of_succ_le hin)
    obtain ⟨ρ', hρ', ha'⟩ := hStep p S n i ι Q 𝔟 ρ hi hin hQ hfull hb hfin hfree hρ ha
    exact ⟨ρ', hρ', ArtinGaloisProofs.LiftingIteration.agree_trans ha' ha
      (sup_le_sup_left (ArtinGaloisProofs.LiftingIteration.pa_le_pa_of_le p _ (by omega)) _)⟩

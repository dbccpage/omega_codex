import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.ProperIdealCase
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements ArtinGaloisProofs.LiftingIterationStep
noncomputable section

namespace ArtinGaloisProofs.LiftingIterationStep

theorem top_case {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) {i : ℕ} {ι : Type} (Q : FrobeniusTameData ι)
    (ρ : Rep p (S.B.R ⧸ ((⊤ : Ideal S.B.R) ⊔ pa p i S.𝔞))) (htq : S.IsTameProjectorLift Q _ ρ) :
    ∃ ρ' : Rep p (S.B.R ⧸ ((⊤ : Ideal S.B.R) ⊔ pa p (i + 1) S.𝔞)), S.IsTameProjectorLift Q _ ρ' ∧
      Agree (Gal S.F) _ _ ((⊤ : Ideal S.B.R) ⊔ pa p (i - 2 * S.ν) S.𝔞) ρ' ρ := by
  have hs : Subsingleton (S.B.R ⧸ ((⊤ : Ideal S.B.R) ⊔ pa p (i + 1) S.𝔞)) :=
    Ideal.Quotient.subsingleton_iff.2 (top_sup_eq _)
  have hz : ∀ (I : Ideal (S.B.R ⧸ ((⊤ : Ideal S.B.R) ⊔ pa p (i + 1) S.𝔞))) x, x ∈ I := fun I x =>
    Subsingleton.elim x 0 ▸ I.zero_mem
  refine ⟨fun _ => 1, ⟨⟨fun _ _ _ _ => Subsingleton.elim _ _, fun N => ⟨Set.univ, Filter.univ_mem,
    fun _ _ _ _ _ => hz _ _⟩, fun _ _ _ _ => hz _ _⟩, fun P hP hS g hg => ⟨rfl, (htq.unr P hP hS g hg).2⟩,
    fun _ _ _ _ => ⟨1, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ => ⟨1, by simp, 0, ⟨by simp, Commute.zero_left _, fun _ _ => hz _ _⟩, Subsingleton.elim _ _⟩⟩, ?_⟩
  intro g hg a b x x' _ _
  exact Ideal.mem_sup_left Submodule.mem_top

end ArtinGaloisProofs.LiftingIterationStep

namespace ArtinGalois.DeformationLinkStatements

theorem iterationStepImplication_holds : IterationStepImplication := by
  intro hPF hB72 hOE hOK hDC hLQ p _ S n i ι _ Q 𝔟 ρ hi hin hQ hf hb hfin hfree htq hag
  have hm : S.m = 2 * S.ν + 1 := rfl
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * S.ν := ⟨i - 2 * S.ν, by omega⟩
  have hj : S.m ≤ j := by omega
  by_cases h𝔟 : 𝔟 = ⊤
  · subst h𝔟
    exact ArtinGaloisProofs.LiftingIterationStep.top_case S Q ρ htq
  obtain ⟨ρ'', h1, h2⟩ := ArtinGaloisProofs.LiftingIterationStep.main_ne S 𝔟 h𝔟 hj hin hQ hf hfin hfree ρ htq hag hPF hB72 hOE
    hOK hDC hLQ
  refine ⟨ρ'', h1, ?_⟩
  rw [Nat.add_sub_cancel]
  exact (agree_iff (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m)) (filtrationIdeal_antitone S 𝔟 (show j ≤ j + 2 * S.ν by omega))
    ρ'' ρ).2 h2

end ArtinGalois.DeformationLinkStatements

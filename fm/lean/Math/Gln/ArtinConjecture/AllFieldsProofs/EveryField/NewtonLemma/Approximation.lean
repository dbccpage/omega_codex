import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.ObstructionAnnihilation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.NewtonStep
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonIteration.Iteration
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem lemma4 {D : Setting p} (A : D.Cls) (hN : ¬ p ∣ n + 1) {R : Type} [CommRing R] [CA.IsCNL R]
    [Finite (IsLocalRing.ResidueField R)] (hp : ¬ IsUnit (p : R)) {u : R} (hu : ¬ IsUnit u) {𝔟 I₀ : Ideal R} (h₀ : I₀ ≤ 𝔟)
    (inj : ∀ b ∈ 𝔟, u * b ∈ I₀ → b ∈ I₀) (S : A.Level) {P : Sol D.K n R}
    (hP : IsSolMod S.1 (Ideal.span {u ^ 7} * 𝔟 ⊔ I₀) P) {δ : D.K.G → R} (hδm : ∀ g h, δ (g * h) = δ g * δ h)
    (hδ : ∀ g, (P.x g).det = δ g)
    (hδu : ∀ g ∈ inertiaOff D.K.G S.1.set, δ g - 1 ∈ I₀) (hδc : ∀ (v : WildPrime D.K) (g : Dec v.1), (P.c v g).det - δ g ∈ I₀) (hΓ : ∀ m : Mat n R, u • m ∈ Submodule.span R (P.x '' {g | (g : 𝔾 p) ∈ D.Γ})) :
    ∃ T : A.Level, S ≤ T ∧ ∃ P' : Sol D.K n R, IsSolMod T.1 I₀ P' ∧ (∀ g, (P'.x g).det = δ g) ∧
      SolCong (Ideal.span {u ^ 4} * 𝔟 ⊔ I₀) P' P := by
  obtain ⟨T, hST, solv⟩ := exists_level A hN hp hu h₀ inj S hP hΓ
  have hs : S.1.set ⊆ T.1.set := hST
  have hP' : IsSolMod T.1 (Ideal.span {u ^ 7} * 𝔟 ⊔ I₀) P :=
    ArtinAllFieldsProofs.AdicLimitsAndRoots.isSolMod_mono hs (fun v hv => T.1.mem_primes.2 (hs (S.1.mem_primes.1 hv))) le_rfl hP
  exact ⟨T, hST, ArtinAllFieldsProofs.AdicLimitsAndRoots.exists_of_step hp hN hu hP' hδ fun m Q hm hQ hQd hQP =>
    step hN hp hu h₀ inj hST hP solv hδm
      (fun g ⟨w, hw, hg⟩ => hδu g ⟨w, fun h => hw (hs h), hg⟩) hδc hm hQ hQd hQP⟩

end ArtinAllFieldsProofs.NewtonLifting

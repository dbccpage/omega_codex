import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.EndomorphismObstruction
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.ObstructionAnnihilation
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.UniformPrimes
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLevel.FiniteLevel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_level {D : Setting p} (A : D.Cls) (hN : ¬ p ∣ n + 1) {R : Type} [CommRing R] [CA.IsCNL R]
    [Finite (IsLocalRing.ResidueField R)] (hp : ¬ IsUnit (p : R)) {u : R} (hu : ¬ IsUnit u) {𝔟 I₀ : Ideal R} (h₀ : I₀ ≤ 𝔟)
    (inj : ∀ b ∈ 𝔟, u * b ∈ I₀ → b ∈ I₀) (S : A.Level) {P : Sol D.K n R}
    (hP : IsSolMod S.1 (Ideal.span {u ^ 7} * 𝔟 ⊔ I₀) P)
    (hΓ : ∀ m : Mat n R, u • m ∈ Submodule.span R (P.x '' {g | (g : 𝔾 p) ∈ D.Γ})) :
    ∃ T : A.Level, S ≤ T ∧ KillsObstructionsModIdeal S.1 T.1 𝔟 (Ideal.span {u ^ 4} * 𝔟 ⊔ I₀) P.x (u ^ 3) := by
  have hρ := isAdm_of hP
  obtain ⟨T, hST, fresh, uni⟩ := uniform_primes A hp hN S hρ hP.cont hP.unr
  refine ⟨T, hST, fun f uu e o => ?_⟩
  have hJ : Ideal.span {u ^ 4} * 𝔟 ⊔ I₀ ≤ 𝔟 := sup_le Ideal.mul_le_right h₀
  have hI : Ideal.span {u ^ 7} * 𝔟 ⊔ I₀ ≤ Ideal.span {u ^ 4} * 𝔟 ⊔ I₀ :=
    sup_le_sup_right (Ideal.mul_mono_left (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow u (by norm_num)))) _
  exact killed_of_good hJ (fun N => kill_N hN hp hρ hI hJ hP.cont hP.unr hST fresh hΓ uni N o)
    (finite_good hp hST hρ hI hP.cont hP.unr)

end ArtinAllFieldsProofs.NewtonLifting

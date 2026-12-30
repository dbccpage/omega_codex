import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.FoxExpansion
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.DensityStep
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

def FoxCalculusForcing.Valid {D : Setting p} (A : D.Cls) (𝔟 J : Ideal R) (S : A.Level) {I₁ : Ideal R} {ρ : D.K.G → Mat n R}
    (hρ : IsAdm I₁ 𝔟 J ρ) (k : ℕ) (gen : Fin k → D.K.G) (N : ℕ) (g : D.K.G) (Λ : Mat n R →ₗ[R] (Fin k → Mat n R)) :
    Prop :=
  (∀ x, red (lvl J N) x ∈ slB n 𝔟 (lvl J N) → ∀ c, red (lvl J N) (Λ x c) ∈ slB n 𝔟 (lvl J N)) ∧
  ∀ (a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))),
    Dual.IsDual (adB hρ N) ρ' AddMonoidHom.eval → ∀ y ∈ Dual.Z1S ρ' S.1.set,
    ∀ x (hx : red (lvl J N) x ∈ slB n 𝔟 (lvl J N)) (hc : ∀ c, red (lvl J N) (Λ x c) ∈ slB n 𝔟 (lvl J N)),
      y g ⟨red (lvl J N) x, hx⟩ = ∑ c, y (gen c) ⟨red (lvl J N) (Λ x c), hc c⟩

theorem FoxCalculusForcing.gen {D : Setting p} (A : D.Cls) [CA.IsCNL R]
    [Finite (IsLocalRing.ResidueField R)] (hp : ¬ IsUnit (p : R)) {I₁ 𝔟 J : Ideal R} (S : A.Level)
    {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (cont : IsCont R ρ)
    (unr : ∀ g ∈ inertiaOff D.K.G S.1.set, MatrixCongruent I₁ (ρ g) 1) :
    ∃ (k : ℕ) (gen : Fin k → D.K.G), ∀ (N : ℕ) (g : D.K.G),
      ∃ Λ : Mat n R →ₗ[R] (Fin k → Mat n R), ∀ M ≤ N, FoxCalculusForcing.Valid A 𝔟 J S hρ k gen M g Λ := by
  obtain ⟨k, gen, hd⟩ := GenB.dense A hp S hρ cont unr
  refine ⟨k, gen, fun N g => ?_⟩
  obtain ⟨w, hw, heq⟩ := hd N g
  obtain ⟨Λ, hΛ⟩ := GenB.fox_expansion A hp S hρ k gen N w hw
  refine ⟨Λ, fun M hM => ⟨(hΛ M hM).1, fun a ρ' hD y hy x hx hc => ?_⟩⟩
  rw [heq M hM a ρ' hD y hy]
  exact (hΛ M hM).2 a ρ' hD y hy x hx hc

end ArtinAllFieldsProofs.UniformLevel

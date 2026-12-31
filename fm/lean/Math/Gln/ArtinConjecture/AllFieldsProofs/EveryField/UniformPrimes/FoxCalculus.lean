import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.FoxCalculusFiniteLevels
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.KonigLimit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

theorem FoxCalculusForcing.valid_congr {D : Setting p} (A : D.Cls) {𝔟 J : Ideal R} (S : A.Level) {I₁ : Ideal R}
    {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) {k : ℕ} (gen : Fin k → D.K.G) (g : D.K.G) (M : ℕ)
    (Λ Λ' : Mat n R →ₗ[R] (Fin k → Mat n R)) (h : ∀ x c i j, Λ x c i j - Λ' x c i j ∈ lvl J M) :
    FoxCalculusForcing.Valid A 𝔟 J S hρ k gen M g Λ → FoxCalculusForcing.Valid A 𝔟 J S hρ k gen M g Λ' := by
  have e : ∀ x c, red (lvl J M) (Λ x c) = red (lvl J M) (Λ' x c) := fun x c => by
    ext i j; simp only [red, Matrix.map_apply]; exact Ideal.Quotient.eq.2 (h x c i j)
  rintro ⟨h1, h2⟩
  refine ⟨fun x hx c => e x c ▸ h1 x hx c, fun a ρ' hd y hy x hx hc => ?_⟩
  rw [h2 a ρ' hd y hy x hx (fun c => (e x c).symm ▸ hc c)]
  exact Finset.sum_congr rfl fun c _ => congrArg (y (gen c)) (Subtype.ext (e x c))

theorem FoxCalculusForcing.exists_fox_coordinates {D : Setting p} (A : D.Cls) [CA.IsCNL R]
    [Finite (IsLocalRing.ResidueField R)] (hp : ¬ IsUnit (p : R)) {I₁ 𝔟 J : Ideal R} (S : A.Level)
    {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (cont : IsCont R ρ)
    (unr : ∀ g ∈ inertiaOff D.K.G S.1.set, MatrixCongruent I₁ (ρ g) 1) :
    ∃ (k : ℕ) (Λ : D.K.G → (Mat n R →ₗ[R] (Fin k → Mat n R)))
      (hΛ : ∀ (N : ℕ) (g : D.K.G) (x : Mat n R), red (lvl J N) x ∈ slB n 𝔟 (lvl J N) →
        ∀ c, red (lvl J N) (Λ g x c) ∈ slB n 𝔟 (lvl J N)),
      ∀ (N a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))),
        Dual.IsDual (adB hρ N) ρ' AddMonoidHom.eval → ∀ y ∈ Dual.Z1S ρ' S.1.set,
        ∃ Y : Fin k → (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a)),
          ∀ (g : D.K.G) (x : Mat n R) (hx : red (lvl J N) x ∈ slB n 𝔟 (lvl J N)),
            y g ⟨red (lvl J N) x, hx⟩ = ∑ c, Y c ⟨red (lvl J N) (Λ g x c), hΛ N g x hx c⟩ := by
  obtain ⟨k, gen, hg⟩ := FoxCalculusForcing.gen A hp S hρ cont unr
  have hall : ∀ g, ∃ Λ, ∀ M, FoxCalculusForcing.Valid A 𝔟 J S hρ k gen M g Λ := fun g =>
    FoxCalculusForcing.konig J (fun M Λ => FoxCalculusForcing.Valid A 𝔟 J S hρ k gen M g Λ) (FoxCalculusForcing.valid_congr A S hρ gen g) (fun N => hg N g)
  choose Λ hΛ using hall
  exact ⟨k, Λ, fun N g x hx c => (hΛ g N).1 x hx c, fun N a ρ' hd y hy =>
    ⟨fun c => y (gen c), fun g x hx => (hΛ g N).2 a ρ' hd y hy x hx _⟩⟩

end ArtinAllFieldsProofs.UniformLevel

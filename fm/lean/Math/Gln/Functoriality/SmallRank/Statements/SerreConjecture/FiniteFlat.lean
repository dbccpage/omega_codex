import Gln.Functoriality.SmallRank.Statements.SerreConjecture.Ordinary
open NumberField IsDedekindDomain Filter
open scoped Pointwise
noncomputable section
namespace SerreModularityOrdinary
open TotallyRealEllipticStatement

section flat
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {p : ℕ}

def PeuRamifiee (r : Gal(L/F) →* GL (Fin 2) (ZMod p)) (P : Ideal (𝓞 L)) : Prop :=
  ∃ (g : GL (Fin 2) (ZMod p)) (u : 𝓞 L) (x ζ : L), u ∉ P ∧ x ^ p = algebraMap (𝓞 L) L u ∧
    IsPrimitiveRoot ζ p ∧
    ∀ σ ∈ P.inertia (MulAction.stabilizer Gal(L/F) P),
      ((σ : Gal(L/F)) • u = u) ∧
      (g * r (σ : Gal(L/F)) * g⁻¹).val 1 0 = 0 ∧ (g * r (σ : Gal(L/F)) * g⁻¹).val 1 1 = 1 ∧
      (σ : Gal(L/F)) x = ζ ^ ((g * r (σ : Gal(L/F)) * g⁻¹).val 0 1).val * x

def FundamentalTwo (P : Ideal (𝓞 L)) (p : ℕ)
    (ψ : MulAction.stabilizer Gal(L/F) P → 𝓞 L ⧸ P) : Prop :=
  ∃ y : 𝓞 L, y ^ (p ^ 2 - 1) = (p : 𝓞 L) ∧
    ∀ σ ∈ P.inertia (MulAction.stabilizer Gal(L/F) P),
      ∃ ε : 𝓞 L, (σ : Gal(L/F)) • y = ε * y ∧ ψ σ = Ideal.Quotient.mk P ε

def LevelTwo (r : Gal(L/F) →* GL (Fin 2) (ZMod p)) (P : Ideal (𝓞 L)) : Prop :=
  ∃ (ψ : MulAction.stabilizer Gal(L/F) P → 𝓞 L ⧸ P) (f : ZMod p →+* 𝓞 L ⧸ P)
    (g : GL (Fin 2) (𝓞 L ⧸ P)), FundamentalTwo P p ψ ∧
    ∀ σ ∈ P.inertia (MulAction.stabilizer Gal(L/F) P),
      (g * Matrix.GeneralLinearGroup.map f (r (σ : Gal(L/F))) * g⁻¹).val =
        Matrix.diagonal ![ψ σ, ψ σ ^ p]

def FiniteFlat (r : Gal(L/F) →* GL (Fin 2) (ZMod p)) : Prop :=
  ∀ (P : Ideal (𝓞 L)) [P.IsPrime], (p : 𝓞 L) ∈ P → PeuRamifiee r P ∨ LevelTwo r P

theorem peuRamifiee_of_split (r : Gal(L/F) →* GL (Fin 2) (ZMod p)) (P : Ideal (𝓞 L))
    (hP : P ≠ ⊤) (hp : p ≠ 0) (ζ : L) (hζ : IsPrimitiveRoot ζ p) (g : GL (Fin 2) (ZMod p))
    (h : ∀ σ ∈ P.inertia (MulAction.stabilizer Gal(L/F) P),
      (g * r (σ : Gal(L/F)) * g⁻¹).val 1 0 = 0 ∧ (g * r (σ : Gal(L/F)) * g⁻¹).val 1 1 = 1 ∧
      (g * r (σ : Gal(L/F)) * g⁻¹).val 0 1 = 0) : PeuRamifiee r P := by
  refine ⟨g, 1, 1, ζ, fun h1 => hP ((Ideal.eq_top_iff_one P).2 h1), by simp, hζ, fun σ hσ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h σ hσ
  refine ⟨smul_one _, h1, h2, ?_⟩
  rw [h3]
  have : NeZero p := ⟨hp⟩
  simp
end flat

def SerreFlat : Prop :=
  ∃ C : ℕ, ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : ℕ) [Fact p.Prime], C < p → SplitsCompletely F p →
  ∀ (r : Gal(L/F) →* GL (Fin 2) (ZMod p)), BigImage r → CycloDet r → FiniteFlat r →
  ∀ ι : PadicAlgCl p ≃+* ℂ, ∃ φ : GT.G F → ℂ, IsHilbertWeightTwo φ ∧
    (∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → UnramifiedAt φ v) ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ c : ℂ,
      UnramifiedAt φ v ∧ HeckeEigen φ v c ∧
      ∀ Φ : ArtinSatoTate.FrobAt L v, Cong (ι.symm c) (r (Φ.σ : Gal(L/F))).val.trace
end SerreModularityOrdinary

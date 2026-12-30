import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain Matrix Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace NonSolubleDescent
section defs
variable {F K L Ω : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω]
def Super {n : ℕ} (v : Pl F) (φ : G F n → ℂ) : Prop := IsOpen {k | ∀ g, φ (g * finitePlaceEmbedding v k) = φ g} ∧
  ∀ i, 0 < i → i < n → ∀ h, ∃ s : Finset (Blk n i → v.adicCompletion F), s.Nonempty ∧
    ∀ g, ∑ x ∈ s, φ (g * finitePlaceEmbedding v (uni x * h)) = 0
def IsFrobeniusOverPlace₂ [Algebra F Ω] (v : Pl F) (σ : Ω ≃ₐ[F] Ω) : Prop := ∃ P : Ideal (𝓞 Ω), P.IsPrime ∧ P.under (𝓞 F) = v.asIdeal ∧
  ∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P
def FixedBy [Algebra F L] (g : L ≃ₐ[F] L) (Pi : Form L) : Prop := ∀ᶠ w : Pl L in cofinite, ∀ w' : Pl L,
  (∀ x : 𝓞 L, x ∈ w.asIdeal ↔ g • x ∈ w'.asIdeal) → ∃ a, Sat w Pi.φ a ∧ Sat w' Pi.φ a
def Invariant (F : Type) [Field F] [Algebra F Ω] [Algebra L Ω] (χ : (Ω ≃ₐ[L] Ω) →* ℂˣ) : Prop :=
  ∀ (g : Ω ≃ₐ[F] Ω) (σ σ' : Ω ≃ₐ[L] Ω), (∀ x, σ' (g x) = g (σ x)) → χ σ' = χ σ
def IsTwistedBaseChange [Algebra F L] [Algebra L Ω] (π : Form F) (Pi : Form L) (χ : (Ω ≃ₐ[L] Ω) →* ℂˣ) : Prop :=
  ∀ᶠ w : Pl L in cofinite, ∃ a b, Sat (w.under (𝓞 F)) π.φ a ∧ Sat w Pi.φ b ∧
    ∀ σ, IsFrobeniusOverPlace₂ w σ → a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = b.map ((χ σ : ℂ) * ·)
def Summand [Algebra F L] (Pi : Form L) (π : Form F) : Prop := ∃ S : RealIsobaricSum L, S.Unitary ∧ ∀ᶠ w : Pl L in cofinite,
  ∃ a b c, Sat (w.under (𝓞 F)) π.φ a ∧ Sat w Pi.φ b ∧ S.HasIsobaricSatakeParameters w c ∧ a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = b + c
def Over [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] (χ : (Ω ≃ₐ[L] Ω) →* ℂˣ) {e : ℕ}
    (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ) : Prop := Continuous θ ∧ 0 < e ∧
  (∀ W : Submodule ℂ (Fin e → ℂ), (∀ σ, ∀ y ∈ W, (θ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) ∧
  ∀ σ : Ω ≃ₐ[L] Ω, (θ (σ.restrictScalars K)).val = ((χ σ)⁻¹ : ℂ) • 1
def IsLift [Algebra F K] [Algebra K Ω] (π₀ : Form K) {e : ℕ} (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ) (π : Form F) : Prop :=
  ∀ᶠ v : Pl F in cofinite, ∀ (a : Pl K → Multiset ℂ) (σ : Pl K → Ω ≃ₐ[K] Ω),
    (∀ u : Pl K, u.under (𝓞 F) = v → Sat u π₀.φ (a u) ∧ IsFrobeniusOverPlace₂ u (σ u)) →
    Sat v π.φ (∑ᶠ u ∈ {u : Pl K | u.under (𝓞 F) = v},
      ((a u).bind fun z => (θ (σ u)).val.charpoly.roots.map (z * ·)).bind (Polynomial.nthRoots (u.asIdeal.inertiaDeg (𝓞 F))))
def IsOrbit [Algebra F L] (π : Form F) (Pi : Form L) (e d : ℕ) : Prop := ∀ᶠ w : Pl L in cofinite,
  ∀ (a : Multiset ℂ) (b : Pl L → Multiset ℂ), Sat (w.under (𝓞 F)) π.φ a →
    (∀ w' : Pl L, w'.under (𝓞 F) = w.under (𝓞 F) → Sat w' Pi.φ (b w')) →
    d • a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) =
      (e * w.asIdeal.inertiaDeg (𝓞 F)) • ∑ᶠ w' ∈ {w' : Pl L | w'.under (𝓞 F) = w.under (𝓞 F)}, b w'
def IsTwist [Algebra F Ω] (π : Form F) (ξ : (Ω ≃ₐ[F] Ω) →* ℂˣ) (π' : Form F) : Prop := ∀ᶠ v : Pl F in cofinite,
  ∃ a, Sat v π.φ a ∧ ∀ σ, IsFrobeniusOverPlace₂ v σ → Sat v π'.φ (a.map ((ξ σ : ℂ) * ·))
end defs
section clauses
variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
def Descent : Prop := ∀ Pi : Form L, (∀ g : L ≃ₐ[F] L, FixedBy g Pi) →
  (∃ w, Super w Pi.φ) ∨ Pi.n.Coprime (Module.finrank F L) →
  ∃ (χ : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →* ℂˣ) (π : Form F),
    Continuous χ ∧ IsOfFinOrder χ ∧ Invariant F χ ∧ π.n = Pi.n ∧ IsTwistedBaseChange π Pi χ
def Twists : Prop := ∀ (Pi : Form L) (π : Form F) (χ : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →* ℂˣ),
  Continuous χ → Invariant F χ → IsTwistedBaseChange π Pi χ →
  (∀ ξ : (AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L) →* ℂˣ, Continuous ξ → (∀ σ, ξ (σ.restrictScalars F) = (χ σ)⁻¹) →
    ∃ π' : Form F, IsTwist π ξ π' ∧ IsTwistedBaseChange π' Pi (1 : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →* ℂˣ)) ∧
  ∀ π' : Form F, IsTwistedBaseChange π' Pi (1 : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →* ℂˣ) →
    ∃! ξ : (AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L) →* ℂˣ,
      Continuous ξ ∧ (∀ σ, ξ (σ.restrictScalars F) = (χ σ)⁻¹) ∧ IsTwist π ξ π'
def Fibres (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K L] : Prop :=
  ∀ (Pi : Form L) (π₀ : Form K) (χ : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →* ℂˣ),
  Continuous χ → Invariant K χ → IsTwistedBaseChange π₀ Pi χ →
  (∀ g : L ≃ₐ[F] L, FixedBy g Pi → ∀ x : K, g (algebraMap K L x) = algebraMap K L x) →
  (∀ (e : ℕ) (θ : (AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L) →* GL (Fin e) ℂ), Over χ θ →
    (∃ π : Form F, π.n = Pi.n * e * Module.finrank F K ∧ IsLift π₀ θ π) ∧
    ∀ π : Form F, IsLift π₀ θ π → IsOrbit π Pi e (Module.finrank K L) ∧
      ∀ (e' : ℕ) (θ' : (AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L) →* GL (Fin e') ℂ), Over χ θ' → IsLift π₀ θ' π →
        ∀ σ, (θ σ).val.trace = (θ' σ).val.trace) ∧
  ∀ π : Form F, Summand Pi π →
    ∃ (e : ℕ) (θ : (AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L) →* GL (Fin e) ℂ), Over χ θ ∧ IsLift π₀ θ π
end clauses
def NonSolubleDescentTheorem : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L],
  IsTotallyReal L ∨ IsCMField L → Descent F L ∧ Twists F L ∧
    ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L], Fibres F L K
end NonSolubleDescent

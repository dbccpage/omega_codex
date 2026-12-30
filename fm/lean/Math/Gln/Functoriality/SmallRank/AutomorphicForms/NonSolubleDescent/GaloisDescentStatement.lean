import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain Matrix Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GaloisDescentGLN

abbrev Par (E : Type) [Field E] [NumberField E] := Pl E → Multiset ℂ

section one
variable {E : Type} [Field E] [NumberField E]
def Iso (a b : Par E) : Prop := ∀ᶠ v in cofinite, a v = b v
def Has (f : Form E) (a : Par E) : Prop := ∀ᶠ v in cofinite, Sat v f.φ (a v)
def Cusp (a : Par E) : Prop := ∃ f : Form E, Has f a
def Summand (a b : Par E) : Prop := ∃ S : RealIsobaricSum E, ∀ᶠ v in cofinite, ∃ c, S.HasIsobaricSatakeParameters v c ∧ b v = a v + c
def tens (a b : Par E) : Par E := fun v => (a v).bind fun z => (b v).map (z * ·)
def Supercuspidal (v : Pl E) {n : ℕ} (φ : G E n → ℂ) : Prop := IsOpen {k | ∀ g, φ (g * finitePlaceEmbedding v k) = φ g} ∧
  ∀ i, 0 < i → i < n → ∀ h, ∃ s : Finset (Blk n i → v.adicCompletion E), s.Nonempty ∧
    ∀ g, ∑ x ∈ s, φ (g * finitePlaceEmbedding v (uni x * h)) = 0

variable (Ω : Type) [Field Ω] [Algebra E Ω]
def frob (v : Pl E) : Ω ≃ₐ[E] Ω := Classical.epsilon fun σ => ∃ P : Ideal (𝓞 Ω), P.IsPrime ∧
  P.under (𝓞 E) = v.asIdeal ∧ ∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P
variable {Ω}
def characterFrobeniusParameters (χ : (Ω ≃ₐ[E] Ω) →* ℂˣ) : Par E := fun v => {(χ (frob Ω v) : ℂ)}
variable (E Ω) in
structure Artin where
  d : ℕ
  pos : 0 < d
  ρ : (Ω ≃ₐ[E] Ω) →* GL (Fin d) ℂ
  cont : Continuous ρ
  irr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤
def Artin.par (θ : Artin E Ω) : Par E := fun v => (θ.ρ (frob Ω v)).val.charpoly.roots
def Artin.Isom (θ θ' : Artin E Ω) : Prop := ∃ T : (Fin θ.d → ℂ) ≃ₗ[ℂ] (Fin θ'.d → ℂ),
  ∀ σ y, T ((θ.ρ σ).val *ᵥ y) = (θ'.ρ σ).val *ᵥ T y
end one

section two
variable {E : Type} [Field E] [NumberField E] (M : Type) [Field M] [NumberField M] [Algebra E M]
def bc (a : Par E) : Par M := fun w => (a (w.under (𝓞 E))).map (· ^ w.asIdeal.inertiaDeg (𝓞 E))
variable (E) {M}
def ai (b : Par M) : Par E := fun v =>
  ∑ᶠ w ∈ {w : Pl M | w.under (𝓞 E) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 E)))
variable {E}
def conj (g : M ≃ₐ[E] M) (b : Par M) : Par M := fun w =>
  b (HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w)
abbrev AbsoluteGaloisGroupOf (M : Type) [Field M] := AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M
variable (E) in
def InvChar (χ : AbsoluteGaloisGroupOf M →* ℂˣ) : Prop := Continuous χ ∧ IsOfFinOrder χ ∧
  ∀ (s : AlgebraicClosure M ≃ₐ[E] AlgebraicClosure M) (σ σ' : AbsoluteGaloisGroupOf M),
    σ'.restrictScalars E = s * σ.restrictScalars E * s⁻¹ → χ σ' = χ σ
def Over (θ : Artin E (AlgebraicClosure M)) (χ : AbsoluteGaloisGroupOf M →* ℂˣ) : Prop :=
  ∀ σ : AbsoluteGaloisGroupOf M, (θ.ρ (σ.restrictScalars E)).val = (((χ σ)⁻¹ : ℂˣ) : ℂ) • (1 : Matrix _ _ ℂ)
end two

section parts
variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
def D1 : Prop := ∀ (f : Form L) (P : Par L), Has f P → (∀ g : L ≃ₐ[F] L, Iso (conj g P) P) →
  ((∃ w, Supercuspidal w f.φ) ∨ f.n.Coprime (Nat.card (L ≃ₐ[F] L))) →
  ∃ (χ : AbsoluteGaloisGroupOf L →* ℂˣ) (f₀ : Form F) (p : Par F), InvChar F χ ∧ f₀.n = f.n ∧ Has f₀ p ∧
    Iso (bc L p) (tens P (characterFrobeniusParameters χ))
def D3 : Prop := ∀ (P : Par L) (p p' : Par F), Cusp P → Cusp p → Cusp p' → Iso (bc L p) P → Iso (bc L p') P →
  ∃! ξ : (L ≃ₐ[F] L) →* ℂˣ, Iso p' (tens p (characterFrobeniusParameters ξ))
variable (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L]
def Γ₀ : Subgroup (L ≃ₐ[F] L) := (IsScalarTower.toAlgHom F K L).fieldRange.fixingSubgroup
def D2 : Prop := ∀ (P : Par L) (p₀ : Par K) (χ : AbsoluteGaloisGroupOf L →* ℂˣ), Cusp P →
  (∀ g : L ≃ₐ[F] L, Iso (conj g P) P ↔ g ∈ Γ₀ F L K) → Cusp p₀ → InvChar K χ →
  Iso (bc L p₀) (tens P (characterFrobeniusParameters χ)) →
  (∀ θ : Artin K (AlgebraicClosure L), Over θ χ →
    Cusp (ai F (tens p₀ θ.par)) ∧
    Iso (bc L (ai F (tens p₀ θ.par)))
      (fun w => θ.d • ∑ᶠ g : (L ≃ₐ[F] L) ⧸ Γ₀ F L K, conj g.out P w) ∧
    ∀ θ' : Artin K (AlgebraicClosure L), Over θ' χ →
      Iso (ai F (tens p₀ θ.par)) (ai F (tens p₀ θ'.par)) → θ.Isom θ') ∧
  ∀ p : Par F, Cusp p → Summand P (bc L p) →
    ∃ θ : Artin K (AlgebraicClosure L), Over θ χ ∧ Iso p (ai F (tens p₀ θ.par))
end parts

def Theorem : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L], IsTotallyReal L ∨ IsCMField L → D1 F L ∧
  (∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L], D2 F L K) ∧ D3 F L
end GaloisDescentGLN

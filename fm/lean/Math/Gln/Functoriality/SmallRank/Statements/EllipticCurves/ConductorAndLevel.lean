import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ModularitySatoTateStatement
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
noncomputable section
namespace EllipticConductorLevel
open GT TotallyRealEllipticStatement

variable {F : Type} [Field F] [NumberField F]

section torsion
variable (E : WeierstrassCurve F) (L : Type) [Field L] [Algebra F L]

abbrev points : Type := (WeierstrassCurve.Affine.baseChange E L).Point

variable {L} in
def galAct (σ : L ≃ₐ[F] L) : points E L →+ points E L :=
  WeierstrassCurve.Affine.Point.map (W' := E) (S := F) σ.toAlgHom

def torsion (l : ℕ) : Set (points E L) := {P | l • P = 0}

structure IsDivisionField (l : ℕ) : Prop where
  galois : IsGalois F L
  full : Nat.card (torsion E L l) = l ^ 2
  faithful : ∀ σ : L ≃ₐ[F] L, (∀ P ∈ torsion E L l, galAct E σ P = P) → σ = 1

variable {L} in
def fixedPart (l : ℕ) (S : Set (L ≃ₐ[F] L)) : Set (points E L) :=
  {P | P ∈ torsion E L l ∧ ∀ σ ∈ S, galAct E σ P = P}

variable {L} in
def coDim (l : ℕ) (S : Set (L ≃ₐ[F] L)) : ℕ := 2 - Nat.log l (Nat.card (fixedPart E l S))
end torsion

def ramGroup (F : Type) [Field F] {L : Type} [Field L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) (i : ℕ) : Set (L ≃ₐ[F] L) :=
  {σ | ∀ x : 𝓞 L, RingOfIntegers.mapRingEquiv σ.toRingEquiv x - x ∈ w.asIdeal ^ (i + 1)}

def swanSum (E : WeierstrassCurve F) (l : ℕ) {L : Type} [Field L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (ramGroup F w (i + 1)) : ℚ) / (Nat.card (ramGroup F w 0) : ℚ) *
    (coDim E l (ramGroup F w (i + 1)) : ℚ)

def IsSwanConductor (E : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F)) (δ : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l ≠ 2 → (l : 𝓞 F) ∉ v.asIdeal →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra F L], IsDivisionField E L l →
      ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal → (δ : ℚ) = swanSum E l w

section conductor
variable (E : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F))

def Mult : Prop := (minModel E v).HasMultiplicativeReduction (v.adicCompletionIntegers F)
def Split : Prop := (minModel E v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers F)
def Additive : Prop := (minModel E v).HasAdditiveReduction (v.adicCompletionIntegers F)

def IsConductor (f : HeightOneSpectrum (𝓞 F) → ℕ) : Prop :=
  ∀ v, (Good E v → f v = 0) ∧ (Mult E v → f v = 1) ∧
    (Additive E v → ∃ δ, f v = 2 + δ ∧ IsSwanConductor E v δ)
end conductor

def normLevel (f : HeightOneSpectrum (𝓞 F) → ℕ) : ℕ := ∏ᶠ v, nm v ^ f v

def gammaFactor (F : Type) [Field F] [NumberField F] (f : HeightOneSpectrum (𝓞 F) → ℕ) (s : ℂ) : ℂ :=
  (((discr F).natAbs ^ 2 * normLevel f : ℕ) : ℂ) ^ (s / 2) *
    ((2 * Real.pi : ℂ) ^ (-s) * Gamma s) ^ Module.finrank ℚ F

def FunctionalEquation (E : WeierstrassCurve F) (f : HeightOneSpectrum (𝓞 F) → ℕ) : Prop :=
  ∃ (Lf Lam : ℂ → ℂ) (w : ℂ), Differentiable ℂ Lf ∧ Differentiable ℂ Lam ∧
    (∀ s : ℂ, 3 / 2 < s.re →
      LSeriesSummable (fun n => (E.LFunction n : ℂ)) s ∧ Lf s = E.LSeries s) ∧
    (∀ s : ℂ, (∀ n : ℕ, s ≠ -n) → Lam s = gammaFactor F f s * Lf s) ∧
    (w = 1 ∨ w = -1) ∧ ∀ s, Lam s = w * Lam (2 - s)

def FixedByLevel (φ : G F → ℂ) (f : HeightOneSpectrum (𝓞 F) → ℕ) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 F)) (k : GL (Fin 2) (v.adicCompletionIntegers F)),
    Valued.v (k.val 1 0 : v.adicCompletion F) ≤ WithZero.exp (-(f v : ℤ)) →
    ∀ g, φ (g * jFin v (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g

def UEigen (φ : G F → ℂ) (v : HeightOneSpectrum (𝓞 F)) (c : ℂ) : Prop :=
  ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) →
    ∀ g, heckeU v ϖ φ g = c * φ g

def HasForm (E : WeierstrassCurve F) (f : HeightOneSpectrum (𝓞 F) → ℕ) : Prop :=
  ∃ φ : G F → ℂ, IsHilbertWeightTwo φ ∧ FixedByLevel φ f ∧ ∀ v,
    (Good E v → HeckeEigen φ v (a E v)) ∧ (Split E v → UEigen φ v 1) ∧
    (Mult E v → ¬ Split E v → UEigen φ v (-1)) ∧ (Additive E v → UEigen φ v 0)

def Main : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
  (E : WeierstrassCurve F) [E.IsElliptic],
  ∃ f : HeightOneSpectrum (𝓞 F) → ℕ, IsConductor E f ∧ FunctionalEquation E f ∧ HasForm E f

end EllipticConductorLevel

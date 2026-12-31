import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open Matrix MvPowerSeries MumfordTateTateForms.LG Family

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime]

section regular
variable {κ : Type} (U : κ → MvPowerSeries (Fin g) ℂ_[p]) (h : MvPowerSeries (Fin g) ℂ_[p])

def IsRegularSeries : Prop := ∃ P Q : MvPolynomial κ ℂ_[p],
  BoundedBy 1 (MvPolynomial.aeval U Q) ∧ constantCoeff (MvPolynomial.aeval U Q) = 1 ∧
    h * MvPolynomial.aeval U Q = MvPolynomial.aeval U P

def IsAnalyticElement : Prop := ∀ ε > 0, ∃ h', IsRegularSeries U h' ∧ BoundedBy ε (h - h')

end regular

section fibre
variable (Φ : Raw K₀ n g) (ι : ℂ →+* ℂ_[p]) (r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b) (y : Fin n → ℂ)

def form (j : Option (Fin g)) (u : Fin g → ℂ) : ℂ := ∑ i, (r j i : ℂ) * Φ.θ i y u

def ratio (i : Φ.ι) (u : Fin g → ℂ) : ℂ := Φ.θ i y u / form Φ r y none u

def parameter (a : Fin g) (u : Fin g → ℂ) : ℂ := form Φ r y (some a) u / form Φ r y none u

def Expands (h : MvPowerSeries (Fin g) ℂ_[p]) (f : (Fin g → ℂ) → ℂ) : Prop :=
  subst (fun a => map ι (MumfordTateTateForms.tc (parameter Φ r y a))) h = map ι (MumfordTateTateForms.tc f)

def IsFormal (u : Fin g → ℂ) : Prop :=
  form Φ r y none u ≠ 0 ∧ ∀ i, ‖ι (ratio Φ r y i u - Φ.θ i y 0)‖ < 1

def formalPoint (u : Fin g → ℂ) (a : Fin g) : ℂ_[p] := ι (parameter Φ r y a u)

structure IsModel (F : ThetaLaw ℂ_[p] g) (U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]) : Prop where
  isOver : ∀ K : IntermediateField ℚ_[p] ℂ_[p], (∀ f ∈ Φ.Reg, ι (f y) ∈ K) →
    F.IsOver (integers K) ∧ ∀ i, HasCoeffsIn (integers K) (U i)
  expands_ratio : ∀ i, Expands Φ ι r y (U i) (ratio Φ r y i)
  expands_log : ∀ a, Expands Φ ι r y (F.log a) fun u => u a
  expands_zeta : ∀ a, Expands Φ ι r y (F.zeta a) (MumfordTateTateForms.pd a (form Φ r y none) / form Φ r y none)
  isRegular_ratio : ∀ i a, IsRegularSeries U (pderiv a (U i))
  isRegular_quasiLog : ∀ i a, IsRegularSeries U (pderiv a (F.quasiLog i))
  ratio_eq : ∀ u, IsFormal Φ ι r y u → ‖formalPoint Φ ι r y u‖ < 1 ∧
    ∀ i, ι (ratio Φ r y i u) = evalAt (formalPoint Φ ι r y u) (U i)
  add : ∀ u v, IsFormal Φ ι r y u → IsFormal Φ ι r y v →
    letI x := Sum.elim (formalPoint Φ ι r y u) (formalPoint Φ ι r y v)
    letI ϑ := ι ∘ form Φ r y none
    IsFormal Φ ι r y (u + v) ∧ IsFormal Φ ι r y (u - v) ∧
      (∀ a, formalPoint Φ ι r y (u + v) a = evalAt x (F.add a)) ∧
      ϑ (u + v) * ϑ (u - v) = ϑ u ^ 2 * ϑ v ^ 2 * evalAt x F.parallelogram

def deRham (φ : Mx g ℤ) : Mx g ℂ := Φ.per y * φ.map (Int.cast : ℤ → ℂ) * (Φ.per y)⁻¹

structure IsFormalMap (F : ThetaLaw ℂ_[p] g) (U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]) (φ : Mx g ℤ)
    (Q : Φ.ι → MvPolynomial Φ.ι ℂ_[p]) (ψ : Fin g → MvPowerSeries (Fin g) ℂ_[p]) : Prop where
  constantCoeff_eq : ∀ a, constantCoeff (ψ a) = 0
  integral : ∀ a, BoundedBy 1 (ψ a)
  formula : ∀ x, form Φ r y none (Φ.P y *ᵥ x) ≠ 0 → ∃ c, ∀ i,
    MvPolynomial.eval (fun j => ι (ratio Φ r y j (Φ.P y *ᵥ x))) (Q i) =
      c * ι (Φ.θ i y (Φ.P y *ᵥ φ.map (Int.cast : ℤ → ℂ) *ᵥ x))
  series : ∃ q, BoundedBy 1 q ∧ constantCoeff q = 1 ∧
    ∀ i, MvPolynomial.aeval U (Q i) = q * subst ψ (U i)
  quasiLog : ∀ i, IsRegularSeries U
    (subst ψ (F.quasiLog i) - ∑ j, ι (deRham Φ y φ i j) • F.quasiLog j)
  point : ∀ x, IsFormal Φ ι r y (Φ.P y *ᵥ x) →
    letI u := Φ.P y *ᵥ φ.map (Int.cast : ℤ → ℂ) *ᵥ x
    IsFormal Φ ι r y u ∧ ∀ a, formalPoint Φ ι r y u a = evalAt (formalPoint Φ ι r y (Φ.P y *ᵥ x)) (ψ a)
  finite : (∀ i, IsAlgebraic ℚ_[p] (ι (Φ.y y i))) → ∃ K : IntermediateField ℚ_[p] ℂ_[p],
    FiniteDimensional ℚ_[p] K ∧ ∀ a, ∃ h, constantCoeff h = 0 ∧ HasCoeffsIn (integers K) h ∧
      BoundedBy (p : ℝ)⁻¹ (ψ a - h)

structure IsGoodFibre (Z : LevelRing.Lin n g) : Prop where
  std : LevelRing.Std Φ Z 0
  fam : ∃ l : ℕ, l.Prime ∧ Φ.Fam l
  parameters : IsParameterSystem Φ r
  integral : IsIntegralPoint Φ ι y

end fibre

variable (p) in
def ForAllFibres (P : ∀ {K₀ n g} (Φ : Raw K₀ n g), (ℂ →+* ℂ_[p]) →
    (Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b) → (Fin n → ℂ) → Prop) : Prop :=
  ∀ K₀ n g (Φ : Raw K₀ n g) (ι : ℂ ≃+* ℂ_[p]) r y Z, IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z → P Φ ι r y

variable (p)

def ModelExists : Prop := ForAllFibres p fun Φ ι r y => ∃ F U, IsModel Φ ι r y F U

def FormalMapExists : Prop := ForAllFibres p fun Φ ι r y =>
  ∀ F U φ, IsModel Φ ι r y F U → LevelRing.Hom Φ y y φ →
    ∃ N : ℕ, N ≠ 0 ∧ ∀ k : ℕ, ∃ Q ψ, IsFormalMap Φ ι r y F U ((k * N) • φ) Q ψ

def Horizontal : Prop := ForAllFibres p fun Φ ι r z =>
  ∀ y F U F' U', InDisc Φ ι z y → IsModel Φ ι r z F U → IsModel Φ ι r y F' U' →
    (∃ ρ < 1, ∀ i, BoundedBy ρ (U' i - U i) ∧ IsAnalyticElement U (U' i)) ∧
    ((∃ C, Φ.Slow ι C z) →
      letI J := LevelRing.Jm Φ ι z (ι ∘ Φ.y y)
      Jᵀ * riemannForm ℂ_[p] _ * J = riemannForm ℂ_[p] _ ∧
      ∀ i, IsAnalyticElement U (F'.quasiLog i - ∑ j, J i j • F.quasiLog j))

def TaylorClasses : Prop := ForAllFibres p fun Φ ι r z =>
  ∀ F U d i, IsModel Φ ι r z F U → ∃ h, IsRegularSeries U h ∧
    letI f := ∑ j, ι (coeff d (Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) i j)) • F.quasiLog j - h
    (∀ a, BoundedBy 1 (pderiv a f)) ∧ BoundedBy ((d.degree : ℕ) + 1) (F.coboundary f)

def IntegralsIndependent : Prop := ForAllFibres p fun {_ _ g} Φ ι r y =>
  ∀ F U, IsModel Φ ι r y F U → ∃ C : ℝ, ∀ (c : Fin (g + g) → ℂ_[p]) h M, IsRegularSeries U h →
    letI f := ∑ j, c j • F.quasiLog j - h
    (∀ a, BoundedBy M (pderiv a f)) → BoundedBy M (F.coboundary f) → ‖c‖ ≤ C * M

end MainClauses.AnabelianReciprocity.ProP.Comparison

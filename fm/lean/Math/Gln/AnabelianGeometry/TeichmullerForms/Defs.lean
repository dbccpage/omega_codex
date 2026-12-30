import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms
open Filter Topology MeasureTheory IntermediateField
open scoped Pointwise NNReal ENNReal

abbrev Qbar := AlgebraicClosure ℚ

def IsProSurfaceGroup (p g : ℕ) (P : ProfiniteGrp.{0}) : Prop :=
  (∀ N : OpenNormalSubgroup P, IsPGroup p (P ⧸ N.toSubgroup)) ∧
    ∃ a b : Fin g → P, AnabelianReciprocityLaw.surfaceWord a b ![] = 1 ∧
      ∀ (Q : Type) [Group Q] [Finite Q] (a' b' : Fin g → Q), IsPGroup p Q →
        AnabelianReciprocityLaw.surfaceWord a' b' ![] = 1 → ∃! f : P →* Q, IsLocallyConstant f ∧ f ∘ a = a' ∧ f ∘ b = b'

section differentials
variable (F : Type) [Field F] [Algebra Qbar F] {𝕜 : Type}

def Arc [Field 𝕜] (ι : Qbar →+* 𝕜) : Type :=
  {φ : F →+* LaurentSeries 𝕜 // ∀ c, φ (algebraMap Qbar F c) = HahnSeries.C (ι c)}

variable {F}

def differential [Field 𝕜] (ι : Qbar →+* 𝕜) (m : ℕ) (u x : F) (φ : Arc F ι) : LaurentSeries 𝕜 :=
  φ.1 u * LaurentSeries.derivative 𝕜 (φ.1 x) ^ m

variable (F) in
def holomorphic (m : ℕ) : Submodule Qbar (Arc F (.id Qbar) → LaurentSeries Qbar) :=
  .span Qbar {ω | (∃ u x, ω = differential _ m u x) ∧ ∀ φ, ∀ n < 0, (ω φ).coeff n = 0}

def ConvergesOnDisc [NormedField 𝕜] (a : PowerSeries 𝕜) : Prop :=
  ∀ r ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n => ‖a.coeff n‖ * r ^ n) atTop (𝓝 0)

def Arc.IsDisc [NormedField 𝕜] {ι : Qbar →+* 𝕜} (φ : Arc F ι) : Prop :=
  ∀ y, ∃ a b : PowerSeries 𝕜, ConvergesOnDisc a ∧ ConvergesOnDisc b ∧ b ≠ 0 ∧
    φ.1 y * (b : LaurentSeries 𝕜) = a

end differentials

structure Curve (g : ℕ) where
  F : Type
  [field : Field F]
  [algebra : Algebra Qbar F]
  finite : ∃ x : F, Transcendental Qbar x ∧ FiniteDimensional Qbar⟮x⟯ F
  genus : Module.rank Qbar (holomorphic F 1) = g

attribute [instance] Curve.field Curve.algebra

def CurveClass (g : ℕ) := Quot fun C C' : Curve g => Nonempty (C.F ≃+* C'.F)

variable {g : ℕ}

structure Curve.Frame (C : Curve g) where
  x : C.F
  u : Fin (3 * g - 3) → C.F
  independent : LinearIndependent Qbar fun i => differential (.id Qbar) 2 (u i) x
  span : .span Qbar (Set.range fun i => differential (.id Qbar) 2 (u i) x) = holomorphic C.F 2

def Curve.Frame.InUnitBall {C : Curve g} (q : C.Frame) {𝕜 : Type} [NormedField 𝕜]
    (ι : Qbar →+* 𝕜) : Prop :=
  ∀ φ : Arc C.F ι, φ.IsDisc → ∀ i, ‖(differential ι 2 (q.u i) q.x φ).coeff 0‖ ≤ 1

structure MarkedCurve (g : ℕ) (P : ProfiniteGrp.{0}) extends Curve g where
  E : Type
  [coverField : Field E]
  [coverAlgebra : Algebra F E]
  [action : MulSemiringAction P E]
  [isGaloisGroup : IsGaloisGroup P F E]
  isOpen : ∀ y : E, IsOpen (MulAction.stabilizer P y : Set P)
  unramified : ∀ V : ValuationSubring E, V ≠ ⊤ → (∀ c, algebraMap F E (algebraMap Qbar F c) ∈ V) →
    ∀ γ : P, γ • V = V → γ = 1

attribute [instance] MarkedCurve.coverField MarkedCurve.coverAlgebra MarkedCurve.action
  MarkedCurve.isGaloisGroup

variable {P : ProfiniteGrp.{0}}

def MarkedCurve.Induces (X Y : MarkedCurve g P) (e : X.F ≃+* Y.F) (α : P ≃ₜ* P)
    (σ : Qbar ≃+* Qbar) : Prop :=
  (∀ c, e (algebraMap Qbar _ c) = algebraMap Qbar _ (σ c)) ∧ ∃ e' : X.E ≃+* Y.E,
    (∀ y, e' (algebraMap X.F _ y) = algebraMap Y.F _ (e y)) ∧ ∀ (γ : P) y, e' (γ • y) = α γ • e' y

def MarkedCurve.Isomorphic (X Y : MarkedCurve g P) : Prop := ∃ e, X.Induces Y e (.refl P) (.refl Qbar)

variable (g P) in
structure Family where
  A : Type
  B : Type
  [baseRing : CommRing A]
  [ring : CommRing B]
  [baseAlgebra : Algebra Qbar A]
  [algebra : Algebra A B]
  [baseSmooth : Algebra.Smooth Qbar A]
  [smooth : Algebra.Smooth A B]
  [action : MulSemiringAction P B]
  [commutes : SMulCommClass P A B]
  x : B
  u : Fin (3 * g - 3) → B

attribute [instance] Family.baseRing Family.ring Family.baseAlgebra Family.algebra Family.baseSmooth
  Family.smooth Family.action Family.commutes

def Family.HasFibre (𝒞 : Family g P) (N : OpenNormalSubgroup P) (t : 𝒞.A →ₐ[Qbar] Qbar)
    (X : MarkedCurve g P) (q : X.Frame) : Prop :=
  ∃ j : 𝒞.B →+* X.E, (∀ a, j (algebraMap 𝒞.A _ a) = algebraMap X.F _ (algebraMap Qbar _ (t a))) ∧
    RingHom.ker j = (RingHom.ker t).map (algebraMap 𝒞.A 𝒞.B) ∧
    (∀ y, y ∈ Subfield.closure (Set.range j) ↔ ∀ γ ∈ N, γ • y = y) ∧
    (∀ (γ : P) b, j (γ • b) = γ • j b) ∧
    j 𝒞.x = algebraMap X.F _ q.x ∧ ∀ i, j (𝒞.u i) = algebraMap X.F _ (q.u i)

variable (g P) in
abbrev Rule := ∀ X : MarkedCurve g P, X.Frame → Qbar

def HasWeight (k : ℕ) (f : Rule g P) : Prop :=
  ∀ (X : MarkedCurve g P) (q q' : X.Frame) (M : Matrix _ _ Qbar),
    (∀ i, differential (.id Qbar) 2 (q'.u i) q'.x = ∑ j, M i j • differential _ 2 (q.u j) q.x) →
      f X q = M.det ^ k * f X q'

def IsRegularAtLevel (N : OpenNormalSubgroup P) (f : Rule g P) : Prop :=
  ∀ 𝒞 : Family g P, (∀ t, ∃ X q, 𝒞.HasFibre N t X q) →
    ∃ a : 𝒞.A, ∀ t X q, 𝒞.HasFibre N t X q → f X q = t a

def supNorm {𝕜 : Type} [NormedField 𝕜] (ι : Qbar →+* 𝕜) (f : Rule g P) : ℝ≥0∞ :=
  ⨆ X : MarkedCurve g P, ⨅ (q : X.Frame) (_ : q.InUnitBall ι), ‖ι (f X q)‖ₑ

def IsCuspForm (k : ℕ) (f : Rule g P) : Prop :=
  HasWeight k f ∧ (∃ N, IsRegularAtLevel N f) ∧ ∀ ι : Qbar →+* ℂ, supNorm ι f < ∞

variable (g P) in
def cuspForms (k : ℕ) : Submodule Qbar (Rule g P) := .span Qbar {f | IsCuspForm k f}

def IsTranslate (α : P ≃ₜ* P) (σ : Qbar ≃+* Qbar) (f f' : Rule g P) : Prop :=
  ∀ (X Y : MarkedCurve g P) e (q : X.Frame) (q' : Y.Frame), X.Induces Y e α σ → q'.x = e q.x →
    q'.u = e ∘ q.u → f' Y q' = σ (f X q)

variable (g P) in
abbrev Functional (k : ℕ) := cuspForms g P k →ₗ[Qbar] Qbar

namespace Functional
variable {k : ℕ} (Λ : Functional g P k)

def NormLE {𝕜 : Type} [NormedField 𝕜] (ι : Qbar →+* 𝕜) (c : ℝ) : Prop :=
  ∀ f, ‖ι (Λ f)‖ₑ ≤ .ofReal c * supNorm ι f.1

def IsBounded : Prop :=
  ∃ (c : ℝ) (S : Finset ℕ), (∀ ι : Qbar →+* ℂ, Λ.NormLE ι c) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]), Λ.NormLE ι (if ℓ ∈ S then c else 1)

def LocalHeightLE {𝕜 : Type} [NormedField 𝕜] (ι : Qbar →+* 𝕜) (h : ℝ) : Prop :=
  letI := borel (AnabelianReciprocityLaw.GaloisGroup ℚ)
  ∃ (μ : Measure (AnabelianReciprocityLaw.GaloisGroup ℚ)) (c : AnabelianReciprocityLaw.GaloisGroup ℚ → ℝ), IsProbabilityMeasure μ ∧
    μ.IsMulLeftInvariant ∧ 0 ≤ c ∧ Integrable c μ ∧ ∫ τ, c τ ∂μ ≤ h ∧
    ∀ᵐ τ ∂μ, Λ.NormLE (ι.comp τ.toRingEquiv.toRingHom) (Real.exp (c τ))

def HasFiniteHeight : Prop :=
  (∃ (ι : Qbar →+* ℂ) (h : ℝ), Λ.LocalHeightLE ι h) ∧ ∃ h : ℕ → ℝ, Summable h ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ ι : Qbar →+* ℂ_[ℓ], Λ.LocalHeightLE ι (h ℓ)

def TranslatesTo (α : P ≃ₜ* P) (σ : Qbar ≃+* Qbar) (Λ' : Functional g P k) : Prop :=
  ∀ f f' : cuspForms g P k, IsTranslate α σ f.1 f'.1 → Λ' f' = σ (Λ f)

end Functional

def evaluation (k : ℕ) (X : MarkedCurve g P) (q : X.Frame) : Functional g P k where
  toFun f := f.1 X q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P) in
def summand (k : ℕ) (C : CurveClass g) : Submodule Qbar (Functional g P k) :=
  .span Qbar {Λ | ∃ (X : MarkedCurve g P) (q : X.Frame), Quot.mk _ X.toCurve = C ∧ Λ = evaluation k X q}

variable (P) in
structure OuterAction (K : Type) [Field K] [Algebra K Qbar] where
  toFun : (Qbar ≃ₐ[K] Qbar) → P ≃ₜ* P
  mul : ∀ σ τ, ∃ δ : P, ∀ γ, toFun (σ * τ) γ = δ * toFun σ (toFun τ γ) * δ⁻¹
  continuous : ∀ N : OpenNormalSubgroup P, ∀ᶠ σ in 𝓝 1, ∃ δ : P, ∀ γ, (δ * γ * δ⁻¹)⁻¹ * toFun σ γ ∈ N

namespace OuterAction
variable {K : Type} [Field K] [Algebra K Qbar] (Φ : OuterAction P K)

def IsCurve (g : ℕ) : Prop :=
  ∃ (X : MarkedCurve g P) (F₀ : Subfield X.F),
    (∀ c, algebraMap Qbar X.F c ∈ F₀ ↔ c ∈ Set.range (algebraMap K Qbar)) ∧
    adjoin Qbar (F₀ : Set X.F) = ⊤ ∧
    ∀ σ, ∃ e : X.F ≃+* X.F, (∀ y ∈ F₀, e y = y) ∧ X.Induces X e (Φ.toFun σ) σ.toRingEquiv

def forms (g k : ℕ) : Set (Functional g P k) :=
  {Λ | Λ.IsBounded ∧ ∀ σ, Λ.TranslatesTo (Φ.toFun σ) σ.toRingEquiv Λ}

end OuterAction
end MainClauses.AnabelianReciprocity.Forms

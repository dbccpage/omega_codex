import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ValueAtZero
set_option autoImplicit false
open NumberField Matrix Filter MeasureTheory ArtinSoluble ArtinSoluble.Z Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.HeckeEigenStandardLevel
open ArtinGalois.Z

def trm {K : Type} [Field K] [NumberField K] {N : ℕ} (w : RamanujanSelberg.Pl K)
    (f : Matrix (Fin N) (Fin N) (w.adicCompletion K) → ℂ) (e : ℝ) (h : GL (Fin N) (w.adicCompletion K) → ℂ) (s : ℂ)
    (g : GL (Fin N) (w.adicCompletion K)) : ℂ :=
  f g.val * ((‖g.val.det‖ ^ e : ℝ) : ℂ) * h g * ((‖g.val.det‖ : ℝ) : ℂ) ^ s

def ser {K : Type} [Field K] [NumberField K] {N : ℕ} (w : RamanujanSelberg.Pl K) (J : Subgroup (GL (Fin N) (w.adicCompletion K)))
    (f : Matrix (Fin N) (Fin N) (w.adicCompletion K) → ℂ) (e : ℝ) (h : GL (Fin N) (w.adicCompletion K) → ℂ) (s : ℂ)
    (g : GL (Fin N) (w.adicCompletion K) ⧸ J) : ℂ :=
  trm w f e h s g.out

def intg {K : Type} [Field K] [NumberField K] {N : ℕ} (w : RamanujanSelberg.Pl K) (l : Matrix (Fin N) (Fin N) (w.adicCompletion K)) : ℂ :=
  if ∀ i j, ‖l i j‖ ≤ 1 then 1 else 0

def DoubleCosetEulerProduct : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (Λ : Lvl X)
    (F : ∀ w : RamanujanSelberg.Pl K, GL (Fin N) (w.adicCompletion K) → ℂ) (s : ℂ),
    (∀ w g, ∀ j ∈ Λ.J w, F w (g * j) = F w g) → (∀ w ∉ Λ.S, F w 1 = 1) →
    (∀ w, Summable fun g : GL (Fin N) (w.adicCompletion K) ⧸ Λ.J w =>
      ‖F w g.out * ((‖g.out.val.det‖ : ℝ) : ℂ) ^ s‖) →
    Summable (fun w : RamanujanSelberg.Pl K => ∑' g : GL (Fin N) (w.adicCompletion K) ⧸ Λ.J w,
      if g.out ∈ Λ.J w then 0 else ‖F w g.out * ((‖g.out.val.det‖ : ℝ) : ℂ) ^ s‖) →
    ∃ P, HasProd (fun w : {w : RamanujanSelberg.Pl K // w ∉ Λ.S} => ∑' g : GL (Fin N) (w.1.adicCompletion K) ⧸ Λ.J w.1,
        F w.1 g.out * ((‖g.out.val.det‖ : ℝ) : ℂ) ^ s) P ∧
      HasSum (fun c : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U => (Setup.adet c.out : ℂ) ^ s * ∏ᶠ w,
          ∑ᶠ g ∈ MulAction.orbit (Λ.J w) ((cpt w c.out : GL (Fin N) (w.adicCompletion K)) : _ ⧸ Λ.J w), F w g.out)
        ((∏ w ∈ Λ.S, ∑' g : GL (Fin N) (w.adicCompletion K) ⧸ Λ.J w, F w g.out * ((‖g.out.val.det‖ : ℝ) : ℂ) ^ s) * P)

def LvlFacts : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (Λ : Lvl X),
  (∀ w, IsOpen (Λ.J w : Set (GL (Fin N) (w.adicCompletion K)))) ∧ ∀ w, (Λ.J w).relIndex (Λ.J₀ w) ≠ 0

def SphSer : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r →
  (∀ w : RamanujanSelberg.Pl K, Summable fun g : GL (Fin N) (w.adicCompletion K) ⧸ RamanujanSelberg.KO w N =>
      (intg w g.out.val).re * ‖g.out.val.det‖ ^ r) ∧
  Summable fun w : RamanujanSelberg.Pl K => ∑' g : GL (Fin N) (w.adicCompletion K) ⧸ RamanujanSelberg.KO w N,
      if g.out ∈ RamanujanSelberg.KO w N then 0 else (intg w g.out.val).re * ‖g.out.val.det‖ ^ r

def LocUnr : Prop := GodementJacquetGeneric → ArtinGalois.AutZ.GodementJacquetUnramified → LocalCorrespondence.LLC → ArtinGalois.ZZ.LocWell → ∀ (π' : Form) (w : RamanujanSelberg.Pl π'.K)
    (σ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) π'.f.n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (a : σ.V) (b : τ.V),
  ArtinGalois.ZZ.IsOverTotallyComplexField π' → σ.Generic → (∀ x ε y V, LocalCorrespondence.IsLocalLanglandsData x ε y → π'.IsPar w V → (y _ _ σ).Iso V) → B ≠ 0 →
  (∀ g x y, B (σ.π g x) (τ.π g y) = B x y) → (∀ g ∈ RamanujanSelberg.KO w π'.f.n, σ.π g a = a ∧ τ.π g b = b) → B a b = 1 →
  (∀ g, ‖B (σ.π g a) b‖ ≤ 1) → ∀ r : ℝ,
  (Summable fun g : GL (Fin π'.f.n) (w.adicCompletion π'.K) ⧸ RamanujanSelberg.KO w π'.f.n =>
    (intg w g.out.val).re * ‖g.out.val.det‖ ^ r) →
  ∀ s : ℂ, r < ((π'.N : ℝ) - 1) / 2 + π'.x + s.re →
  HasSum (ser w (RamanujanSelberg.KO w π'.f.n) (intg w) (((π'.N : ℝ) - 1) / 2 + π'.x) (fun g => B (σ.π g a) b) s)
    ((π'.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)))⁻¹

def StandardCharacterSelfDualMeasure : Prop := ∀ (K : Type) [Field K] [NumberField K] (w : RamanujanSelberg.Pl K), ∃ D : LocalCorrespondence.Ms (LocalCorrespondence.lf w), IsStdPsi w D.ψ
def LocalSeriesFunctionalEquation : Prop := StandardCharacterSelfDualMeasure → GodementJacquetGeneric → ArtinGalois.AutZ.GodementJacquetUnramified → LocalCorrespondence.LLC → ArtinGalois.ZZ.LocWell → ∀ (π' : Form) (w : RamanujanSelberg.Pl π'.K)
    (J J₀ : Subgroup (GL (Fin π'.f.n) (w.adicCompletion π'.K))) (κ : GL (Fin π'.f.n) (w.adicCompletion π'.K) → ℂˣ)
    (f : Matrix (Fin π'.f.n) (Fin π'.f.n) (w.adicCompletion π'.K) → ℂ)
    (σ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) π'.f.n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (a : σ.V) (b : τ.V),
  ArtinGalois.ZZ.IsOverTotallyComplexField π' → J ≤ J₀ → J₀ ≤ RamanujanSelberg.KO w π'.f.n → IsOpen (J : Set (GL (Fin π'.f.n) (w.adicCompletion π'.K))) →
  (∀ g ∈ J₀, ∀ g' ∈ J₀, κ (g * g') = κ g * κ g') → (∀ g ∈ J, κ g = 1) →
  IsLocallyConstant f → HasCompactSupport f → (∀ g ∈ J, ∀ l, f (l * g.val) = f l ∧ f (g.val * l) = f l) →
  (∀ D : LocalCorrespondence.Ms (LocalCorrespondence.lf w), IsStdPsi w D.ψ → ∀ l, (∀ g ∈ J₀, g.val = l → ArtinGalois.AutZ.godementJacquetFourier D f l = (κ g : ℂ)⁻¹) ∧
    ((∀ g ∈ J₀, g.val ≠ l) → ArtinGalois.AutZ.godementJacquetFourier D f l = 0)) →
  σ.Generic → (∀ x ε y V, LocalCorrespondence.IsLocalLanglandsData x ε y → π'.IsPar w V → (y _ _ σ).Iso V) → B ≠ 0 →
  (∀ g x y, B (σ.π g x) (τ.π g y) = B x y) → (∀ g ∈ J₀, (κ g : ℂ) • σ.π g a = a ∧ τ.π g b = (κ g : ℂ) • b) →
  ∃ c : ℝ, ∀ s : ℂ, c < s.re →
    (Summable fun g => ‖ser w J f (((π'.N : ℝ) - 1) / 2 + π'.x) (fun g => B (σ.π g a) b) s g‖) ∧
    HasSum (ser w J f (((π'.N : ℝ) - 1) / 2 + π'.x) (fun g => B (σ.π g a) b) s)
      ((J.relIndex J₀ : ℂ) * B a b * (π'.gamma w s)⁻¹)

def LocalSeriesFiniteSum : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (w : RamanujanSelberg.Pl K)
    (J J₀ : Subgroup (GL (Fin N) (w.adicCompletion K))) (κ : GL (Fin N) (w.adicCompletion K) → ℂˣ)
    (f : Matrix (Fin N) (Fin N) (w.adicCompletion K) → ℂ) (e : ℝ) (h : GL (Fin N) (w.adicCompletion K) → ℂ),
  J ≤ J₀ → J₀ ≤ RamanujanSelberg.KO w N → J.relIndex J₀ ≠ 0 →
  (∀ g ∈ J₀, ∀ g' ∈ J₀, κ (g * g') = κ g * κ g') → (∀ g ∈ J, κ g = 1) →
  (∀ l, (∀ g ∈ J₀, g.val = l → f l = κ g) ∧ ((∀ g ∈ J₀, g.val ≠ l) → f l = 0)) →
  (∀ g ∈ J₀, h g = (κ g : ℂ)⁻¹ * h 1) → ∀ s : ℂ,
  (Summable fun g => ‖ser w J f e h s g‖) ∧ HasSum (ser w J f e h s) ((J.relIndex J₀ : ℂ) * h 1)

def S4J : Prop := StandardCharacterSelfDualMeasure → DoubleCosetEulerProduct → SphSer → LocUnr → LocalSeriesFunctionalEquation → S4N
end ArtinGalois.HeckeEigenStandardLevel

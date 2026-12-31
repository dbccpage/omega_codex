import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.SimplicialCycles
import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GodementJacquet
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
set_option autoImplicit false
open NumberField Matrix Filter MeasureTheory ArtinSoluble ArtinSoluble.Z Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.Z
structure Lvl {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) where
  S : Finset (RamanujanSelberg.Pl K)
  J : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin N) (w.adicCompletion K))
  J₀ : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin N) (w.adicCompletion K))
  U₀ : Subgroup (FiniteAdelicGeneralLinear₂ K N)
  le : ∀ w, J w ≤ J₀ w ∧ J₀ w ≤ RamanujanSelberg.KO w N
  max : ∀ w ∉ S, J w = RamanujanSelberg.KO w N
  mem : ∀ g, g ∈ X.U ↔ ∀ w, cpt w g ∈ J w
  mem₀ : ∀ g, g ∈ U₀ ↔ ∀ w, cpt w g ∈ J₀ w
  κ : FiniteAdelicGeneralLinear₂ K N → ℂˣ
  mul : ∀ u ∈ U₀, ∀ u' ∈ U₀, κ (u * u') = κ u * κ u'
  one : ∀ u ∈ X.U, κ u = 1
namespace Lvl
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} (Λ : Lvl X)
def Iso (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) : Prop := ∀ u ∈ Λ.U₀, ∀ x ∈ X.cone, ∀ a,
  η x (a * u) = (Λ.κ u : ℂ)⁻¹ • η x a ∧ η' x (a * u) = (Λ.κ u : ℂ) • η' x a
structure Prod (φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ)
    (f : ∀ w : RamanujanSelberg.Pl K, Matrix (Fin N) (Fin N) (w.adicCompletion K) → ℂ) : Prop where
  prod : ∀ y, φ y = ∏ᶠ w, f w (Matrix.of fun a b => y a b w)
  schwartzBruhat : ∀ w, IsLocallyConstant (f w) ∧ HasCompactSupport (f w)
  sph : ∀ w ∉ Λ.S, f w = fun l => if ∀ a b, ‖l a b‖ ≤ 1 then 1 else 0
  inv : ∀ w, ∀ g ∈ Λ.J w, ∀ l, f w (l * g.val) = f w l ∧ f w (g.val * l) = f w l
def Std (T : Set (RamanujanSelberg.Pl K)) (f : ∀ w : RamanujanSelberg.Pl K, Matrix (Fin N) (Fin N) (w.adicCompletion K) → ℂ) : Prop := ∀ w ∈ Λ.S,
  (w ∉ T → ∀ l, (∀ g ∈ Λ.J₀ w, g.val = l → f w l = Λ.κ (finitePlaceInclusion₂ w g)) ∧ ((∀ g ∈ Λ.J₀ w, g.val ≠ l) → f w l = 0)) ∧
  (w ∈ T → ∀ D : LocalCorrespondence.Ms (LocalCorrespondence.lf w), IsStdPsi w D.ψ → ∀ l, (∀ g ∈ Λ.J₀ w, g.val = l →
    AutZ.godementJacquetFourier D (f w) l = (Λ.κ (finitePlaceInclusion₂ w g) : ℂ)⁻¹) ∧ ((∀ g ∈ Λ.J₀ w, g.val ≠ l) → AutZ.godementJacquetFourier D (f w) l = 0))
end Lvl
def Cls (π' : Form) (X : Setup π'.K π'.f.n) (S : Finset (RamanujanSelberg.Pl π'.K)) (D : Set X.Z) (η : X.ValuedDifferentialForm X.q) : Prop :=
  (∀ σ, π'.weights σ = Finset.univ.image (X.k σ)) ∧ 4 * X.q = π'.N * (π'.N - 1) * Module.finrank ℚ π'.K ∧
  ∀ w ∉ S, ∀ j ≤ π'.N, ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ η', X.Closed true η' → X.pair D η' (fun x a =>
      ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w π'.f.n) ((RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin π'.f.n) (w.adicCompletion π'.K)) : _ ⧸ RamanujanSelberg.KO w π'.f.n),
        η x (a * finitePlaceInclusion₂ w h.out)) =
    (-1) ^ j * (RamanujanSelberg.q w : ℂ) ^ ((j * (π'.N - j) / 2 : ℕ) - (j * ((π'.N - 1) / 2) : ℕ) : ℤ) * (π'.euler w).coeff j * X.pair D η' η
def MatCo (π' : Form) (X : Setup π'.K π'.f.n) (Λ : Lvl X) (D : Set X.Z) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) : Prop :=
  ∃ (σ τ : ∀ w, LocalCorrespondence.Irr (LocalCorrespondence.lf w) π'.f.n) (B : ∀ w, (σ w).V →ₗ[ℂ] (τ w).V →ₗ[ℂ] ℂ) (r : ℕ) (a : Fin r → ∀ w, (σ w).V)
    (b : Fin r → ∀ w, (τ w).V), (∀ w, (σ w).Generic ∧ (∀ x ε y V, LocalCorrespondence.IsLocalLanglandsData x ε y → π'.IsPar w V → (y _ _ (σ w)).Iso V) ∧
      B w ≠ 0 ∧ ∀ g x y, B w ((σ w).π g x) ((τ w).π g y) = B w x y) ∧
    (∀ i w, ∀ g ∈ Λ.J₀ w, (Λ.κ (finitePlaceInclusion₂ w g) : ℂ) • (σ w).π g (a i w) = a i w ∧ (τ w).π g (b i w) = (Λ.κ (finitePlaceInclusion₂ w g) : ℂ) • b i w) ∧
    (∀ i, ∀ w ∉ Λ.S, B w (a i w) (b i w) = 1) ∧
    (∀ i w, ∃ M : ℝ, (w ∉ Λ.S → M = 1) ∧ ∀ g, ‖B w ((σ w).π g (a i w)) (b i w)‖ ≤ M) ∧
    X.pair D η' η = ∑ i, ∏ w ∈ Λ.S, B w (a i w) (b i w) ∧
    ∀ φ f c, Λ.Prod φ f → X.pair D η' (X.conv φ c η) = ∑ i, ∏ᶠ w,
      ∑ᶠ g ∈ MulAction.orbit (Λ.J w) ((cpt w c.out : GL (Fin π'.f.n) (w.adicCompletion π'.K)) : _ ⧸ Λ.J w),
        f w g.out.val * ((‖g.out.val.det‖ ^ (((π'.N : ℝ) - 1) / 2 + π'.x) : ℝ) : ℂ) * B w ((σ w).π g.out (a i w)) (b i w)
def McIn : Prop := ∀ (π' : Form) (X : Setup π'.K π'.f.n) (Λ : Lvl X) D η' η, X.IsStrictFundamentalDomain D → X.Closed true η' →
  X.Closed false η → Λ.Iso η' η → Cls π' X Λ.S D η → MatCo π' X Λ D η' η
def CptIn : Prop := ∀ (π' : Form) (X : Setup π'.K π'.f.n) (Λ : Lvl X) D (η : X.ValuedDifferentialForm X.q), X.IsStrictFundamentalDomain D → X.Closed0 false η →
  Cls π' X Λ.S D η → (∀ u ∈ Λ.U₀, ∀ x ∈ X.cone, ∀ a, η x (a * u) = (Λ.κ u : ℂ)⁻¹ • η x a) →
  ∃ η₀, X.Closed false η₀ ∧ (∀ u ∈ Λ.U₀, ∀ x ∈ X.cone, ∀ a, η₀ x (a * u) = (Λ.κ u : ℂ)⁻¹ • η₀ x a) ∧
    ∀ η', X.Closed true η' → X.pair D η' η₀ = X.pair D η' η
def S4 : Prop := ∀ (π' : Form) (X : Setup π'.K π'.f.n) (Λ : Lvl X) D η' η φ f (S T : Set QPlace) b, MatCo π' X Λ D η' η →
  Λ.Prod φ f → π'.pl '' S = Λ.S → T ⊆ S → Λ.Std (π'.pl '' T) f → π'.IsBracket S T b → ∃ r : ℝ, ∀ s : ℂ, r < s.re →
  HasSum (fun c => (Setup.adet c.out : ℂ) ^ s * X.pair D η' (X.conv φ c η)) (X.U.relIndex Λ.U₀ * b s * X.pair D η' η)
def S4N : Prop := GodementJacquetGeneric → AutZ.GodementJacquetUnramified → LocalCorrespondence.LLC → ZZ.LocWell → S4
def S5 : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (N : ℕ) (X₀ : Setup K N), ∃ ε : ℤˣ, ∀ (π' : Form)
  (X : Setup π'.K π'.f.n) (Λ : Lvl X) D η' η φ f (S T : Set QPlace) b, π'.K = K → π'.f.n = N → HEq X.Φ X₀.Φ → X.q = X₀.q →
  X.q' = X₀.q' → HEq X.b₀ X₀.b₀ → HEq X.b₂ X₀.b₂ → X.IsStrictFundamentalDomain D → X.Closed true η' → X.Closed false η → Λ.Iso η' η →
  Cls π' X Λ.S D η → Λ.Prod φ f → π'.pl '' S = Λ.S → T ⊆ S → Λ.Std (π'.pl '' T) f → π'.IsBracket S T b →
  X.ZetaIntegral D φ η' η 0 = ((ε : ℤ) : ℂ) * X.gam 0 * X.U.relIndex Λ.U₀ * b 0 * X.pair D η' η
def S5N : Prop := P4 → McIn → S4 → S5
end ArtinGalois.Z

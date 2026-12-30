import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section cyc
variable {F : Type} [Field F] [NumberField F]
def TwPow (f g η : RamanujanSelberg.Form F) (j : ℕ) : Prop := η.n = 1 ∧ f.n = g.n ∧
  ∀ᶠ v in cofinite, ∀ (a : Multiset ℂ) (c : ℂ), RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.Sat v η.φ {c} → RamanujanSelberg.Sat v g.φ (a.map (· * c ^ j))
def one {K : Type} [Field K] [NumberField K] (P : RamanujanSelberg.Form K) : RamanujanSelberg.RealIsobaricSum K := ⟨1, fun _ => P, fun _ => 0⟩
def IsChar {K : Type} [Field K] [NumberField K] [Algebra F K] (η : RamanujanSelberg.Form F) : Prop :=
  η.n = 1 ∧ ∀ᶠ v in cofinite, ∀ c : ℂ, RamanujanSelberg.Sat v η.φ {c} →
    c ^ Module.finrank F K = 1 ∧ (c = 1 ↔ {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}.ncard = Module.finrank F K)
def CyclicPrimeBaseChange : Prop := AllExt fun F K _ _ _ _ _ => IsGalois F K → (Module.finrank F K).Prime →
  ∀ η : RamanujanSelberg.Form F, IsChar (K := K) η →
  (∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, IsExactBaseChange f S ∧ (S.r = 1 ↔ ¬ TwPow f f η 1)) ∧
  (∀ P : RamanujanSelberg.Form K, Sph P.φ → ArtinGalois.LocalGlobalCompatibilityInputs.Inv F (cuspFormDatum P) →
    (∃ f : RamanujanSelberg.Form F, Sph f.φ ∧ IsExactBaseChange f (one P)) ∧
    ∀ f f' : RamanujanSelberg.Form F, Sph f.φ → Sph f'.φ → IsExactBaseChange f (one P) → IsExactBaseChange f' (one P) → ∃ j, TwPow f f' η j) ∧
  (∀ P : RamanujanSelberg.Form K, Sph P.φ → ¬ ArtinGalois.LocalGlobalCompatibilityInputs.Inv F (cuspFormDatum P) → ∃ f : RamanujanSelberg.Form F, Sph f.φ ∧ ExInd P (one f))
end cyc
end ArtinGalois.CyclicBaseChangeInputs

namespace ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)
open scoped Matrix
section jac
variable {x : LocalCorrespondence.LF} {n : ℕ}
open LocalCorrespondence.LF
def JacquetKernel (σ : LocalCorrespondence.Irr x n) (i : ℕ) : Submodule ℂ σ.V :=
  Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk n i → x.K) (a : σ.V), c = σ.π (RamanujanSelberg.uni u) a - a}
abbrev Jac (σ : LocalCorrespondence.Irr x n) (i : ℕ) : Type := σ.V ⧸ JacquetKernel σ i
def IsLev (i : ℕ) (g : GL (Fin n) x.K) : Prop := ∀ a b : Fin n, (a.val < i ↔ ¬ b.val < i) → g.val a b = 0
def secondBlockDet (i : ℕ) (g : GL (Fin n) x.K) : x.K :=
  (g.val.submatrix (fun j : {a : Fin n // i ≤ a.val} => j.1) (fun j : {a : Fin n // i ≤ a.val} => j.1)).det
def IntegralLeviSubgroup (i : ℕ) : Subgroup (GL (Fin n) x.K) := Subgroup.closure {g | IsLev i g ∧ g ∈ RamanujanSelberg.KO x.v n}
def IsChi (c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) : Prop := RamanujanSelberg.Unif x.v ϖ ∧ χ ϖ = 1 ∧
  ∀ u : x.K, Valued.v (u - 1) ≤ Valued.v ((ϖ : x.K) ^ c) → χ u = 1
def JacquetModuleEigenspace (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ) : Submodule ℂ (Jac σ i) := Submodule.span ℂ
  {y | ∃ a : σ.V, Submodule.Quotient.mk a = y ∧
    ∀ l ∈ IntegralLeviSubgroup (x := x) (n := n) i, (Submodule.Quotient.mk (σ.π l a) : Jac σ i) = χ (secondBlockDet i l) • Submodule.Quotient.mk a}
def hk (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ) (l : GL (Fin n) x.K) (a : σ.V) : Jac σ i :=
  ∑ᶠ h ∈ MulAction.orbit (IntegralLeviSubgroup (x := x) (n := n) i) (l : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i),
    (χ (secondBlockDet i (Quotient.out h)))⁻¹ • (Submodule.Quotient.mk (σ.π (Quotient.out h) a) : Jac σ i)
def diagonalGL₂ (d : Fin n → x.Kˣ) : GL (Fin n) x.K :=
  ⟨Matrix.diagonal fun a => (d a : x.K), Matrix.diagonal fun a => ((d a)⁻¹ : x.Kˣ), by simp, by simp⟩
def lp (j : ℕ) (ϖ : x.Kˣ) : GL (Fin n) x.K := diagonalGL₂ fun a => if a.val < j then ϖ else 1
def lm (i j : ℕ) (ϖ : x.Kˣ) : GL (Fin n) x.K := diagonalGL₂ fun a => if i ≤ a.val ∧ a.val < i + j then ϖ else 1

structure Dec (V : WD x n) where
  ι : Type
  [fι : Fintype ι]
  U : ι → Submodule ℂ (Fin n → ℂ)
  indep : iSupIndep U
  top : ⨆ s, U s = ⊤
  stab : ∀ s w y, y ∈ U s → V.ρ w *ᵥ y ∈ U s
  stabN : ∀ s y, y ∈ U s → V.N *ᵥ y ∈ U s
  indec : ∀ s (A B : Submodule ℂ (Fin n → ℂ)), (∀ w y, y ∈ A → V.ρ w *ᵥ y ∈ A) → (∀ y, y ∈ A → V.N *ᵥ y ∈ A) →
    (∀ w y, y ∈ B → V.ρ w *ᵥ y ∈ B) → (∀ y, y ∈ B → V.N *ᵥ y ∈ B) → A ⊔ B = U s → A ⊓ B = ⊥ → A = ⊥ ∨ B = ⊥
instance {V : WD x n} (d : Dec V) : Fintype d.ι := d.fι
def Dec.ker {V : WD x n} (d : Dec V) (s : d.ι) (k : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  d.U s ⊓ LinearMap.ker ((V.N ^ k).mulVecLin)
def IsRelevantOrbit (a : LocalCorrespondence.ArtinMapFamily) {V : WD x n} (d : Dec V) (i : ℕ) (χ : x.K →*₀ ℂ) (c : d.ι → ℕ) : Prop :=
  ∑ s, c s = i ∧ ∀ s, c s ≤ Module.finrank ℂ (d.U s) ∧
    (0 < c s → c s = 1 ∧ Module.finrank ℂ (d.ker s 1) = 1 ∧ ∀ w y, deg w = 0 → y ∈ d.ker s 1 → V.ρ w *ᵥ y = y) ∧
    (c s < Module.finrank ℂ (d.U s) → Module.finrank ℂ (d.U s) = c s + 1 ∧
      ∀ w y, deg w = 0 → y ∈ d.U s → V.ρ w *ᵥ y - χ (a x w : x.K) • y ∈ d.ker s (c s))
def IsFirstPieceValue {V : WD x n} (d : Dec V) (Φ : x.W) (c : d.ι → ℕ) (f : d.ι → ℂ) : Prop :=
  ∀ s, 0 < c s → ∃ y ∈ d.ker s 1, y ≠ 0 ∧ V.ρ Φ *ᵥ y = f s • y
def IsSecondPieceValue {V : WD x n} (d : Dec V) (Φ : x.W) (c : d.ι → ℕ) (f : d.ι → ℂ) : Prop :=
  ∀ s, c s < Module.finrank ℂ (d.U s) → ∃ y ∈ d.U s, y ∉ d.ker s (c s) ∧ V.ρ Φ *ᵥ y - f s • y ∈ d.ker s (c s)
def pieceValuesEsymm {V : WD x n} (d : Dec V) (c : d.ι → ℕ) (f : d.ι → ℂ) (j : ℕ) : ℂ :=
  ((Finset.univ.filter fun s => 0 < c s).val.map f).esymm j
def ej2 {V : WD x n} (d : Dec V) (c : d.ι → ℕ) (f : d.ι → ℂ) (j : ℕ) : ℂ :=
  ((Finset.univ.filter fun s => c s < Module.finrank ℂ (d.U s)).val.map f).esymm j

def JacCut : Prop := AllL fun a _ r => ∀ (x : LocalCorrespondence.LF) (n i : ℕ) (σ : LocalCorrespondence.Irr x n), σ.Generic → i ≤ n →
  ∀ (c0 : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ), IsChi c0 ϖ χ → ∀ Φ : x.W, (a x Φ : x.K) = ϖ →
  ∀ d : Dec (r x n σ), ∃ (m : ℕ) (cs : Fin m → d.ι → ℕ) (f1 f2 : Fin m → d.ι → ℂ) (b : Fin m → Jac σ i),
    Function.Injective cs ∧ (∀ k, IsRelevantOrbit a d i χ (cs k)) ∧ (∀ c, IsRelevantOrbit a d i χ c → ∃ k, cs k = c) ∧
    (∀ k, IsFirstPieceValue d Φ (cs k) (f1 k) ∧ IsSecondPieceValue d Φ (cs k) (f2 k)) ∧
    LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = JacquetModuleEigenspace σ i χ ∧
    (∀ j, 0 < j → j ≤ i → ∃ M : Matrix (Fin m) (Fin m) ℂ, M.BlockTriangular id ∧
      (∀ k, M k k = (Real.sqrt (x.q : ℝ) : ℂ) ^ (j * (i - j)) / (Real.sqrt (x.q : ℝ) : ℂ) ^ (j * (n - i)) *
        pieceValuesEsymm d (cs k) (f1 k) j) ∧
      ∀ k a0, Submodule.Quotient.mk a0 = b k → hk σ i χ (lp j ϖ) a0 = ∑ k', M k' k • b k') ∧
    (∀ j, 0 < j → j ≤ n - i → ∃ M : Matrix (Fin m) (Fin m) ℂ, M.BlockTriangular id ∧
      (∀ k, M k k = (Real.sqrt (x.q : ℝ) : ℂ) ^ (j * (n - i - j)) * (Real.sqrt (x.q : ℝ) : ℂ) ^ (j * i) *
        ej2 d (cs k) (f2 k) j) ∧
      ∀ k a0, Submodule.Quotient.mk a0 = b k → hk σ i χ (lm i j ϖ) a0 = ∑ k', M k' k • b k')

def Mono (ϖ : x.Kˣ) (g : GL (Fin n) x.K) : Prop :=
  ∃ (s : Equiv.Perm (Fin n)) (e : Fin n → ℤ), ∀ a b, g.val a b = if s b = a then ((ϖ ^ e b : x.Kˣ) : x.K) else 0
def J1 (i : ℕ) : Set (GL (Fin n) x.K) :=
  {g | g ∈ RamanujanSelberg.KO x.v n ∧ ∀ a b : Fin n, i ≤ a.val → b.val < i → Valued.v (g.val a b) < 1}
def Bruhat : Prop := ∀ (x : LocalCorrespondence.LF) (n i : ℕ) (ϖ : x.Kˣ), RamanujanSelberg.Unif x.v ϖ → ∀ J J' : Set (GL (Fin n) x.K),
  (J = RamanujanSelberg.KO x.v n ∨ J = J1 i) → (J' = RamanujanSelberg.KO x.v n ∨ J' = J1 i) →
  (∀ g, ∃ y u u', Mono ϖ y ∧ u ∈ J ∧ u' ∈ J' ∧ g = u' * y * u) ∧
  ∀ y y', Mono ϖ y → Mono ϖ y' → ((∃ u u', u ∈ J ∧ u' ∈ J' ∧ y' = u' * y * u) ↔
    ∃ u u', u ∈ J ∧ u' ∈ J' ∧ Mono ϖ u ∧ Mono ϖ u' ∧ y' = u' * y * u)
end jac
end ArtinGalois.CyclicBaseChangeInputs

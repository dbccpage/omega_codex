import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.PrincipalSeriesPairs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGalois.PrincipalSeriesJacquet
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (WD)
section defs
variable {x : LocalCorrespondence.LF} {n : ℕ}
def rr : Representation ℂ (GL (Fin n) x.K) (GL (Fin n) x.K → ℂ) where
  toFun g := { toFun := fun f y => f (y * g), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => funext fun y => by simp
  map_mul' g h := LinearMap.ext fun f => funext fun y => by simp [mul_assoc]
def cK (c : x.Kˣ →* ℂˣ) (t : x.K) : ℂ := if h : t ≠ 0 then ((c (Units.mk0 t h) : ℂˣ) : ℂ) else 0
def PS (C : Fin n → (x.Kˣ →* ℂˣ)) : Submodule ℂ (GL (Fin n) x.K → ℂ) := Submodule.span ℂ
  {f | IsOpen {k : GL (Fin n) x.K | ∀ g, f (g * k) = f g} ∧ ∀ b g : GL (Fin n) x.K, b.val.BlockTriangular id →
    f (b * g) = (∏ k : Fin n, cK (C k) (b.val k k) * (‖b.val k k‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2)) * f g}
def Stab (W : Submodule ℂ (GL (Fin n) x.K → ℂ)) : Prop := ∀ g, ∀ f ∈ W, rr (x := x) (n := n) g f ∈ W
def IsFac (W1 W2 : Submodule ℂ (GL (Fin n) x.K → ℂ)) (τ : LocalCorrespondence.Irr x n) : Prop :=
  W1 ≤ W2 ∧ Stab W1 ∧ Stab W2 ∧ ∃ T : (GL (Fin n) x.K → ℂ) →ₗ[ℂ] τ.V, T '' (W2 : Set (GL (Fin n) x.K → ℂ)) = Set.univ ∧
    (∀ f ∈ W2, T f = 0 ↔ f ∈ W1) ∧ ∀ g, ∀ f ∈ W2, T (rr g f) = τ.π g (T f)
def Con (C : Fin n → (x.Kˣ →* ℂˣ)) (τ : LocalCorrespondence.Irr x n) : Prop :=
  ∃ W1 W2 : Submodule ℂ (GL (Fin n) x.K → ℂ), W2 ≤ PS C ∧ IsFac W1 W2 τ
def Comp (C : Fin n → (x.Kˣ →* ℂˣ)) (m : ℕ) (τ : Fin m → LocalCorrespondence.Irr x n) : Prop :=
  ∃ W : Fin (m + 1) → Submodule ℂ (GL (Fin n) x.K → ℂ), W 0 = ⊥ ∧ W (Fin.last m) = PS C ∧
    ∀ k : Fin m, IsFac (W k.castSucc) (W k.succ) (τ k)
def Agree (A : x.K →*₀ ℂ) (c : x.Kˣ →* ℂˣ) : Prop := ∀ z : x.Kˣ, A (z : x.K) = ((c z : ℂˣ) : ℂ)
def IsConcatenationAlong {i : ℕ} (C : Fin n → (x.Kˣ →* ℂˣ)) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ)
    (e : Fin i ⊕ Fin (n - i) ≃ Fin n) : Prop :=
  (∀ k, Agree (A k) (C (e (.inl k)))) ∧ ∀ k, Agree (B k) (C (e (.inr k)))
def IsOrderingOfConcatenation {i : ℕ} (C : Fin n → (x.Kˣ →* ℂˣ)) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) : Prop :=
  ∃ e, IsConcatenationAlong C A B e
def ShuffleCount {i : ℕ} (C : Fin n → (x.Kˣ →* ℂˣ)) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) : ℕ :=
  Nat.card {S : Finset (Fin n) // ∃ e, IsConcatenationAlong C A B e ∧ S = Finset.univ.image fun k => e (.inl k)}
def ChU (a : LocalCorrespondence.ArtinMapFamily) (U : WD x 1) (c : x.Kˣ →* ℂˣ) : Prop := ∀ w, U.ρ w 0 0 = ((c (a x w) : ℂˣ) : ℂ)
end defs

def PrincipalSeriesCompositionCount : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (C : Fin n → (x.Kˣ →* ℂˣ)), ∃ (m : ℕ) (τ : Fin m → LocalCorrespondence.Irr x n), Comp C m τ ∧
  ∀ (i c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ), i ≤ n → 1 ≤ c → IsChi c ϖ χ →
    ∀ (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ), IsPair χ i A B →
      ∑ k, Module.finrank ℂ (JacquetGenEigenspace (τ k) ϖ χ i A B) = ShuffleCount C A B
def JordanHolderPrincipalSeries : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (C : Fin n → (x.Kˣ →* ℂˣ)) (m : ℕ) (τ : Fin m → LocalCorrespondence.Irr x n), Comp C m τ →
  (∀ (m' : ℕ) (τ' : Fin m' → LocalCorrespondence.Irr x n), Comp C m' τ' → ∃ p : Fin m ≃ Fin m', ∀ k, (τ k).Iso (τ' (p k))) ∧
  ∀ σ : LocalCorrespondence.Irr x n, Con C σ → ∃ k, (τ k).Iso σ
def GenEigenspaceDimIsoInvariant : Prop := ∀ (x : LocalCorrespondence.LF) (n i c : ℕ) (σ τ : LocalCorrespondence.Irr x n), σ.Iso τ → i ≤ n → 1 ≤ c → ∀ (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ),
  IsChi c ϖ χ → ∀ (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ),
    Module.finrank ℂ (JacquetGenEigenspace σ ϖ χ i A B) = Module.finrank ℂ (JacquetGenEigenspace τ ϖ χ i A B)
def SuppIn : Prop := ∀ (x : LocalCorrespondence.LF) (n i c : ℕ) (σ : LocalCorrespondence.Irr x n), σ.Generic → i ≤ n → 1 ≤ c → ∀ (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ),
  IsChi c ϖ χ → ∀ (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ), IsPair χ i A B → JacquetGenEigenspace σ ϖ χ i A B ≠ ⊥ →
    ∃ C : Fin n → (x.Kˣ →* ℂˣ), IsOrderingOfConcatenation C A B ∧ Con C σ
def LocalLanglandsPrincipalSeriesFactor : Prop := AllL fun a _ r => ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (C : Fin n → (x.Kˣ →* ℂˣ)), Con C σ →
  ∃ U : Fin n → WD x 1, WD.IsSum U 0 (forgetMonodromy (r x n σ)) ∧ ∀ k, ChU a (U k) (C k)
def GenericMonodromyZeroIsPrincipalSeries : Prop := AllL fun a _ r => ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n), σ.Generic → (r x n σ).N = 0 →
  ∀ C : Fin n → (x.Kˣ →* ℂˣ), (∃ U : Fin n → WD x 1, WD.IsSum U 0 (forgetMonodromy (r x n σ)) ∧ ∀ k, ChU a (U k) (C k)) →
    Comp C 1 fun _ => σ
def GenSphFull : Prop := ∀ (x : LocalCorrespondence.LF) (n i c : ℕ) (σ : LocalCorrespondence.Irr x n), σ.Generic → i ≤ n → 1 ≤ c →
  ∀ (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ), IsChi c ϖ χ → ∀ (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ), IsPair χ i A B →
    Apart ϖ i A B → ∀ C : Fin n → (x.Kˣ →* ℂˣ), IsOrderingOfConcatenation C A B → Con C σ → JacquetGenEigenspace σ ϖ χ i A B ≠ ⊥ → Comp C 1 fun _ => σ
def PrincipalSeriesMonodromyZero : Prop := AllL fun _ _ r => ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (C : Fin n → (x.Kˣ →* ℂˣ)),
  (Comp C 1 fun _ => σ) → (r x n σ).N = 0
def ShuffleCountEqOne : Prop := ∀ (x : LocalCorrespondence.LF) (n i c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ), i ≤ n → 1 ≤ c → IsChi c ϖ χ →
  ∀ (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ), IsPair χ i A B → Apart ϖ i A B →
    ∀ C : Fin n → (x.Kˣ →* ℂˣ), IsOrderingOfConcatenation C A B → ShuffleCount C A B = 1
def ShuffleCountPos : Prop := ∀ (x : LocalCorrespondence.LF) (n i : ℕ) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ)
  (C : Fin n → (x.Kˣ →* ℂˣ)), IsOrderingOfConcatenation C A B → 1 ≤ ShuffleCount C A B
def L4B : Prop := PrincipalSeriesCompositionCount → JordanHolderPrincipalSeries → GenEigenspaceDimIsoInvariant → SuppIn → LocalLanglandsPrincipalSeriesFactor → GenericMonodromyZeroIsPrincipalSeries → GenSphFull → PrincipalSeriesMonodromyZero → ShuffleCountEqOne → L4
def EigenspaceNeZeroOfShuffle : Prop := PrincipalSeriesCompositionCount → JordanHolderPrincipalSeries → GenEigenspaceDimIsoInvariant → GenericMonodromyZeroIsPrincipalSeries → ShuffleCountPos → PrincipalSeriesEigenspaceNeZero
end ArtinGalois.PrincipalSeriesJacquet

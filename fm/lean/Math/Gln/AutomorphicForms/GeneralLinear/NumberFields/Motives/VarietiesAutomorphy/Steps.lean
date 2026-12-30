import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.LefschetzSteps
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL1

open NumberField Filter MvPolynomial Matrix GaussianFoundations.Integers GaussianVarieties GaussianVarieties.Weil GaussianVarieties.Weil.Super
open GaussianCohomology.Weil (SmoothEquations)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
variable {K ι E : Type} [Field K] [NumberField K] [Fintype ι] [Field E] {P : Factor}

variable (K) in
abbrev Slot := (K →+* Qbar) × Bool

def Red (O : Subring Qbar) (r : Qbar → E) : Prop := ∃ h : O →+* E, ∀ a : O, h a = r a

def union {σ : Type} (e : Slot K × ι ≃ σ) (S : Set (MvPolynomial ι K)) : Set (MvPolynomial σ Qbar) :=
  {g | ∃ t t' i j, t ≠ t' ∧ g = X (e (t, i)) * X (e (t', j))} ∪ {g | ∃ (t : Slot K) (i : ι), ∃ f ∈ S, g = X (e (t, i)) * rename (fun j => e (t, j)) (MvPolynomial.map t.1 f)}

def St_union : Prop := ∀ (K : Type) [Field K] [NumberField K] (d c c' : ℕ) (e : Slot K × Fin (d + c + 1) ≃ Fin (d + c' + 1)) S, SmoothEquations S c → SmoothEquations (union e S) c'

def St_desc : Prop := ∀ (n c : ℕ) (T : Set (MvPolynomial (Fin n) Qbar)), SmoothEquations T c → (∀ σ : Qbar ≃+* Qbar, ∀ f ∈ T, MvPolynomial.map σ.toRingHom f ∈ T) →
  ∃ S : Set (MvPolynomial (Fin n) ℚ), SmoothEquations S c ∧ Ideal.span (MvPolynomial.map (algebraMap ℚ Qbar) '' S) = Ideal.span T

structure Model (S : Set (MvPolynomial ι (𝓞 K))) (P : Factor) (W : Matrix (Slot K × ι) P.Var Qbar) (C : Matrix P.Var (Slot K × ι) Qbar) : Prop where
  left : W * C = 1
  right : C * W = 1
  conj (σ : Qbar ≃+* Qbar) (τ ε i a) : σ (W ((τ, ε), i) a) = W ((σ.toRingHom.comp τ, ε), i) a
  points : ∃ s : Finset Qbar, ∀ (E : Type) [Field E] (O : Subring Qbar) (r : Qbar → E) (φ : (K →+* Qbar) → 𝓞 K →+* E), Red O r → (∀ a ∈ s, a ∈ O) → (∀ τ (a : 𝓞 K), φ τ a = r (τ a)) →
    ∀ z : P.Var → E, z ≠ 0 → ((∀ f ∈ P.eqs, aeval z f = 0) ↔
      ∃ t : Slot K, (∀ t' ≠ t, ∀ i, (W.map r *ᵥ z) (t', i) = 0) ∧ ∀ f ∈ S, eval₂ (φ t.1) (fun i => (W.map r *ᵥ z) (t, i)) f = 0)

def St_model : Prop := ∀ (K : Type) [Field K] [NumberField K] (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))),
  SmoothEquations (MvPolynomial.map (algebraMap (𝓞 K) K) '' S) c → ∃ P W C, P.d = d ∧ Model S P W C

def swapAt (W : Matrix (Slot K × ι) P.Var Qbar) (C : Matrix P.Var (Slot K × ι) Qbar) (U : Finset (K →+* Qbar)) : Matrix P.Var P.Var Qbar :=
  C * W.submatrix (fun x : Slot K × ι => ((x.1.1, xor x.1.2 (decide (x.1.1 ∈ U))), x.2)) id

def St_swap : Prop := ∀ (K ι : Type) [Field K] [NumberField K] [Fintype ι] (S : Set (MvPolynomial ι (𝓞 K))) P W C, Model S P W C → swapAt W C ∅ = 1 ∧ ∀ U, Stable P (swapAt W C U) ∧
  (∀ U', swapAt W C U * swapAt W C U' = swapAt W C (symmDiff U U')) ∧ ∀ σ : Qbar ≃+* Qbar, (swapAt W C U).map σ = swapAt W C (U.image σ.toRingHom.comp)

def fixedSolutionCount (S : Set (MvPolynomial ι (𝓞 K))) (φ : 𝓞 K →+* E) (q : ℕ) : ℕ := {x ∈ solutions S φ | ∃ c, ∀ i, x.rep i ^ q = c * x.rep i}.ncard

def St_count : Prop := ∀ (K ι : Type) [Field K] [NumberField K] [Fintype ι] (S : Set (MvPolynomial ι (𝓞 K))),
  ((∀ f ∈ S, ∃ n, f.IsHomogeneous n) → ∀ (p : Nat.Primes) (E : Type) [Field E] [Finite E] (φ : 𝓞 K →+* ZModAlgebraicClosure p) (φ' : 𝓞 K →+* E),
    RingHom.ker φ = RingHom.ker φ' → fixedSolutionCount S φ (Nat.card E) = (solutions S φ').ncard) ∧
  ∀ d v α β, CountsAt K d S v α → CountsAt K d S v β → ∀ j ≤ 2 * d, α j = β j

def St_ground : Prop := ∃ (_ : Ground) (Z : GaussianFoundations.Flow) (N : Cover Setting.Θ Z) (e : Z →ₜ* Setting.G), LanglandsGroupTheory.Equipped Setting.L ∧
  (∀ v, ∀ u ∈ N.act.periods v, Setting.Fixes (.ofAdd (Z.pos u), (e u)⁻¹) v) ∧
  ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Qbar), LanglandsGroupTheory.HasClassFields Setting.Θ (RayClassTheory.primeDiv Ground.matrices i)

open Setting Ground
variable [Ground]

abbrev mv (z : Z) (τ : K →+* Qbar) : K →+* Qbar := (gal z).toRingHom.comp τ

abbrev Over (i : K →+* Qbar) (x : PrimePlace L) (w : GaussianFoundations.Ideles.Place K) : Prop := Maass.Legs.Selects Θ.primes (RayClassTheory.primeDiv matrices i) x.1 x.2 w

structure At (s : Finset Qbar) (x : PrimePlace L × Z) (O : Subring Qbar) (r : Qbar → ZModAlgebraicClosure x.1.1) : Prop where
  acts : ActsAt x.1.2 O
  red : Red O r
  ker : ∀ a ∈ O, r a = 0 → ∃ c ∈ O, a = (x.1.1.1 : ℕ) * c
  raise : ∀ a ∈ s, ∀ j : ℕ, gal (x.2 ^ j) a ∈ O ∧ r (gal (x.2 ^ j) a) ^ x.1.1.1 ^ j = r a

def FrobeniusPlaceSelection : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Qbar) (s : Finset Qbar), ∀ᶠ x in Ground.frobenius, ∃ O r, At s x O r ∧
  ∃ φ : (K →+* Qbar) → 𝓞 K →+* ZModAlgebraicClosure x.1.1, (∀ τ (a : 𝓞 K), φ τ a = r (τ a)) ∧
    ∀ w, Over i x.1 w → ∀ k : ℕ, RingHom.ker (φ (mv (x.2 ^ k) i)) = w.asIdeal ∧ (mv (x.2 ^ k) i = i ↔ LanglandsGroupTheory.primeDegree w ∣ k)

def St_split : Prop := ∀ s : Finset Qbar, ∃ᶠ x in Ground.frobenius, ∀ a ∈ s, gal x.2 a = a

def St_meet : Prop := ∀ (P : Factor) M, Stable P M → ∃ s, ∀ x O r, At s x O r → M.map (gal x.2) = M → ∃ B, Meets x.1 M B ∧ B.map Int.cast = M.map r

def St_fix : Prop := ∀ (K ι : Type) [Field K] [NumberField K] [Fintype ι] (S : Set (MvPolynomial ι (𝓞 K))) P W C, (∀ f ∈ S, ∃ n, f.IsHomogeneous n) → Model S P W C →
  ∃ s, ∀ x O r (φ : (K →+* Qbar) → 𝓞 K →+* ZModAlgebraicClosure x.1.1), At s x O r → (∀ τ (a : 𝓞 K), φ τ a = r (τ a)) → ∀ U (B : Matrix P.Var P.Var ℤ), B.map Int.cast = (swapAt W C U).map r →
    ∀ n > 0, cardFixedPointsTwistedFrobenius P x.1.1 B n = 2 * ∑ τ with τ ∉ U ∧ mv (x.2 ^ n) τ = τ, fixedSolutionCount S (φ τ) (x.1.1.1 ^ n)

def rootsOn (z : Z) (V : Submodule ℂ (Coh P)) : Multiset ℂ := if h : ∀ y ∈ V, ac P z y ∈ V then ((ac P z).restrict h).charpoly.roots else 0

def St_part : Prop := ∀ (P : Factor) (e : Module.End ℂ (Coh P)) (z : Z), e * e = e → (∀ j, ∀ y ∈ dg P j, e y ∈ dg P j) → Commute e (ac P z) →
  (∀ j, ∀ a ∈ rootsOn z (dg P j ⊓ LinearMap.range e), ‖a‖ ^ 2 = modulus z ^ j) ∧
  (∀ n : ℕ, H.str (e * ac P (z ^ n)) = ∑ j ∈ Finset.range (2 * P.d + 1), (-1) ^ j * ((rootsOn z (dg P j ⊓ LinearMap.range e)).map (· ^ n)).sum) ∧
  (1 < modulus z → (∀ n : ℕ, 0 < n → H.str (e * ac P (z ^ n)) = 0) → e = 0)

def Component : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Qbar) (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))),
  SmoothEquations (MvPolynomial.map (algebraMap (𝓞 K) K) '' S) c → ∃ (P : Factor) (V : ℕ → Submodule ℂ (Coh P)), (∀ j, V j ≤ dg P j ∧ ∀ z, mv z i = i → ∀ y ∈ V j, ac P z y ∈ V j) ∧
    ∀ᶠ x in Ground.frobenius, ∀ w, Over i x.1 w → mv (x.2 ^ LanglandsGroupTheory.primeDegree w) i = i ∧ CountsAt K d S w fun j => rootsOn (x.2 ^ LanglandsGroupTheory.primeDegree w) (V j)

def St_comp : Prop := Lefschetz → St_model → St_swap → St_count → FrobeniusPlaceSelection → St_split → St_meet → St_fix → St_part → Component

end GeneralLinearForms.Link.VarietiesAutomorphy

def GeneralLinearForms.Link.VarietiesAutomorphy.St_rep : Prop := St_ground → St_count → (∀ [GaussianVarieties.Ground], Component) → GeneralLinearForms.Link.VarietiesAreParameters

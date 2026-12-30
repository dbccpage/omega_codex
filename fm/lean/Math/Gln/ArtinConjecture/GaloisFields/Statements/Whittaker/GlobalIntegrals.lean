import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.Shalika
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
noncomputable section
namespace ArtinGalois.GlobalWhittakerIntegral
section
variable (K : Type) [Field K] [NumberField K]
abbrev mA : Measure (RamanujanSelberg.Ad K) := Measure.addHaar
def AdelicFundamentalBox (ι : Type) : Set (ι → RamanujanSelberg.Ad K) := Set.univ.pi fun _ => GT.San.D0 K
def AdelicQuotientIntegral₂ {ι : Type} [Fintype ι] (f : (ι → RamanujanSelberg.Ad K) → ℂ) : ℂ :=
  ∫ x in AdelicFundamentalBox K ι, f x ∂(Measure.pi fun _ : ι => mA K)
variable {K}
def Per {ι : Type} (f : (ι → RamanujanSelberg.Ad K) → ℂ) : Prop :=
  ∀ (q : ι → K) x, f ((fun i => algebraMap K (RamanujanSelberg.Ad K) (q i)) + x) = f x
end
def NonDeg : Prop := ∀ (K : Type) [Field K] [NumberField K] (Ψ : AddChar (RamanujanSelberg.Ad K) Circle),
  ArtinGalois.F3G.IsAdeleClassAddChar Ψ → Ψ ≠ 1 → ∀ x : RamanujanSelberg.Ad K, (∀ y, Ψ (y * x) = 1) → x = 0
def AdelicFourierUniqueness₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (Ψ : AddChar (RamanujanSelberg.Ad K) Circle),
  ArtinGalois.F3G.IsAdeleClassAddChar Ψ → (∀ x : RamanujanSelberg.Ad K, (∀ y, Ψ (y * x) = 1) → x = 0) →
  ∀ (ι : Type) [Fintype ι] (f : (ι → RamanujanSelberg.Ad K) → ℂ), Continuous f → Per f →
  (∀ ξ : ι → K, AdelicQuotientIntegral₂ K (fun x => f x * (Ψ (-∑ i, algebraMap K (RamanujanSelberg.Ad K) (ξ i) * x i) : ℂ)) = 0) → f = 0
def ShearI : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [LinearOrder ι]
  (f : (ι → RamanujanSelberg.Ad K) → ℂ) (s : ι → (ι → RamanujanSelberg.Ad K) → RamanujanSelberg.Ad K), Continuous f → Per f →
  (∀ i, Continuous (s i)) → (∀ i x y, (∀ j, j < i → x j = y j) → s i x = s i y) →
  AdelicQuotientIntegral₂ K (fun x => f (x + fun i => s i x)) = AdelicQuotientIntegral₂ K f
def AdelicIntegralLinearInvariance₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι]
  (M : Matrix ι ι K), IsUnit M.det → ∀ f : (ι → RamanujanSelberg.Ad K) → ℂ, Continuous f → Per f →
  AdelicQuotientIntegral₂ K (fun x => f (fun i => ∑ j, algebraMap K (RamanujanSelberg.Ad K) (M i j) * x j)) = AdelicQuotientIntegral₂ K f
def AdelicQuotientIntegralBasics : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ (ι X : Type) [Fintype ι] [TopologicalSpace X] (F : (ι → RamanujanSelberg.Ad K) → X → ℂ),
    Continuous (Function.uncurry F) → Continuous fun g => AdelicQuotientIntegral₂ K fun x => F x g) ∧
  (∀ (ι : Type) [Fintype ι] (f g : (ι → RamanujanSelberg.Ad K) → ℂ), Continuous f → Continuous g →
    AdelicQuotientIntegral₂ K (fun x => f x + g x) = AdelicQuotientIntegral₂ K f + AdelicQuotientIntegral₂ K g) ∧
  (∀ (ι κ₁ κ₂ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] (e : ι ≃ κ₁ ⊕ κ₂) (f : (ι → RamanujanSelberg.Ad K) → ℂ),
    Continuous f → AdelicQuotientIntegral₂ K f = AdelicQuotientIntegral₂ K (fun x : κ₁ → RamanujanSelberg.Ad K => AdelicQuotientIntegral₂ K (fun y : κ₂ → RamanujanSelberg.Ad K => f fun i => Sum.elim x y (e i)))) ∧
  ∀ (ι : Type) [Fintype ι], AdelicQuotientIntegral₂ K (fun _ : ι → RamanujanSelberg.Ad K => (1 : ℂ)) ≠ 0
def CuspConditionAsIntegral : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ), RamanujanSelberg.IsCuspForm φ →
  ∀ i, 0 < i → i < n → ∀ g, AdelicQuotientIntegral₂ K (fun x : RamanujanSelberg.Blk n i → RamanujanSelberg.Ad K => φ (RamanujanSelberg.uni x * g)) = 0
def Basics : Prop := ShearI ∧ AdelicIntegralLinearInvariance₂ ∧ AdelicQuotientIntegralBasics ∧ CuspConditionAsIntegral
section
variable {n : ℕ}
def strictUpperColumn {R : Type} [CommRing R] (j : Fin n) (x : {i : Fin n // i < j} → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b => if h : a < j ∧ b = j then x ⟨a, h.1⟩ else 0
theorem strictUpperColumn_mul {R : Type} [CommRing R] (j : Fin n) (x y : {i : Fin n // i < j} → R) : strictUpperColumn j x * strictUpperColumn j y = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h : c = j
  · subst h; simp [strictUpperColumn]
  · simp [strictUpperColumn, h]
def columnUnipotent {R : Type} [CommRing R] (j : Fin n) (x : {i : Fin n // i < j} → R) : GL (Fin n) R :=
  ⟨1 + strictUpperColumn j x, 1 - strictUpperColumn j x, by simp [add_mul, mul_sub, strictUpperColumn_mul], by simp [sub_mul, mul_add, strictUpperColumn_mul]⟩
def cj (n m : ℕ) (h : m + 1 < n) : Fin n := ⟨n - 1 - m, by omega⟩
variable {K : Type} [Field K] [NumberField K]
def chC (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (j : Fin n) (x : {i : Fin n // i < j} → RamanujanSelberg.Ad K) : ℂ :=
  if h : 0 < j.val then (Ψ (-x ⟨⟨j.val - 1, by omega⟩, Fin.lt_def.2 (by simp; omega)⟩) : ℂ) else 1
def PartialWhittakerIntegral (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (φ : RamanujanSelberg.G K n → ℂ) : ℕ → RamanujanSelberg.G K n → ℂ
  | 0 => φ
  | m + 1 => fun g => if h : m + 1 < n then
      AdelicQuotientIntegral₂ K (fun x : {i : Fin n // i < cj n m h} → RamanujanSelberg.Ad K => PartialWhittakerIntegral Ψ φ m (columnUnipotent (cj n m h) x * g) * chC Ψ (cj n m h) x)
    else PartialWhittakerIntegral Ψ φ m g
end
def WhittakerCoefficientEquivariant : Prop := ∀ (K : Type) [Field K] [NumberField K] (Ψ : AddChar (RamanujanSelberg.Ad K) Circle), ArtinGalois.F3G.IsAdeleClassAddChar Ψ →
  ∀ (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ), Continuous φ →
  (∀ (γ : GL (Fin n) K) g, φ (GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * g) = φ g) →
  Continuous (PartialWhittakerIntegral Ψ φ (n - 1)) ∧ ∀ u : RamanujanSelberg.G K n, ArtinGalois.F3G.IsUpperUnitriangular₂ u → ∀ g, PartialWhittakerIntegral Ψ φ (n - 1) (u * g) = (Ψ (ArtinGalois.F3G.superdiagonalSum₄ u) : ℂ) * PartialWhittakerIntegral Ψ φ (n - 1) g
def WhittakerCoefficientNeZero : Prop := ∀ (K : Type) [Field K] [NumberField K] (Ψ : AddChar (RamanujanSelberg.Ad K) Circle), ArtinGalois.F3G.IsAdeleClassAddChar Ψ →
  (∀ x : RamanujanSelberg.Ad K, (∀ y, Ψ (y * x) = 1) → x = 0) →
  ∀ (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ), RamanujanSelberg.IsCuspForm φ → ∃ g, PartialWhittakerIntegral Ψ φ (n - 1) g ≠ 0
def EqOf : Prop := Basics → WhittakerCoefficientEquivariant
def WhittakerNeZeroOfFourierUniqueness : Prop := Basics → AdelicFourierUniqueness₂ → WhittakerCoefficientNeZero
def GlobalWhittakerOfFourier : Prop := NonDeg → AdelicFourierUniqueness₂ → Basics → EqOf → WhittakerNeZeroOfFourierUniqueness → ArtinGalois.F3G.ShalikaGlobalWhittakerNonzero
end ArtinGalois.GlobalWhittakerIntegral

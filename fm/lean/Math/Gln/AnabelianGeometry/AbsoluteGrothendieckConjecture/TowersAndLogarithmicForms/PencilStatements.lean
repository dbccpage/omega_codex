import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.CrossedProductTowers
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ap {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ} (t : Fin n → ℂ_[p]) (y : Fin n → Ω) : Ω :=
  ∑ i, algebraMap ℂ_[p] Ω (t i) * y i

def PencilGaussBound : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (n g : ℕ) (y0 : Fin n → Ω) (G : GaussField₂ p g)
    (w : Fin g → Fin n → ℂ_[p]) (l : Fin n → ℂ_[p]) (C1 : ℝ), Algebra.trdeg ℂ_[p] (L0.Rat p y0) = 1 →
    (∀ y : Fin n → ℂ_[p], Spec p y0 y → (∀ j, ap p (w j) y = 0) → y = 0) →
    (∀ y : Fin n → G.CC, Spec p y0 y → ∑ j, G.θ j * ap p (w j) y = 0 → ‖ap p l y‖ ≤ C1 * ‖fun j => ap p (w j) y‖) →
    ∀ y : Fin n → ℂ_[p], Spec p y0 y → ‖ap p l y‖ ≤ C1 * ‖fun j => ap p (w j) y‖

def Bd (U : Ultrafilter ℕ) {CC : ℕ → Type} [∀ t, NormedField (CC t)] (x : ∀ t, CC t) : Prop :=
  ∃ B : ℝ, ∀ᶠ t in (U : Filter ℕ), ‖x t‖ ≤ B
def IsNormedUltraproduct (U : Ultrafilter ℕ) (CC : ℕ → Type) [∀ t, NormedField (CC t)] (Ω : Type) [NormedField Ω]
    (sp : (∀ t, CC t) → Ω) : Prop :=
  (∀ x y : ∀ t, CC t, Bd U x → Bd U y → sp (x + y) = sp x + sp y ∧ sp (x * y) = sp x * sp y) ∧ sp 1 = 1 ∧
  (∀ x : ∀ t, CC t, Bd U x → Tendsto (fun t => ‖x t‖) (U : Filter ℕ) (𝓝 ‖sp x‖)) ∧
  ∀ ω : Ω, ∃ x : ∀ t, CC t, Bd U x ∧ sp x = ω

def UltraproductExists : Prop := ∀ (U : Ultrafilter ℕ) (CC : ℕ → Type) [∀ t, NontriviallyNormedField (CC t)]
    [∀ t, IsUltrametricDist (CC t)] [∀ t, IsAlgClosed (CC t)] [∀ t, Algebra ℂ_[p] (CC t)],
    (U : Filter ℕ) ≤ atTop → (∀ t a, ‖algebraMap ℂ_[p] (CC t) a‖ = ‖a‖) →
    ∃ (Ω : Type) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω) (_ : CompleteSpace Ω) (_ : CharZero Ω)
      (_ : IsAlgClosed Ω) (_ : NormedAlgebra ℂ_[p] Ω) (sp : (∀ t, CC t) → Ω), IsNormedUltraproduct U CC Ω sp ∧
      ∀ a : ℂ_[p], sp (fun t => algebraMap ℂ_[p] (CC t) a) = algebraMap ℂ_[p] Ω a

def UltraproductMapProperties : Prop :=
  (∀ (U : Ultrafilter ℕ) (CC : ℕ → Type) [∀ t, NormedField (CC t)] (Ω : Type) [NormedField Ω]
    (sp : (∀ t, CC t) → Ω), IsNormedUltraproduct U CC Ω sp →
    (∀ x y : ∀ t, CC t, Bd U x → Tendsto (fun t => ‖x t - y t‖) (U : Filter ℕ) (𝓝 0) → Bd U y ∧ sp x = sp y) ∧
    (∀ (C0 : Type) [NormedField C0] (j : ∀ t, C0 →+* CC t), (∀ t a, ‖j t a‖ = ‖a‖) →
      ∃ J : C0 →+* Ω, (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ a, sp (fun t => j t a) = J a) ∧
        ∀ (a : ℕ → C0) (a0 : C0), Tendsto a (U : Filter ℕ) (𝓝 a0) → sp (fun t => j t (a t)) = J a0) ∧
    ∀ (CC' : ℕ → Type) [∀ t, NormedField (CC' t)] (Ω' : Type) [NormedField Ω'] (sp' : (∀ t, CC' t) → Ω')
      (φ : ∀ t, CC t →+* CC' t), IsNormedUltraproduct U CC' Ω' sp' → (∀ᶠ t in (U : Filter ℕ), ∀ a, ‖φ t a‖ = ‖a‖) →
      ∃ Φ : Ω →+* Ω', (∀ a, ‖Φ a‖ = ‖a‖) ∧ (∀ x, Bd U x → Φ (sp x) = sp' fun t => φ t (x t)) ∧
        ((∀ᶠ t in (U : Filter ℕ), Function.Surjective (φ t)) → Function.Surjective Φ)) ∧
  ∀ (U : Ultrafilter ℕ) (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (a : ℕ → PadicAlgCl p) (B : ℝ),
    FiniteDimensional ℚ_[p] K → (∀ᶠ t in (U : Filter ℕ), a t ∈ K ∧ ‖a t‖ ≤ B) →
    ∃ a0 ∈ K, Tendsto a (U : Filter ℕ) (𝓝 a0)

abbrev BigradedPolynomial (n : ℕ) : Type := MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]
def Supp {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ} (Ch : BigradedPolynomial p n) (y : Fin n → Ω) : Prop :=
  ∀ t w : Fin n → Ω, ∑ i, t i * y i = 0 → ∑ i, w i * y i = 0 → MvPolynomial.aeval (Sum.elim t w) Ch = 0
def IsBihomogeneous₂ {n : ℕ} (δ : ℕ) (Ch : BigradedPolynomial p n) : Prop :=
  MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) Ch (δ, δ)
def IsSymmetricUpToScalar {n : ℕ} (Ch : BigradedPolynomial p n) : Prop :=
  ∃ c0 : ℂ_[p], c0 ≠ 0 ∧ MvPolynomial.rename Sum.swap Ch = MvPolynomial.C c0 * Ch
def SplitsOnHyperplanes (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ} (δ : ℕ) (Ch : BigradedPolynomial p n) : Prop :=
  Ch ≠ 0 ∧ IsBihomogeneous₂ p δ Ch ∧ IsSymmetricUpToScalar p Ch ∧ ∀ t : Fin n → Ω, polynomialInSecondVariables p Ch t ≠ 0 → ∃ (c : Ω) (y : Fin δ → Fin n → Ω),
    polynomialInSecondVariables p Ch t = linProd c y ∧ ∀ i, ∑ j, t j * y i j = 0 ∧ Supp p Ch (y i)
def HasAlgebraicCoefficients {n : ℕ} (Ch : BigradedPolynomial p n) : Prop := ∀ m, ∃ a : PadicAlgCl p, Ch.coeff m = algebraMap (PadicAlgCl p) ℂ_[p] a
def IsSpecializationOverAlgClosure {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra (PadicAlgCl p) Ω] [Algebra (PadicAlgCl p) Ω'] {n : ℕ}
    (y : Fin n → Ω) (y' : Fin n → Ω') : Prop :=
  ∀ (k : ℕ) (f : MvPolynomial (Fin n) (PadicAlgCl p)), f.IsHomogeneous k → MvPolynomial.aeval y f = 0 →
    MvPolynomial.aeval y' f = 0
def RatioFieldOverAlgClosure {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] {n : ℕ} (y : Fin n → Ω) :
    IntermediateField (PadicAlgCl p) Ω := IntermediateField.adjoin (PadicAlgCl p) {r | ∃ j k, r = y j / y k}

def ChowFormSupportEq : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] (n δ : ℕ) (Ch : BigradedPolynomial p n)
    (Y : Set (Fin n → Ω)), Ch ≠ 0 → IsBihomogeneous₂ p δ Ch → IsSymmetricUpToScalar p Ch →
    (∀ t : Fin n → Ω, polynomialInSecondVariables p Ch t ≠ 0 → ∃ (c : Ω) (y : Fin δ → Fin n → Ω), polynomialInSecondVariables p Ch t = linProd c y ∧
      ∀ y' : Fin n → Ω, y' ≠ 0 → ((∃ i, ∃ la : Ω, y' = la • y i) ↔ ∑ j, t j * y' j = 0 ∧ y' ∈ Y)) →
    SplitsOnHyperplanes p Ω δ Ch ∧ ∀ y' : Fin n → Ω, y' ≠ 0 → (Supp p Ch y' ↔ y' ∈ Y)

def ChowFormHyperplanePoints : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] (n δ : ℕ) (Ch : BigradedPolynomial p n),
    SplitsOnHyperplanes p Ω δ Ch →
    (∀ y : Fin n → Ω, y ≠ 0 → ∃ t : Fin n → Ω, ∑ j, t j * y j = 0 ∧ polynomialInSecondVariables p Ch t ≠ 0) ∧
    (∀ (t : Fin n → Ω) (c : Ω) (y : Fin δ → Fin n → Ω), polynomialInSecondVariables p Ch t ≠ 0 → polynomialInSecondVariables p Ch t = linProd c y →
      ∀ y' : Fin n → Ω, y' ≠ 0 → ((∃ i, ∃ la : Ω, y' = la • y i) ↔ ∑ j, t j * y' j = 0 ∧ Supp p Ch y')) ∧
    (∀ (g : ℕ) (w : Fin g → Fin n → ℂ_[p]) (θ : Fin g → Ω), AlgebraicIndependent ℂ_[p] θ →
      (∀ y : Fin n → ℂ_[p], Supp p Ch y → (∀ j, ap p (w j) y = 0) → y = 0) →
      polynomialInSecondVariables p Ch (fun i => ∑ j, θ j * algebraMap ℂ_[p] Ω (w j i)) ≠ 0) ∧
    ∀ (Ω0 : Type) [Field Ω0] [IsAlgClosed Ω0] [Algebra ℂ_[p] Ω0] (φ : Ω0 →ₐ[ℂ_[p]] Ω), SplitsOnHyperplanes p Ω0 δ Ch ∧
      (∀ y : Fin n → Ω0, Supp p Ch y ↔ Supp p Ch fun i => φ (y i)) ∧
      ∀ (t : Fin n → Ω0) (y' : Fin n → Ω), polynomialInSecondVariables p Ch t ≠ 0 → ∑ j, φ (t j) * y' j = 0 → Supp p Ch y' →
        ∃ (la : Ω) (y : Fin n → Ω0), y' = la • fun i => φ (y i)

def ChowFormSupportDimLeOne : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] [Algebra (PadicAlgCl p) Ω]
    [IsScalarTower (PadicAlgCl p) ℂ_[p] Ω] (n δ : ℕ) (Ch : BigradedPolynomial p n) (y : Fin n → Ω), SplitsOnHyperplanes p Ω δ Ch → Supp p Ch y →
    Algebra.trdeg ℂ_[p] (L0.Rat p y) ≤ 1 ∧ (HasAlgebraicCoefficients p Ch → Algebra.trdeg (PadicAlgCl p) (RatioFieldOverAlgClosure p y) ≤ 1) ∧
    ∀ (Ω' : Type) [Field Ω'] [Algebra ℂ_[p] Ω'] [Algebra (PadicAlgCl p) Ω'] [IsScalarTower (PadicAlgCl p) ℂ_[p] Ω']
      (y' : Fin n → Ω'), y' ≠ 0 → (Spec p y y' → Supp p Ch y') ∧ (HasAlgebraicCoefficients p Ch → IsSpecializationOverAlgClosure p y y' → Supp p Ch y')

def GenericPointStatement₅ : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] [Algebra (PadicAlgCl p) Ω]
    [IsScalarTower (PadicAlgCl p) ℂ_[p] Ω] (n : ℕ) (y : Fin n → Ω),
    Algebra.trdeg (PadicAlgCl p) (RatioFieldOverAlgClosure p y) ≤ 1 → (∃ j k, ∀ a : ℂ_[p], y j / y k ≠ algebraMap ℂ_[p] Ω a) →
    Algebra.trdeg (PadicAlgCl p) (RatioFieldOverAlgClosure p y) = 1 ∧ Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧
    ∀ (Ω' : Type) [Field Ω'] [Algebra ℂ_[p] Ω'] [Algebra (PadicAlgCl p) Ω'] [IsScalarTower (PadicAlgCl p) ℂ_[p] Ω']
      (y' : Fin n → Ω'), (Spec p y y' ↔ IsSpecializationOverAlgClosure p y y') ∧
      (IsSpecializationOverAlgClosure p y y' → (∃ j k, ∀ a : PadicAlgCl p, y' j / y' k ≠ algebraMap (PadicAlgCl p) Ω' a) → IsSpecializationOverAlgClosure p y' y)

def ChowFormUltralimit : Prop := ∀ (U : Ultrafilter ℕ) (CC : ℕ → Type) [∀ t, NormedField (CC t)]
    [∀ t, IsUltrametricDist (CC t)] [∀ t, IsAlgClosed (CC t)] [∀ t, Algebra ℂ_[p] (CC t)] (Ω : Type) [NormedField Ω]
    [Algebra ℂ_[p] Ω] (sp : (∀ t, CC t) → Ω) (n δ : ℕ) (Cht : ℕ → BigradedPolynomial p n) (Ch : BigradedPolynomial p n), IsNormedUltraproduct U CC Ω sp →
    (∀ t a, ‖algebraMap ℂ_[p] (CC t) a‖ = ‖a‖) →
    (∀ a : ℂ_[p], sp (fun t => algebraMap ℂ_[p] (CC t) a) = algebraMap ℂ_[p] Ω a) →
    (∀ᶠ t in (U : Filter ℕ), SplitsOnHyperplanes p (CC t) δ (Cht t)) → Ch ≠ 0 →
    (∀ m, Tendsto (fun t => (Cht t).coeff m) (U : Filter ℕ) (𝓝 (Ch.coeff m))) →
    SplitsOnHyperplanes p Ω δ Ch ∧
    (∀ y : ∀ t, Fin n → CC t, (∀ᶠ t in (U : Filter ℕ), ‖y t‖ = 1 ∧ Supp p (Cht t) (y t)) →
      (fun j => sp fun t => y t j) ≠ 0 ∧ Supp p Ch fun j => sp fun t => y t j) ∧
    ∀ (θ : ∀ t, Fin n → CC t) (c : ∀ t, CC t) (y : ∀ t, Fin δ → Fin n → CC t), (∀ j, Bd U fun t => θ t j) →
      (∀ᶠ t in (U : Filter ℕ), polynomialInSecondVariables p (Cht t) (θ t) = linProd (c t) (y t) ∧ ∀ i, ‖y t i‖ = 1) →
      Bd U c ∧ polynomialInSecondVariables p Ch (fun j => sp fun t => θ t j) = linProd (sp c) fun i j => sp fun t => y t i j

end
end AbsoluteGrothendieck.CrossedProductTowers

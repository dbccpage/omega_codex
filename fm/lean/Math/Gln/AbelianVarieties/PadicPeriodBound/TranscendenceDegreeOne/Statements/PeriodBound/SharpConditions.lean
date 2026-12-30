import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Statement
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Tower

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw

abbrev Cond := ∀ {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (_ : Raw K₀ n g) (l : ℕ) {k : ℕ} [Fact l.Prime] (_ : IntermediateField ℚ ℂ)
  (_ : Fin n → ℂ) (_ : TensorCoordinates₂ g k ℤ), Prop
def Cond.Rat (Sd : Cond) : Prop := ∀ K₀ n g (Φ : Raw K₀ n g) l k [Fact l.Prime] K z (e : TensorCoordinates₂ g k ℤ), Sd Φ l K z e → z ∈ Φ.T ∧ Φ.fld z ≤ K

def SharpOf (Sd : Cond) (c : ℕ) : Prop := ∀ (K₀ : IntermediateField ℚ ℂ) (n g l : ℕ) [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l → ∃ C : ℕ,
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (p k : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z x (e : TensorCoordinates₂ g k ℤ)
    (U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ g k (Φ.Kx io K z x))) (ρ : ℕ) (γ : Fin ρ → Mx g ℤ_[l]),
    Sd Φ l K z e → Φ.PointDegOne io K z x → (∀ t, γ t ∈ Φ.Gal io K z x) → LinearIndependent ℤ_[l] (fun t => act (γ t) e) →
    (fun s => Φ.val io z x (Φ.deRhamFormOfTensor e s)) ∈ Submodule.span ℂ_[p] ((fun w s => (w s : ℂ_[p])) '' (U : Set (TensorCoordinates₂ g k (Φ.Kx io K z x)))) →
    ρ ≤ C * (k + 1) ^ c * Module.finrank (Φ.Kx io K z x) U
def DegreeOf (Sd : Cond) (c : ℕ) : Prop := ∀ (K₀ : IntermediateField ℚ ℂ) (n g l : ℕ) [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l →
  ∀ (K : IntermediateField ℚ ℂ) (p s : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z x (e : TensorCoordinates₂ g 1 ℤ) (q : Fin (s + 1) → Fin (2 * 1) → Fin (g + g)),
    Φ.PointDegOne io K z x → (∀ k, ∃ K' ≥ K, FiniteDimensional ℚ K' ∧ Sd Φ l K' z (pow e k)) →
    (∀ K' ≥ K, FiniteDimensional ℚ K' → ∀ (f : MvPolynomial (Fin (s + 1)) ℤ_[l]) i, f.IsHomogeneous i →
      (∀ γ ∈ Φ.Gal io K' z x, MvPolynomial.eval (fun t => act γ e (q t)) f = 0) → f = 0) →
    (s + 1 : Cardinal) ≤ c + Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range fun t => Φ.val io z x (Φ.deRhamFormOfTensor e t)))
theorem sharp_iff (c : ℕ) : Sharp c ↔ SharpOf (fun Φ l => Φ.Seeded l) c := Iff.rfl
theorem degree_iff (c : ℕ) : Degree c ↔ DegreeOf (fun Φ l => Φ.Seeded l) c := Iff.rfl

def DeStmt : Prop := ∀ (Sd : Cond) (c : ℕ), Sd.Rat → SharpOf Sd c → DegreeOf Sd c

def Raw.Deck {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g) (γ : Mx g ℤ) : Prop :=
  ∃ φ : (Fin n → ℂ) → Fin n → ℂ, Set.BijOn φ Φ.T Φ.T ∧ ∀ τ ∈ Φ.T, Φ.y (φ τ) = Φ.y τ ∧ Φ.a (φ τ) = Φ.a τ ∧
    (∀ i, Φ.θ i (φ τ) = Φ.θ i τ) ∧ Φ.P (φ τ) = Φ.P τ * γ.map (↑) ∧ Φ.η (φ τ) = Φ.η τ * γ.map (↑)

abbrev BaseSubfield₂ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {I}
def e₀ : TensorCoordinates₂ 1 1 ℤ := fun s => if s 0 = s 1 then 1 else 0
structure Leg (l : ℕ) (Φ : Raw BaseSubfield₂ 1 1) (z : Fin 1 → ℂ) : Prop where
  fam : Φ.Fam l
  b_eq : Φ.b = 2 * l
  a_eq : Φ.a = 0
  d_eq : Φ.d = MvPolynomial.X 0 * (1 - MvPolynomial.X 0)
  conn : ∀ τ ∈ Φ.T, ∀ i j, 2 * Φ.y τ 0 * (Φ.y τ 0 - 1) * partialDerivAt 0 (fun ξ => Φ.per (Φ.sec τ ξ) i j) 0 =
    (!![-Φ.y τ 0, -1; Φ.y τ 0, Φ.y τ 0] * Φ.per τ : Mx 1 ℂ) i j
  mem : z ∈ Φ.T
  y_eq : Φ.y z 0 = -1
  dR_eq : ∃ u : ℂ, u ^ 2 = -1 ∧ ∀ s, Φ.deRhamFormOfTensor e₀ s z = if s 0 = s 1 then 0 else u
  deck : ∃ N : ℤ, N ≠ 0 ∧ Φ.Deck !![1, N; 0, 1] ∧ Φ.Deck !![1, 0; N, 1]

def LegendreSharpConditions : Prop := ∀ l : ℕ, l.Prime → Odd l → ∃ Φ z, Leg l Φ z
def MinusOneDiscTransport : Prop := ∀ (l p : ℕ) [Fact p.Prime] Φ z (io : ℂ →+* ℂ_[p]), Leg l Φ z → ¬p ∣ 2 * l → Φ.Good io z ∧
  ∀ x : ℚ_[p], ‖x + 1‖ < 1 → ∃ J, MumfordTateTateForms.GP.IsTrans x J ∧ J.det = 1 ∧ ∃ u : ℂ_[p], u ^ 2 = -1 ∧ ∀ s,
    Φ.val io z (fun _ => algebraMap _ _ x) (Φ.deRhamFormOfTensor e₀ s) =
      u * algebraMap _ _ ((!![1, 0; 0, -1] * J * !![0, -1; -1, 0] * Jᵀ * !![1, 0; 0, -1] : MumfordTateTateForms.GP.M2 ℚ_[p]) (s 0) (s 1))
def OrbitProperty : Prop := ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime] Φ z (io : ℂ →+* ℂ_[p]) (x : Fin 1 → ℂ_[p]), Leg l Φ z → Φ.Good io z →
  Φ.Near io z x → Transcendental ℚ (x 0) → ∀ K' ≥ BaseSubfield₂, FiniteDimensional ℚ K' → ∀ (f : MvPolynomial (Fin (2 + 1)) ℤ_[l]) i,
    f.IsHomogeneous i → (∀ γ ∈ Φ.Gal io K' z x, MvPolynomial.eval (fun t => act γ e₀ (![![0, 0], ![0, 1], ![1, 1]] t)) f = 0) → f = 0
def KedlayaProposition : Prop := MumfordTateTateForms.GP.Transport → MumfordTateTateForms.GP.FrobDisc
def Holds (Sd : Cond) : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ (l : ℕ) (_ : Fact l.Prime) (Φ : Raw BaseSubfield₂ 1 1) (z : Fin 1 → ℂ), l ≠ p ∧ Leg l Φ z ∧
  ∀ k, ∃ K' ≥ BaseSubfield₂, FiniteDimensional ℚ K' ∧ Sd Φ l K' z (pow e₀ k)
def JoinProperty : Prop := ∀ Sd : Cond, DegreeOf Sd 1 → Holds Sd → MumfordTateTateForms.GP.Head
def ClassStatement₃ : Prop := ∀ (l : ℕ) [Fact l.Prime], Odd l → ∃ Φ z, Leg l Φ z ∧ ∀ k, Φ.Class l BaseSubfield₂ z (pow e₀ k)

end MumfordTateTateForms.LG

import Gln.AbcConjecture.NumberFields.Torelli.Theta.UniversalFamily

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric Matrix
open scoped InnerProductSpace Topology ComplexConjugate Real

abbrev Euc (g : ℕ) := EuclideanSpace ℂ (Fin g)

abbrev ComplexSquareMatrix₈ (g : ℕ) := Matrix (Fin g) (Fin g) ℂ

variable {g : ℕ}

def gauss (g : ℕ) : AddSubgroup (Euc g) :=
  AddSubgroup.closure (range (fun j => EuclideanSpace.single j 1) ∪ range fun j => EuclideanSpace.single j I)

def Upper (Ω : ComplexSquareMatrix₈ g) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

def per (Ω : ComplexSquareMatrix₈ g) (x : Euc g) : Fin g → ℂ := (Ω *ᵥ fun j => ((x j).im : ℂ)) + fun j => ((x j).re : ℂ)

def thetaWithCharacteristic (Ω : ComplexSquareMatrix₈ g) (a b z : Fin g → ℂ) : ℂ := ∑' n : Fin g → ℤ, let u : Fin g → ℂ := fun j => n j + a j
  exp (π * I * (u ⬝ᵥ Ω *ᵥ u) + 2 * π * I * (u ⬝ᵥ fun j => z j + b j))

def thetaUnitaryGauge (Ω : ComplexSquareMatrix₈ g) (x : Euc g) : ℂ := exp (π * I * ((fun j => ((x j).im : ℂ)) ⬝ᵥ per Ω x)) * thetaWithCharacteristic Ω 0 0 (per Ω x)

def th2 (Ω : ComplexSquareMatrix₈ g) (z : Fin g → ℂ) (c : (Fin g → Fin 2) × (Fin g → Fin 2)) : ℂ :=
  thetaWithCharacteristic Ω (fun j => ((c.1 j : ℕ) : ℂ) / 2) (fun j => ((c.2 j : ℕ) : ℂ) / 2) z

def SiegelFacts : Prop := ∀ g : ℕ, ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ ∀ Ω : ComplexSquareMatrix₈ g, Upper Ω → (∀ z, th2 Ω z ≠ 0) ∧
  (∀ z z' (r : ℂ), r ≠ 0 → th2 Ω z' = r • th2 Ω z → ∃ l ∈ gauss g, z' = z + (2 : ℂ) • per Ω l) ∧
  (∀ z v (r : ℂ), (∀ c, fderiv ℂ (th2 Ω · c) z v = r * th2 Ω z c) → v = 0) ∧
  (∀ P : MvPolynomial _ ℂ, P.IsHomogeneous k → (∀ l ∈ gauss g, P.eval (th2 Ω ((m : ℂ)⁻¹ • per Ω l)) = 0) →
    ∀ z, P.eval (th2 Ω z) = 0) ∧
  ∀ y, y ≠ 0 → (∀ P : MvPolynomial _ ℂ, P.IsHomogeneous k → (∀ z, P.eval (th2 Ω z) = 0) → P.eval y = 0) →
    ∃ z, ∃ r : ℂ, y = r • th2 Ω z

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

def Std (Λ : AddSubgroup W) (T : Euc g ≃L[ℝ] W) : Prop :=
  (∀ x y, sy (T x) (T y) = sy x y) ∧ ∀ x, T x ∈ Λ ↔ x ∈ gauss g

structure Periods (F : Fam W B) (T : Euc g ≃L[ℝ] W) (Ω : B → ComplexSquareMatrix₈ g) (N : B → W →L[ℂ] (Fin g → ℂ)) : Prop where
  upper : ∀ b ∈ F.D, Upper (Ω b)
  an : ∀ i j, AnalyticOnNhd ℂ (Ω · i j) F.D
  anN : AnalyticOnNhd ℂ N F.D
  eq : ∀ b ∈ F.D, ∀ x, N b (F.z b (T x)) = per (Ω b) x

def Fam.Thetas.Classical {F : Fam W B} {Λ : AddSubgroup W} (Θ : F.Thetas Λ) (T : Euc g ≃L[ℝ] W) (Ω : B → ComplexSquareMatrix₈ g)
    (m : ℕ) : Prop := (∀ b ∈ F.D, ∀ x, F.flat 1 Θ.ϑ b (T x) = thetaUnitaryGauge (Ω b) x) ∧
  ∀ j, ∀ x ∈ Θ.pts, ∃ (ζ : ℂ) (y : Euc g), m • y ∈ gauss g ∧ ∀ b ∈ F.D, F.flat Θ.n (Θ.f j) b x = ζ * thetaUnitaryGauge (Ω b) y

end

def GaussLaws : Prop := ∀ g, Principal (gauss g) ∧ ∀ x : Euc g,
  x ∈ gauss g ↔ ∃ p q : Fin g → ℤ, ∀ j, x j = q j + p j * I

def Frobenius : Prop := ∀ (L : Type) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
  (E : LinearMap.BilinForm ℤ L), E.IsAlt → Function.Bijective E → ∃ (g : ℕ) (b : Module.Basis (Fin g ⊕ Fin g) ℤ L),
    ∀ i j, E (b (.inl i)) (b (.inl j)) = 0 ∧ E (b (.inr i)) (b (.inr j)) = 0 ∧
      E (b (.inl i)) (b (.inr j)) = if i = j then 1 else 0

def StdExists : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W), Principal Λ → ∃ T : Euc (Module.finrank ℂ W) ≃L[ℝ] W, Std Λ T

def PeriodsExist : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] (F : Fam W B) (g : ℕ) (T : Euc g ≃L[ℝ] W),
    (∀ x y, sy (T x) (T y) = sy x y) → ∃ Ω N, Periods F T Ω N

def ThetaSeriesAnalytic : Prop := ∀ (g : ℕ) (a b : Fin g → ℂ) (Ω : Fin g → Fin g → ℂ) (z : Fin g → ℂ), Upper (of Ω) →
  AnalyticAt ℂ (fun y : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => thetaWithCharacteristic (of y.1) a b y.2) (Ω, z)

def SeriesLaws : Prop := ∀ g, ∃ χ : Euc g → ℂ, (∀ l ∈ gauss g, χ (2 • l) = 1) ∧ ∀ Ω : ComplexSquareMatrix₈ g, Upper Ω →
  Sec (gauss g) 1 χ (thetaUnitaryGauge Ω) ∧ (∀ z, thetaWithCharacteristic Ω 0 0 (-z) = thetaWithCharacteristic Ω 0 0 z) ∧ ∀ δ x : Euc g,
    exp (4 * (π * I * ((fun j => ((x j).im : ℂ)) ⬝ᵥ per Ω x))) *
        thetaWithCharacteristic Ω (fun j => (δ j).im) (fun j => (δ j).re) ((2 : ℂ) • per Ω x) =
      exp (π * I * (∑ j, (δ j).im * (δ j).re + 2 * sy x δ : ℝ)) * thetaUnitaryGauge Ω (2 • x + δ)

def SeriesBound : Prop := ∀ g (Ω : ComplexSquareMatrix₈ g) (c : ℝ), Upper Ω → 0 < c → c ≤ 1 →
  (∀ u : Fin g → ℝ, c * (u ⬝ᵥ u) ≤ u ⬝ᵥ Ω.map im *ᵥ u) → ∀ x, ‖thetaUnitaryGauge Ω x‖ ≤ (4 / c) ^ g

def ThetasOf : Prop := ∀ g, ∃ m, 0 < m ∧ ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] (F : Fam W B) (Λ : AddSubgroup W) (T : Euc g ≃L[ℝ] W) Ω N,
    Std Λ T → Periods F T Ω N → ∃ Θ : F.Thetas Λ, Θ.Classical T Ω m

def SiegelFam : Prop := ∀ (g : ℕ) (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] (D : Set B) (Ω : B → ComplexSquareMatrix₈ g),
  IsOpen D → IsPreconnected D → (∀ b ∈ D, Upper (Ω b)) → (∀ i j, AnalyticOnNhd ℂ (Ω · i j) D) →
    ∃ F : Fam (Euc g) B, F.D = D ∧ (∀ b x j, F.z b x j = per (Ω b) x j) ∧
      ∃ N, Periods F (ContinuousLinearEquiv.refl ℝ _) Ω N

structure Theta.Classic : Prop where
  latticeLaws : LatticeLaws
  fibreLaws : LatticeLaws → FibreLaws
  gaussLaws : GaussLaws
  frobenius : Frobenius
  stdExists : LatticeLaws → GaussLaws → Frobenius → StdExists
  periodsExist : PeriodsExist
  seriesAnalytic : ThetaSeriesAnalytic
  seriesLaws : GaussLaws → SeriesLaws
  seriesBound : SeriesBound
  thetasOf : SiegelFacts → GaussLaws → ThetaSeriesAnalytic → SeriesLaws → ThetasOf
  siegelFam : SiegelFam
  universal : SiegelFam → Universal

end AbcNumberFields.Torelli

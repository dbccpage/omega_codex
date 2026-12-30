import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
section
open MeasureTheory Matrix
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer LocalHarmonicAnalysis
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
def UC (S : Matrix ι ι ℂ) : Subgroup (GL ι ℂ) where
  carrier := {g | g.val * S * g.valᴴ = S}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have ha : a.val * S * a.valᴴ = S := ha
    have hb : b.val * S * b.valᴴ = S := hb
    show (a * b).val * S * (a * b).valᴴ = S
    rw [Units.val_mul, conjTranspose_mul]
    calc _ = a.val * (b.val * S * b.valᴴ) * a.valᴴ := by simp only [Matrix.mul_assoc]
      _ = S := by rw [hb, ha]
  inv_mem' := fun {a} ha => by
    have ha : a.val * S * a.valᴴ = S := ha
    show (a⁻¹).val * S * (a⁻¹).valᴴ = S
    conv_lhs => rw [← ha]
    calc _ = ((a⁻¹).val * a.val) * S * ((a⁻¹).val * a.val)ᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = S := by rw [Units.inv_mul]; simp
def IsHermitianInvolution (S : Matrix ι ι ℂ) : Prop := S.IsHermitian ∧ S * S = 1
variable {S : Matrix ι ι ℂ} {S' : Matrix ι' ι' ℂ}
abbrev mat (g : UC S) : Matrix ι ι ℂ := g.1.val
def RealUnitaryMaximalCompact (S : Matrix ι ι ℂ) : Subgroup (UC S) := Subgroup.closure {g | mat g * (mat g)ᴴ = 1}
def nrm (g : UC S) : ℝ := 1 + ∑ i, ∑ j, ‖mat g i j‖
def hgt (g : UC S) : ℝ := (1 + mat g * (mat g)ᴴ).det.re
def IsKFiniteVector₃ (π : UnitaryContinuousRep (UC S)) (u : π.E) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ ((fun k => π.ρ k u) '' (RealUnitaryMaximalCompact S : Set (UC S))))
def IsOneParameterSubgroup₂ (X : Matrix ι ι ℂ) (γ : ℝ → UC S) : Prop := ∀ t, mat (γ t) = NormedSpace.exp (t • X)
structure Diff (π : UnitaryContinuousRep (UC S)) where
  D : Submodule ℂ π.E
  L : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ D
  br : ∀ X Y, L (X * Y - Y * X) = L X * L Y - L Y * L X
  der : ∀ X γ, IsOneParameterSubgroup₂ X γ → ∀ u : D, HasDerivAt (fun t => π.ρ (γ t) u.1) (L X u).1 0
  compact_stable : ∀ k ∈ RealUnitaryMaximalCompact S, ∀ u ∈ D, π.ρ k u ∈ D
  kf : ∀ u ∈ D, IsKFiniteVector₃ π u
def ElementaryImageMatrix {A : Type} [Ring A] [Algebra ℂ A] (L : Matrix ι ι ℂ →ₗ[ℂ] A) : Matrix ι ι A :=
  Matrix.of fun i j => L (Matrix.single i j 1)
def shT {A : Type} [Ring A] (E : Matrix ι ι A) (k : ℕ) : A := (E * (E - Fintype.card ι • 1) ^ k).trace
def pp (lam : ι → ℂ) (k : ℕ) : ℂ := -PowerSeries.coeff (k + 1) (∏ i,
  (1 - PowerSeries.C (lam i + ((Fintype.card ι : ℂ) + 1) / 2) * PowerSeries.X) *
    PowerSeries.mk fun j => (lam i + ((Fintype.card ι : ℂ) - 1) / 2) ^ j)
def Diff.Inf {π : UnitaryContinuousRep (UC S)} (d : Diff π) (lam : ι → ℂ) : Prop :=
  ∀ k, (ElementaryImageMatrix d.L ^ k).trace = algebraMap ℂ _ (pp lam k)
def InfChar (σ : URep (UC S)) (lam : ι → ℂ) : Prop :=
  ∃ d : Diff (ur σ), (∀ u, IsKFiniteVector₃ (ur σ) u → u ∈ d.D) ∧ d.Inf lam
def Decay (σ : URep (UC S)) (κ : ℝ) : Prop := ∀ u u', IsKFiniteVector₃ (ur σ) u → IsKFiniteVector₃ (ur σ) u' →
  ∃ C, ∀ g, ‖σ.co u u' g‖ ≤ C * nrm g ^ (-κ)
def Gen (σ : URep (UC S)) (N : Subgroup (UC S)) (χ : UC S → ℂ) : Prop := ∃ u u', IsKFiniteVector₃ (ur σ) u ∧ IsKFiniteVector₃ (ur σ) u' ∧
  ∃ g, ∀ ν : Measure N, ν.IsHaarMeasure → ∫ n, starRingEnd ℂ (σ.co u u' (n.1 * g)) * (χ n.1)⁻¹ ∂ν ≠ 0
def StVol : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ), IsHermitianInvolution S →
  IsCompact (RealUnitaryMaximalCompact S : Set (UC S)) ∧ (∀ μ : Measure (UC S), μ.IsHaarMeasure → μ.IsMulRightInvariant) ∧
  ∀ H : Subgroup (UC S), IsClosed (H : Set (UC S)) → ∀ ν : Measure H, ν.IsHaarMeasure →
    ∀ κ : ℝ, 4 * (Fintype.card ι : ℝ) ^ 2 + 1 ≤ κ → Integrable (fun h : H => nrm h.1 ^ (-κ)) ν
def Spread (k : ℝ) (lam : ι → ℝ) : Prop := ∀ A B : Finset ι, Disjoint A B → A.card = B.card →
  ∑ a ∈ A, lam a - ∑ b ∈ B, lam b < 0 → ∑ a ∈ A, lam a - ∑ b ∈ B, lam b ≤ -k
def CoefficientDecayImprovement : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ), IsHermitianInvolution S →
  ∀ (π : UnitaryContinuousRep (UC S)) (d : Diff π) (lam : ι → ℝ) (k : ℝ), d.Inf (fun i => lam i) → Function.Injective lam →
  Spread k lam → (∀ u ∈ d.D, ∀ u' ∈ d.D, ∃ C, ∀ g,
    ‖⟪u', π.ρ g u⟫_ℂ‖ ≤ C * hgt g ^ (-((Fintype.card ι : ℝ) - 1) / 2)) →
  ∀ κ < k, ∀ u ∈ d.D, ∀ u' ∈ d.D, ∃ C, ∀ g, ‖⟪u', π.ρ g u⟫_ℂ‖ ≤ C * nrm g ^ (-κ)
def StAdm : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ), IsHermitianInvolution S →
  ∀ (π : UnitaryContinuousRep (UC S)) (d : Diff π), (∀ k, ∃ c : ℂ, (ElementaryImageMatrix d.L ^ k).trace = algebraMap ℂ _ c) →
  ∀ ℓ : d.D →ₗ[ℂ] ℂ, ℓ ≠ 0 → ∃ W, π.IrrSub W ∧ (∀ x ∈ W, IsKFiniteVector₃ π x → x ∈ d.D) ∧ ∃ x : d.D, x.1 ∈ W ∧ ℓ x ≠ 0
def StDual : Prop := ∀ (ι ι' : Type) [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  (A : Type) [Ring A] [Algebra ℂ A] (a b : ι × ι' → A), (∀ p q, a p * a q = a q * a p) →
  (∀ p q, b p * b q = b q * b p) → (∀ p q, b p * a q - a q * b p = if p = q then 1 else 0) →
  ∀ (E : Matrix ι ι A) (E' : Matrix ι' ι' A), (∀ i j, E i j = ∑ α, a (i, α) * b (j, α)) →
  (∀ α β, E' α β = ∑ i, a (i, α) * b (i, β)) → ∀ k,
  shT E' k = shT E k
abbrev restrictLeftFactor (ω : UnitaryContinuousRep (UC S × UC S')) : UnitaryContinuousRep (UC S) := ω.comp (MonoidHom.inl _ _) (continuous_id.prodMk continuous_const)
abbrev restrictRightFactor (ω : UnitaryContinuousRep (UC S × UC S')) : UnitaryContinuousRep (UC S') := ω.comp (MonoidHom.inr _ _) (continuous_const.prodMk continuous_id)
def Diff.sh {π : UnitaryContinuousRep (UC S)} (d : Diff π) (k : ℕ) (u : d.D) : π.E := (shT (ElementaryImageMatrix d.L) k u).1
structure Pair (S : Matrix ι ι ℂ) (S' : Matrix ι' ι' ℂ) (N' : Subgroup (UC S')) (χ' : UC S' → ℂ) (r : ℝ) where
  ω : UnitaryContinuousRep (UC S × UC S')
  d : Diff (restrictLeftFactor ω)
  d' : Diff (restrictRightFactor ω)
  eqD : d.D = d'.D
  dual : ∀ k (u : d.D) (u' : d'.D), (u.1 : ω.E) = u'.1 → (d'.sh k u' : ω.E) = d.sh k u
  B : Type
  [nac : NormedAddCommGroup B]
  [nsp : NormedSpace ℂ B]
  [cpl : CompleteSpace B]
  j : B →L[ℂ] ω.E
  inj : Function.Injective j
  F : d.D → UC S × UC S' → B
  F_cont : ∀ φ, Continuous (F φ)
  embeddingActionEq : ∀ φ p, j (F φ p) = ω.ρ p φ.1
  F_le : ∀ φ, ∃ C, ∀ p, ‖F φ p‖ ≤ C * nrm p.1 ^ r * nrm p.2 ^ r
  co_le : ∀ φ φ' : d.D, ∃ C, ∀ p, ‖⟪φ'.1, ω.ρ p φ.1⟫_ℂ‖ ≤ C * nrm p.1 ^ r * hgt p.2 ^ (-(Fintype.card ι : ℝ) / 2)
  lam : B →L[ℂ] ℂ
  lam_N : ∀ φ g h, ∀ n ∈ N', lam (F φ (g, n * h)) = (χ' n)⁻¹ * lam (F φ (g, h))
attribute [instance] Pair.nac Pair.nsp Pair.cpl
def IsCh (N : Subgroup (UC S)) (χ : UC S → ℂ) : Prop := IsClosed (N : Set (UC S)) ∧ Continuous χ ∧
  (∀ n, ‖χ n‖ = 1) ∧ (∀ n ∈ N, ∀ n' ∈ N, χ (n * n') = χ n * χ n') ∧
  ∀ ν : Measure N, ν.IsHaarMeasure → ν.IsMulRightInvariant
def StStep : Prop := ∀ (ι ι' : Type) [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  (S : Matrix ι ι ℂ) (S' : Matrix ι' ι' ℂ), IsHermitianInvolution S → IsHermitianInvolution S' → ∀ (e : Option ι ≃ ι') (N' : Subgroup (UC S'))
  (χ' : UC S' → ℂ) (r : ℝ) (P : Pair S S' N' χ' r), IsCh N' χ' → 0 ≤ r →
  ∀ (σ : URep (UC S)) (lam : ι → ℝ) (lam' : ι' → ℝ) (κ κ' k : ℝ), InfChar σ (fun i => lam i) → Decay σ κ →
  (∀ i, lam' (e (some i)) = lam i + 1 / 2) → lam' (e none) = -(Fintype.card ι : ℝ) / 2 →
  Function.Injective lam' → Spread k lam' → κ' < k → r + 4 * (Fintype.card ι : ℝ) ^ 2 + 1 ≤ κ →
  r + 4 * (Fintype.card ι' : ℝ) ^ 2 + 1 < k →
  (∃ u u' φ, IsKFiniteVector₃ (ur σ) u ∧ IsKFiniteVector₃ (ur σ) u' ∧ ∀ μ : Measure (UC S), μ.IsHaarMeasure →
    ∫ g, starRingEnd ℂ (σ.co u u' g) * P.lam (P.F φ (g, 1)) ∂μ ≠ 0) →
  ∃ σ' : URep (UC S'), InfChar σ' (fun i => lam' i) ∧ Decay σ' κ' ∧ Gen σ' N' χ'
def AntidiagonalForm₂ (m : ℕ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => if j = i.rev then 1 else 0
def AntidiagonalUnipotent (m : ℕ) : Subgroup (UC (AntidiagonalForm₂ m)) := Subgroup.closure {g | UniT g.1}
def antidiagonalWhittakerCharacter (n : ℕ) (c : Fin n → ℂ) (g : UC (AntidiagonalForm₂ (2 * n + 1))) : ℂ := Complex.exp (2 * Real.pi * Complex.I *
  (∑ i : Fin n, c i * mat g ⟨i, by omega⟩ ⟨i + 1, by omega⟩).re)
def ExistsGenericUnitaryRepLargeStep : Prop := ∀ (n : ℕ) (κ : ℝ), ∃ k0 : ℕ, ∀ k ≥ k0, ∀ (a : ℤ) (c : Fin n → ℂ), (∀ i, c i ≠ 0) →
  ∃ σ : URep (UC (AntidiagonalForm₂ (2 * n + 1))), InfChar σ (fun i => (a : ℂ) + (k : ℂ) * (i : ℕ)) ∧ Decay σ κ ∧
    Gen σ (AntidiagonalUnipotent _) (antidiagonalWhittakerCharacter n c)
end UnitaryWhittaker
end
end
section
open MeasureTheory Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer LocalHarmonicAnalysis
variable (κ : Type) [Fintype κ] [DecidableEq κ]
def SplitHermitianForm₃ : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fromBlocks 0 (Complex.I • 1) (-Complex.I • 1) 0
variable {κ}
def InHermitianUpperHalfSpace (Z : Matrix κ κ ℂ) : Prop := ((2 * Complex.I)⁻¹ • (Z - Zᴴ)).PosDef
def gam (Z : Matrix κ κ ℂ) (x : κ → ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * ((x ᵥ* Z) ⬝ᵥ star x))
variable (κ) in
def PolynomialGaussianSpace : Submodule ℂ ((κ → ℂ) → ℂ) := Submodule.span ℂ {f | ∃ (P : MvPolynomial (κ ⊕ κ) ℂ) (Z : Matrix κ κ ℂ),
  InHermitianUpperHalfSpace Z ∧ f = fun x => MvPolynomial.eval (Sum.elim x (star x)) P * gam Z x}
def wd (s : ℂ) (i : κ) (f : (κ → ℂ) → ℂ) (x : κ → ℂ) : ℂ :=
  (fderiv ℝ f x (Pi.single i 1) + s * Complex.I * fderiv ℝ f x (Pi.single i Complex.I)) / 2
def creationOperator : κ ⊕ κ → ((κ → ℂ) → ℂ) → (κ → ℂ) → ℂ :=
  Sum.elim (fun i f x => x i * f x) fun i f x => -(Real.pi * Complex.I)⁻¹ * wd 1 i f x
def bW : κ ⊕ κ → ((κ → ℂ) → ℂ) → (κ → ℂ) → ℂ :=
  Sum.elim (fun i f x => wd (-1) i f x) fun i f x => Real.pi * Complex.I * star (x i) * f x
variable (κ) in
structure OscillatorRepresentation where
  ρ : UC (SplitHermitianForm₃ κ) →* (Lp ℂ 2 (volume : Measure (κ → ℂ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (κ → ℂ)))
  cont : ∀ x, Continuous fun g => ρ g x
  j : PolynomialGaussianSpace κ →ₗ[ℂ] Lp ℂ 2 (volume : Measure (κ → ℂ))
  j_ae : ∀ f, j f =ᵐ[volume] f.1
  Ω : UC (SplitHermitianForm₃ κ) →* Module.End ℂ (PolynomialGaussianSpace κ)
  jΩ : ∀ g f, ρ g (j f) = j (Ω g f)
  a : κ ⊕ κ → Module.End ℂ (PolynomialGaussianSpace κ)
  b : κ ⊕ κ → Module.End ℂ (PolynomialGaussianSpace κ)
  a_eq : ∀ I f, (a I f).1 = creationOperator I f.1
  b_eq : ∀ I f, (b I f).1 = bW I f.1
  aa : ∀ I J, a I * a J = a J * a I
  bb : ∀ I J, b I * b J = b J * b I
  ba : ∀ I J, b I * a J - a J * b I = if I = J then 1 else 0
  Ωa : ∀ g I, Ω g * a I = (∑ J, mat g J I • a J) * Ω g
  Ωb : ∀ g I, Ω g * b I = (∑ J, mat g⁻¹ I J • b J) * Ω g
  Ωγ : ∀ g Z (f : PolynomialGaussianSpace κ), InHermitianUpperHalfSpace Z → f.1 = gam Z →
    IsUnit ((mat g).toBlocks₂₁ * Z + (mat g).toBlocks₂₂).det ∧
    InHermitianUpperHalfSpace (((mat g).toBlocks₁₁ * Z + (mat g).toBlocks₁₂) * ((mat g).toBlocks₂₁ * Z + (mat g).toBlocks₂₂)⁻¹) ∧
    (Ω g f).1 = (((mat g).toBlocks₂₁ * Z + (mat g).toBlocks₂₂).det)⁻¹ •
      gam (((mat g).toBlocks₁₁ * Z + (mat g).toBlocks₁₂) * ((mat g).toBlocks₂₁ * Z + (mat g).toBlocks₂₂)⁻¹)
  ΩP : ∀ g (f : PolynomialGaussianSpace κ), (mat g).toBlocks₂₁ = 0 → ∀ x, (Ω g f).1 x = star (mat g).toBlocks₁₁.det *
    gam ((mat g).toBlocks₁₂ * (mat g).toBlocks₁₁ᴴ) x * f.1 (x ᵥ* (mat g).toBlocks₁₁)
  der : ∀ X γ, IsOneParameterSubgroup₂ X γ → ∀ f, HasDerivAt (fun t => ρ (γ t) (j f)) (j ((∑ I, ∑ J, X I J • (a I * b J)) f)) 0
  cont2 : ∀ f, Continuous fun p : UC (SplitHermitianForm₃ κ) × (κ → ℂ) => (Ω p.1 f).1 p.2
  grow : ∀ A : ℕ, ∃ r : ℝ, ∀ f, ∃ C, ∀ g x, ‖(Ω g f).1 x‖ ≤ C * nrm g ^ r * (1 + ‖x‖) ^ (-(A : ℝ))
def OscillatorRepresentationExists : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Nonempty (OscillatorRepresentation κ)
end UnitaryWhittaker
end
end
section
open Matrix
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer
def SHc (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 0 1 1 0
def SGc (n : ℕ) : Matrix ((Fin n ⊕ Fin n) ⊕ Unit) ((Fin n ⊕ Fin n) ⊕ Unit) ℂ := fromBlocks (SHc n) 0 0 1
def NGc (n : ℕ) : Subgroup (UC (SGc n)) := (unipotentRadicalGL (Sum.elim (wtB n) 0) ℂ).subgroupOf _
def unitaryGenericCharacter (n : ℕ) (c c' : ℂ) (g : UC (SGc n)) : ℂ := Complex.exp (2 * Real.pi * Complex.I *
  (c * supA (mat g).toBlocks₁₁.toBlocks₁₁ + c' * ∑ i, eA n ℂ i * mat g (.inl (.inl i)) (.inr ())).re)
def ExistsGenericUnitaryRepLargeStepTwoConst : Prop := ∀ (n : ℕ) (κ : ℝ), ∃ k0 : ℕ, ∀ k ≥ k0, ∀ (a : ℤ) (c c' : ℂ), c ≠ 0 → c' ≠ 0 →
  ∀ e : (Fin n ⊕ Fin n) ⊕ Unit ≃ Fin (2 * n + 1), ∃ σ : URep (UC (SGc n)),
    InfChar σ (fun i => (a : ℂ) + (k : ℂ) * (e i : ℕ)) ∧ Decay σ κ ∧ Gen σ (NGc n) (unitaryGenericCharacter n c c')
def StTwist : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ), IsHermitianInvolution S →
  ∀ (σ : URep (UC S)) (c : ℤ), ∃ σ' : URep (UC S), (∀ lam, InfChar σ lam → InfChar σ' fun i => lam i + c) ∧
    (∀ κ, Decay σ κ → Decay σ' κ) ∧ ∀ N χ, (∀ u ∈ N, (mat u).det = 1) → Gen σ N χ → Gen σ' N χ
open MeasureTheory in
def DeterminacyOfMoments : Prop := ∀ (κ : Type) [Fintype κ] (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (p : Y → κ → ℂ) (G : Y → ℂ),
  Measurable p → (∀ R : ℝ, Integrable (fun y => G y * Real.exp (R * ‖p y‖)) μ) →
  (∀ P : MvPolynomial (κ ⊕ κ) ℂ, ∫ y, G y * MvPolynomial.eval (Sum.elim (p y) (star (p y))) P ∂μ = 0) →
  ∀ φ : (κ → ℂ) → ℂ, Measurable φ → (∃ C, ∀ x, ‖φ x‖ ≤ C) → ∫ y, G y * φ (p y) ∂μ = 0
end UnitaryWhittaker
end
end
section
open MeasureTheory Matrix
open scoped Kronecker
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer LocalHarmonicAnalysis
def GaussianGeneratedSubmodule {κ : Type} [Fintype κ] [DecidableEq κ] (O : OscillatorRepresentation κ) : Submodule ℂ (PolynomialGaussianSpace κ) :=
  sInf {W | (∀ f : PolynomialGaussianSpace κ, f.1 = gam (Complex.I • 1) → f ∈ W) ∧ ∀ I, ∀ f ∈ W, O.a I f ∈ W ∧ O.b I f ∈ W}
def ExistsPairIntegralFunctional : Prop := ∀ (ι ι' κ : Type) [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
  [DecidableEq κ] (S : Matrix ι ι ℂ) (S' : Matrix ι' ι' ℂ), IsHermitianInvolution S → IsHermitianInvolution S' → ∀ (O : OscillatorRepresentation κ)
  (Q : Matrix (κ ⊕ κ) (ι × ι') ℂ) (em : UC S × UC S' →* UC (SplitHermitianForm₃ κ)), Q * Qᴴ = 1 → Qᴴ * Q = 1 →
  (∀ p, mat (em p) = Q * (mat p.1 ⊗ₖ mat p.2) * Qᴴ) → ∀ A : ℕ, ∃ r : ℝ, 0 ≤ r ∧
  ∀ (N' : Subgroup (UC S')) (χ' : UC S' → ℂ) (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (x : Y → κ → ℂ)
    (c : Y → ℂ), Measurable x → Measurable c → Integrable (fun y => ‖c y‖ * (1 + ‖x y‖) ^ (-(A : ℝ))) μ →
    (∀ (f : PolynomialGaussianSpace κ) g h, ∀ n ∈ N', ∫ y, c y * (O.Ω (em (g, n * h)) f).1 (x y) ∂μ =
      (χ' n)⁻¹ * ∫ y, c y * (O.Ω (em (g, h)) f).1 (x y) ∂μ) →
    ∃ P : Pair S S' N' χ' r, ∀ f ∈ GaussianGeneratedSubmodule O, ∃ φ, ∀ p, P.lam (P.F φ p) = ∫ y, c y * (O.Ω (em p) f).1 (x y) ∂μ
end UnitaryWhittaker
end
end
section
open Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.OscillatorCoefficientDecay
variable {P R : Type} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R] {A : Type} [Ring A] [Algebra ℂ A]
def TT (a b : P → A) : Matrix P P ℂ →ₗ[ℂ] A where
  toFun M := ∑ p : P × P, M p.1 p.2 • (a p.1 * b p.2)
  map_add' M N := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c M := by simp [mul_smul, Finset.smul_sum]
theorem TT_apply (a b : P → A) (M : Matrix P P ℂ) : TT a b M = ∑ I, ∑ J, M I J • (a I * b J) :=
  Fintype.sum_prod_type' (f := fun I J => M I J • (a I * b J))
variable {a b : P → A}
theorem term (ba : ∀ I J, b I * a J - a J * b I = if I = J then 1 else 0) (I J K L : P) :
    a I * b J * (a K * b L) = a I * a K * (b J * b L) + if J = K then a I * b L else 0 := by
  have h : b J * a K = a K * b J + if J = K then 1 else 0 := by rw [← ba]; abel
  calc _ = a I * (b J * a K) * b L := by simp only [mul_assoc]
    _ = _ := by rw [h]; split_ifs <;> simp [mul_add, add_mul, mul_assoc]
theorem TT_mul (ba : ∀ I J, b I * a J - a J * b I = if I = J then 1 else 0) (M N : Matrix P P ℂ) :
    TT a b M * TT a b N = (∑ p : P × P, ∑ q : P × P, (M p.1 p.2 * N q.1 q.2) • (a p.1 * a q.1 * (b p.2 * b q.2))) +
      TT a b (M * N) := by
  have e : TT a b (M * N) = ∑ p : P × P, ∑ q : P × P, (M p.1 p.2 * N q.1 q.2) • if p.2 = q.1 then a p.1 * b q.2 else 0 := by
    simp only [Fintype.sum_prod_type, TT_apply, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    symm; rw [Finset.sum_eq_single J]
    · simp
    · intro K _ h; simp [Ne.symm h]
    · simp
  rw [e, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← smul_add, ← term ba]
  simp only [TT, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  exact Finset.sum_comm
theorem TT_commutator (aa : ∀ I J, a I * a J = a J * a I) (bb : ∀ I J, b I * b J = b J * b I)
    (ba : ∀ I J, b I * a J - a J * b I = if I = J then 1 else 0) (M N : Matrix P P ℂ) :
    TT a b (M * N - N * M) = TT a b M * TT a b N - TT a b N * TT a b M := by
  rw [TT_mul ba, TT_mul ba, map_sub, add_sub_add_comm, Finset.sum_comm (f := fun (p q : P × P) => (N p.1 p.2 * M q.1 q.2) • _)]
  have : ∀ p q : P × P, (M p.1 p.2 * N q.1 q.2) • (a p.1 * a q.1 * (b p.2 * b q.2)) =
      (N q.1 q.2 * M p.1 p.2) • (a q.1 * a p.1 * (b q.2 * b p.2)) := fun p q => by
    rw [aa, bb, mul_comm]
  simp only [this, sub_self, zero_add]
def aQ (Q : Matrix P R ℂ) (a : P → A) (p : R) : A := ∑ I, Q I p • a I
def bQ (Q : Matrix P R ℂ) (b : P → A) (p : R) : A := ∑ J, star (Q J p) • b J
variable {Q : Matrix P R ℂ}
theorem aQ_mul_comm (aa : ∀ I J, a I * a J = a J * a I) (p q : R) : aQ Q a p * aQ Q a q = aQ Q a q * aQ Q a p := by
  simp only [aQ, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by rw [aa, mul_comm (Q I p)]
theorem bQ_mul_comm (bb : ∀ I J, b I * b J = b J * b I) (p q : R) : bQ Q b p * bQ Q b q = bQ Q b q * bQ Q b p := by
  simp only [bQ, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by rw [bb, mul_comm (star (Q I p))]
theorem ab_Q (q2 : Qᴴ * Q = 1) (ba : ∀ I J, b I * a J - a J * b I = if I = J then 1 else 0) (p q : R) :
    bQ Q b p * aQ Q a q - aQ Q a q * bQ Q b p = if p = q then 1 else 0 := by
  have e : (if p = q then (1 : A) else 0) = algebraMap ℂ A ((Qᴴ * Q) p q) := by
    rw [q2, Matrix.one_apply]; split_ifs <;> simp
  have h1 : bQ Q b p * aQ Q a q = ∑ J, ∑ K, (star (Q J p) * Q K q) • (b J * a K) := by
    simp only [aQ, bQ, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    exact Finset.sum_comm
  have h2 : aQ Q a q * bQ Q b p = ∑ J, ∑ K, (star (Q J p) * Q K q) • (a K * b J) := by
    simp only [aQ, bQ, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by rw [mul_comm (Q J q)]
  rw [e, Matrix.mul_apply, map_sum, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub, ba, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Algebra.algebraMap_eq_smul_one, conjTranspose_apply]
theorem sum_comm_four₄ {X : Type} [AddCommMonoid X] {I J : Type} [Fintype I] [Fintype J] (f : P → P → I → J → X) :
    ∑ i, ∑ j, ∑ p, ∑ q, f i j p q = ∑ p, ∑ q, ∑ i, ∑ j, f i j p q :=
  calc _ = ∑ i, ∑ p, ∑ j, ∑ q, f i j p q := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ j, ∑ q, f i j p q := Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ q, ∑ j, f i j p q := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
theorem TT_conj (M : Matrix R R ℂ) : TT a b (Q * M * Qᴴ) = ∑ p, ∑ q, M p q • (aQ Q a p * bQ Q b q) := by
  have r : ∀ p q, M p q • (aQ Q a p * bQ Q b q) = ∑ I, ∑ J, (Q I p * M p q * star (Q J q)) • (a I * b J) := fun p q => by
    simp only [aQ, bQ, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring_nf
  simp only [r, TT_apply]
  rw [← sum_comm_four₄]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.sum_smul]
  exact Finset.sum_comm
end UnitaryWhittaker.OscillatorCoefficientDecay
end
end
section
open Matrix PowerSeries Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace PP
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
def g (a : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun j => a ^ j
theorem g_eq (a : ℂ) : g a = 1 + C a * X * g a := by
  ext n; cases n
  · simp [g]
  · rw [mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_one]; simp [g, pow_succ']
theorem g_mul {a b : ℂ} (h : a ≠ b) : X * (g a * g b) = C (a - b)⁻¹ * (g a - g b) := by
  have e : (C (a - b)⁻¹ : ℂ⟦X⟧) * (C a - C b) = 1 := by rw [← map_sub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 h), map_one]
  linear_combination (C (a - b)⁻¹ * g a) * g_eq b - (C (a - b)⁻¹ * g b) * g_eq a - (X * g a * g b) * e
theorem step (s : Finset ι) (c a : ι → ℂ) (b : ℂ) (h : ∀ i ∈ s, a i ≠ b) :
    (1 - X * g b) * (1 - X * ∑ i ∈ s, C (c i) * g (a i)) =
    1 - X * (C (1 + ∑ i ∈ s, c i * (a i - b)⁻¹) * g b + ∑ i ∈ s, C (c i * (1 - (a i - b)⁻¹)) * g (a i)) := by
  have : X * g b * ∑ i ∈ s, C (c i) * g (a i) = ∑ i ∈ s, C (c i) * g (a i) -
      ∑ i ∈ s, C (c i * (1 - (a i - b)⁻¹)) * g (a i) - C (∑ i ∈ s, c i * (a i - b)⁻¹) * g b := by
    rw [map_sum, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [map_mul, map_sub, map_one]
    linear_combination C (c i) * g_mul (h i hi)
  rw [map_add, map_one]
  linear_combination X * this
theorem pf (l : ι → ℂ) (hl : Function.Injective l) (s : Finset ι) : ∃ c : ι → ℂ, ∑ i ∈ s, c i = s.card ∧
    ∀ δ, ∏ i ∈ s, (1 - X * g (l i + δ)) = 1 - X * ∑ i ∈ s, C (c i) * g (l i + δ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert b s hb ih =>
    obtain ⟨c, h1, h2⟩ := ih
    let c' := fun i => c i * (1 - (l i - l b)⁻¹)
    have e : ∀ (f : ι → ℂ → ℂ⟦X⟧) x, ∑ i ∈ s, f i (Function.update c' b x i) = ∑ i ∈ s, f i (c' i) := fun f x =>
      sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hb)]
    refine ⟨Function.update c' b (1 + ∑ i ∈ s, c i * (l i - l b)⁻¹), ?_, fun δ => ?_⟩
    · rw [sum_insert hb, card_insert_of_notMem hb, Function.update_self, sum_update_of_notMem hb]
      simp only [c', mul_sub, sum_sub_distrib, mul_one, h1]; push_cast; ring
    · rw [prod_insert hb, sum_insert hb, h2, step s c _ _ fun i hi e =>
        ne_of_mem_of_not_mem hi hb (hl (add_right_cancel e)), Function.update_self,
        e fun i x => C x * g (l i + δ)]
      simp only [add_sub_add_right_eq_sub, c']
theorem pp_eq_neg_coeff_prod (lam : ι → ℂ) (k : ℕ) :
    pp lam k = -coeff (k + 1) (∏ i, (1 - X * g (lam i + ((Fintype.card ι : ℂ) - 1) / 2))) := by
  rw [pp]; congr 2
  refine prod_congr rfl fun i _ => ?_
  rw [show lam i + ((Fintype.card ι : ℂ) + 1) / 2 = lam i + ((Fintype.card ι : ℂ) - 1) / 2 + 1 by ring, map_add _ _ (1 : ℂ),
    map_one]
  change _ * g _ = _
  linear_combination g_eq (lam i + ((Fintype.card ι : ℂ) - 1) / 2)
theorem cf (s : Finset ι) (c a : ι → ℂ) (k : ℕ) :
    -coeff (k + 1) (1 - X * ∑ i ∈ s, C (c i) * g (a i)) = ∑ i ∈ s, c i * a i ^ k := by
  rw [map_sub, coeff_succ_X_mul, coeff_one, map_sum]; simp [g]
theorem binom {M W : Type} [Ring M] [Algebra ℂ M] [AddCommGroup W] [Module ℂ W] (τ : M →ₗ[ℂ] W) (z y : M) (δ : ℂ)
    (k : ℕ) : τ (z * (y + algebraMap ℂ M δ) ^ k) = ∑ j ∈ range (k + 1), (δ ^ (k - j) * k.choose j) • τ (z * y ^ j) := by
  rw [(Algebra.commutes δ y).symm |> Commute.add_pow, mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_smul, ← map_pow, ← map_natCast (algebraMap ℂ M), mul_assoc, ← map_mul, ← mul_assoc, ← Algebra.commutes,
    ← Algebra.smul_def]
theorem trans {M W : Type} [Ring M] [Algebra ℂ M] [AddCommGroup W] [Module ℂ W] (τ : M →ₗ[ℂ] W) (z y : M) (δ : ℂ)
    {c a : ι → ℂ} {w : W} (h : ∀ j, τ (z * y ^ j) = (∑ i, c i * a i ^ j) • w) (k : ℕ) :
    τ (z * (y + algebraMap ℂ M δ) ^ k) = (∑ i, c i * (a i + δ) ^ k) • w := by
  simp only [binom, h, smul_smul, ← sum_smul, add_pow, mul_sum]
  rw [sum_comm]; congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem cont_prod {Y : Type} [TopologicalSpace Y] (f : ι → Y → ℂ⟦X⟧) (h : ∀ i k, Continuous fun y => coeff k (f i y))
    (s : Finset ι) : ∀ k, Continuous fun y => coeff k (∏ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty => intro k; simpa using continuous_const
  | insert b s hb ih =>
    intro k; simp only [prod_insert hb, coeff_mul]
    exact continuous_finsetSum _ fun p _ => (h _ _).mul (ih _)
theorem continuous_pp (k : ℕ) : Continuous fun lam : ι → ℂ => pp lam k := by
  simp only [pp_eq_neg_coeff_prod]
  refine (cont_prod _ (fun i k => ?_) _ _).neg
  cases k
  · simpa using continuous_const
  · simp only [map_sub, coeff_succ_X_mul, g, coeff_mk]; fun_prop
theorem pp_add_const (lam : ι → ℂ) (δ : ℂ) (k : ℕ) :
    pp (fun i => lam i + δ) k = ∑ j ∈ range (k + 1), (δ ^ (k - j) * k.choose j) * pp lam j := by
  have key : ∀ lam : ι → ℂ, Function.Injective lam →
      pp (fun i => lam i + δ) k = ∑ j ∈ range (k + 1), (δ ^ (k - j) * k.choose j) * pp lam j := fun lam hl => by
    obtain ⟨c, -, h⟩ := pf lam hl univ
    simp only [pp_eq_neg_coeff_prod, add_assoc, h, cf]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [add_comm δ, ← add_assoc, add_pow, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  let m : ι → ℂ := fun i => (Fintype.equivFin ι i : ℕ)
  have hm : Function.Injective m := fun i j e => (Fintype.equivFin ι).injective (Fin.ext (by simpa [m] using e))
  have ct : Continuous fun t : ℂ => fun i => lam i + t * m i := by fun_prop
  have d : Dense (Set.range fun p : ι × ι => (lam p.2 - lam p.1) / (m p.1 - m p.2))ᶜ :=
    (Set.countable_range _).dense_compl ℂ
  have := Continuous.ext_on d (f := fun t => pp (fun i => lam i + t * m i + δ) k)
    (g := fun t => ∑ j ∈ range (k + 1), (δ ^ (k - j) * k.choose j) * pp (fun i => lam i + t * m i) j)
    ((continuous_pp k).comp (by fun_prop)) (continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_pp j).comp ct))
    fun t ht => key _ fun i j e => by
      by_contra ne
      refine ht ⟨(i, j), ?_⟩
      have := sub_ne_zero.2 (hm.ne ne)
      simp only at e ⊢
      field_simp; linear_combination -e
  simpa using congrFun this 0
end PP
open PP
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
theorem tr_shift {A : Type} [Ring A] [Algebra ℂ A] {E : Matrix ι ι A} {lam : ι → ℂ}
    (h : ∀ k, (E ^ k).trace = algebraMap ℂ A (pp lam k)) (δ : ℂ) (k : ℕ) :
    ((E + algebraMap ℂ _ δ) ^ k).trace = algebraMap ℂ A (pp (fun i => lam i + δ) k) := by
  have := binom (Matrix.traceLinearMap ι ℂ A) 1 E δ k
  simp only [one_mul, traceLinearMap_apply, h] at this
  rw [this, pp_add_const, map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_mul (algebraMap ℂ A), ← Algebra.smul_def]
theorem sub_card {A : Type} [Ring A] [Algebra ℂ A] (E : Matrix ι ι A) :
    E - Fintype.card ι • 1 = E + algebraMap ℂ _ (-(Fintype.card ι : ℂ)) := by
  rw [map_neg, map_natCast, nsmul_one, sub_eq_add_neg]
theorem trace_pow_eq_pp_dual (e : Option ι ≃ ι') {lam : ι → ℂ} {lam' : ι' → ℂ} (h1 : ∀ i, lam' (e (some i)) = lam i + 1 / 2)
    (h0 : lam' (e none) = -(Fintype.card ι : ℂ) / 2) (hi : Function.Injective lam') : ∃ s : ℕ → ℂ,
    (∀ (A W : Type) [Ring A] [Algebra ℂ A] [AddCommGroup W] [Module ℂ W] (τ : A →ₗ[ℂ] W) (w : W) (E : Matrix ι ι A),
      (∀ k, τ (E ^ k).trace = pp lam k • w) → ∀ k, τ (shT E k) = s k • w) ∧
    ∀ (A : Type) [Ring A] [Algebra ℂ A] (E : Matrix ι' ι' A), (∀ k, shT E k = algebraMap ℂ A (s k)) →
      ∀ k, (E ^ k).trace = algebraMap ℂ A (pp lam' k) := by
  have cd : (Fintype.card ι' : ℂ) = Fintype.card ι + 1 := by
    rw [← Fintype.card_congr e, Fintype.card_option]; push_cast; rfl
  have hl : Function.Injective lam := fun i j x =>
    Option.some_injective _ (e.injective (hi (by rw [h1, h1, x])))
  obtain ⟨c, hc, h⟩ := pf lam hl univ
  let l := fun i => lam i + ((Fintype.card ι : ℂ) - 1) / 2
  have p1 : ∀ k, pp lam k = ∑ i, c i * l i ^ k := fun k => by rw [pp_eq_neg_coeff_prod, h, cf]
  have nz : ∀ i, l i + 1 ≠ 0 := fun i x => by
    have : lam' (e (some i)) = lam' (e none) := by rw [h1, h0]; simp only [l] at x; linear_combination x
    exact Option.some_ne_none _ (e.injective (hi this))
  have p2 : ∀ k, pp lam' k = (1 + ∑ i, c i * (l i + 1 - 0)⁻¹) * 0 ^ k +
      ∑ i, c i * (1 - (l i + 1 - 0)⁻¹) * (l i + 1) ^ k := fun k => by
    rw [pp_eq_neg_coeff_prod, ← e.prod_comp, Fintype.prod_option, h0, cd]
    have : ∀ i, lam i + 1 / 2 + ((Fintype.card ι : ℂ) + 1 - 1) / 2 = lam i + (((Fintype.card ι : ℂ) - 1) / 2 + 1) :=
      fun i => by ring
    simp only [h1, this]
    rw [h, show -(Fintype.card ι : ℂ) / 2 + ((Fintype.card ι : ℂ) + 1 - 1) / 2 = 0 by ring]
    simp only [← add_assoc]
    rw [step univ c (fun i => l i + 1) 0 fun i _ => nz i, map_sub, coeff_succ_X_mul, coeff_one, map_add, map_sum]
    simp [g, -map_mul, -map_add, add_comm]
  refine ⟨fun k => ∑ i, (c i * l i) * (l i + -(Fintype.card ι : ℂ)) ^ k, fun A W _ _ _ _ τ w E hE k => ?_,
    fun A _ _ E hE k => ?_⟩
  · rw [shT, sub_card]
    exact trans (τ ∘ₗ Matrix.traceLinearMap ι ℂ A) E E _ (fun j => by
      rw [← pow_succ', LinearMap.comp_apply, traceLinearMap_apply, hE, p1]; simp only [pow_succ', mul_assoc]) k
  · cases k with
    | zero =>
      rw [p2, pow_zero, trace_one, ← map_natCast (algebraMap ℂ A), cd]; congr 1
      simp only [pow_zero, mul_one, mul_sub, sum_sub_distrib, hc, card_univ]; ring
    | succ k =>
      have := trans (Matrix.traceLinearMap ι' ℂ A) E (E - Fintype.card ι' • 1) (Fintype.card ι') (w := 1)
        (fun j => (hE j).trans (Algebra.algebraMap_eq_smul_one _)) k
      rw [map_natCast, nsmul_one, sub_add_cancel, ← pow_succ', traceLinearMap_apply] at this
      rw [this, p2, ← Algebra.algebraMap_eq_smul_one, zero_pow k.succ_ne_zero, mul_zero, zero_add, cd]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have := nz i
      rw [show l i + -(Fintype.card ι : ℂ) + (Fintype.card ι + 1) = l i + 1 by ring, sub_zero, pow_succ]
      field_simp; ring
end UnitaryWhittaker
end
end
section
open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.O
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def q (Z : Matrix κ κ ℂ) (x : κ → ℂ) : ℂ := ∑ i, ∑ j, x i * Z i j * conj (x j)
theorem q_eq (Z : Matrix κ κ ℂ) (x : κ → ℂ) : (x ᵥ* Z) ⬝ᵥ star x = q Z x := by
  simp only [q, dotProduct, vecMul, Finset.sum_mul, Pi.star_apply, RCLike.star_def]
  exact Finset.sum_comm
theorem gam_eq (Z : Matrix κ κ ℂ) (x : κ → ℂ) : gam Z x = Complex.exp (Real.pi * Complex.I * q Z x) := by
  rw [gam, q_eq]
theorem q_add (Z W : Matrix κ κ ℂ) (x : κ → ℂ) : q (Z + W) x = q Z x + q W x := by
  simp [q, mul_add, add_mul, Finset.sum_add_distrib]
theorem q_smul (c : ℂ) (Z : Matrix κ κ ℂ) (x : κ → ℂ) : q (c • Z) x = c * q Z x := by
  simp only [q, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem q_sub (Z W : Matrix κ κ ℂ) (x : κ → ℂ) : q (Z - W) x = q Z x - q W x := by
  simp [q, mul_sub, sub_mul, Finset.sum_sub_distrib]
theorem q_conj (Z : Matrix κ κ ℂ) (x : κ → ℂ) : conj (q Z x) = q Zᴴ x := by
  simp only [q, map_sum, map_mul, Complex.conj_conj, conjTranspose_apply, RCLike.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem gam_add (Z W : Matrix κ κ ℂ) (x : κ → ℂ) : gam (Z + W) x = gam Z x * gam W x := by
  simp only [gam_eq, q_add, mul_add, Complex.exp_add]
theorem gam_conj (Z W : Matrix κ κ ℂ) (x : κ → ℂ) : conj (gam Z x) * gam W x = gam (W - Zᴴ) x := by
  simp only [gam_eq, q_sub, ← Complex.exp_conj, ← Complex.exp_add, map_mul, q_conj, Complex.conj_ofReal,
    Complex.conj_I]
  congr 1; ring
theorem norm_gam (Z : Matrix κ κ ℂ) (x : κ → ℂ) : ‖gam Z x‖ = Real.exp (-(Real.pi * (q Z x).im)) := by
  rw [gam_eq, Complex.norm_exp]; congr 1; simp
theorem q_cont (Z : Matrix κ κ ℂ) : Continuous (q Z) := by unfold q; fun_prop
theorem q_real (Z : Matrix κ κ ℂ) (x : κ → ℂ) (r : ℝ) : q Z (r • x) = (r : ℂ) ^ 2 * q Z x := by
  simp only [q, Finset.mul_sum, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem q_im (Z : Matrix κ κ ℂ) (x : κ → ℂ) : q ((2 * Complex.I)⁻¹ • (Z - Zᴴ)) x = (q Z x).im := by
  rw [q_smul, q_sub, ← q_conj, Complex.sub_conj]
  have := Complex.I_ne_zero
  push_cast; field_simp
theorem Hp_pos {Z : Matrix κ κ ℂ} (h : InHermitianUpperHalfSpace Z) {x : κ → ℂ} (hx : x ≠ 0) : 0 < (q Z x).im := by
  have := h.dotProduct_mulVec_pos (x := star x) (by simpa using hx)
  rw [star_star, dotProduct_mulVec, q_eq, q_im] at this
  exact_mod_cast this
theorem Hp_lower {Z : Matrix κ κ ℂ} (h : InHermitianUpperHalfSpace Z) : ∃ c > 0, ∀ x, c * ‖x‖ ^ 2 ≤ (q Z x).im := by
  obtain ⟨c, hc, H⟩ := (isCompact_sphere (0 : κ → ℂ) 1).exists_forall_le'
    (f := fun x => (q Z x).im) (a := 0) (Complex.continuous_im.comp (q_cont Z)).continuousOn
    (fun x hx => Hp_pos h (by rintro rfl; simp at hx))
  refine ⟨c, hc, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, q]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := H (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  have h2 : q Z x = (‖x‖ : ℂ) ^ 2 * q Z (‖x‖⁻¹ • x) := by
    rw [← q_real, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [h2, ← Complex.ofReal_pow, Complex.im_ofReal_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)
theorem q_le (Z : κ → κ → ℂ) (x : κ → ℂ) : ‖q Z x‖ ≤ (Fintype.card κ : ℝ) ^ 2 * ‖x‖ ^ 2 * ‖Z‖ := by
  have : ∀ i j, ‖x i * Z i j * conj (x j)‖ ≤ ‖x‖ ^ 2 * ‖Z‖ := fun i j => by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have h1 := norm_le_pi_norm x i
    have h2 := norm_le_pi_norm x j
    have h3 := (norm_le_pi_norm (Z i) j).trans (norm_le_pi_norm Z i)
    calc _ ≤ ‖x‖ * ‖Z‖ * ‖x‖ := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ i : κ, ∑ j : κ, ‖x‖ ^ 2 * ‖Z‖ := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => this i j))
    _ = _ := by simp; ring
theorem Hp_sub {Z W : Matrix κ κ ℂ} (hZ : InHermitianUpperHalfSpace Z) (hW : InHermitianUpperHalfSpace W) : InHermitianUpperHalfSpace (W - Zᴴ) := by
  have := Matrix.PosDef.add hZ hW
  unfold InHermitianUpperHalfSpace; convert this using 1
  rw [← smul_add]; congr 1; simp only [conjTranspose_sub, conjTranspose_conjTranspose]; abel
theorem Hp_I : InHermitianUpperHalfSpace (Complex.I • (1 : Matrix κ κ ℂ)) := by
  unfold InHermitianUpperHalfSpace; convert Matrix.PosDef.one (n := κ) (R := ℂ) using 1
  rw [conjTranspose_smul, conjTranspose_one, ← sub_smul, smul_smul]
  have : (2 * Complex.I)⁻¹ * (Complex.I - star Complex.I) = 1 := by
    have := Complex.I_ne_zero
    rw [inv_mul_eq_one₀ (by simpa)]; simp; ring
  rw [this, one_smul]
theorem Hp_det {Z : Matrix κ κ ℂ} (h : InHermitianUpperHalfSpace Z) : IsUnit Z.det := by
  rw [isUnit_iff_ne_zero, Ne, ← Matrix.exists_vecMul_eq_zero_iff]
  rintro ⟨v, hv, h0⟩
  have := Hp_pos h hv
  rw [← q_eq, h0] at this; simp at this

def Dec (f : (κ → ℂ) → ℂ) : Prop := ∃ C c : ℝ, 0 < c ∧ ∀ x, ‖f x‖ ≤ C * Real.exp (-(c * ‖x‖ ^ 2))
theorem Dec.nonneg {C c : ℝ} {f : (κ → ℂ) → ℂ} (h : ∀ x, ‖f x‖ ≤ C * Real.exp (-(c * ‖x‖ ^ 2))) : 0 ≤ C := by
  simpa using (norm_nonneg _).trans (h 0)
theorem dec_gam {Z : Matrix κ κ ℂ} (h : InHermitianUpperHalfSpace Z) : Dec (gam Z) := by
  obtain ⟨c, hc, H⟩ := Hp_lower h
  refine ⟨1, Real.pi * c, by positivity, fun x => ?_⟩
  rw [norm_gam, one_mul, Real.exp_le_exp, neg_le_neg_iff, mul_assoc]
  exact mul_le_mul_of_nonneg_left (H x) Real.pi_pos.le
theorem Dec.add {f g : (κ → ℂ) → ℂ} (hf : Dec f) (hg : Dec g) : Dec (f + g) := by
  obtain ⟨C, c, hc, H⟩ := hf
  obtain ⟨C', c', hc', H'⟩ := hg
  refine ⟨C + C', min c c', lt_min hc hc', fun x => (norm_add_le _ _).trans ?_⟩
  have := Dec.nonneg H; have := Dec.nonneg H'
  rw [add_mul]
  refine add_le_add ((H x).trans ?_) ((H' x).trans ?_) <;> gcongr <;> simp
theorem absorb {c : ℝ} (hc : 0 < c) (R t : ℝ) :
    Real.exp (R * t) * Real.exp (-(c * t ^ 2)) ≤ Real.exp (R ^ 2 / (2 * c)) * Real.exp (-(c / 2 * t ^ 2)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have : 0 ≤ (R - c * t) ^ 2 / (2 * c) := by positivity
  have e : (R - c * t) ^ 2 / (2 * c) = R ^ 2 / (2 * c) - R * t + c / 2 * t ^ 2 := by field_simp; ring
  linarith
theorem Dec.mul {f m : (κ → ℂ) → ℂ} (hf : Dec f) {A R : ℝ} (hm : ∀ x, ‖m x‖ ≤ A * Real.exp (R * ‖x‖)) :
    Dec (fun x => m x * f x) := by
  obtain ⟨C, c, hc, H⟩ := hf
  have := Dec.nonneg H
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hm 0)
  refine ⟨A * C * Real.exp (R ^ 2 / (2 * c)), c / 2, by positivity, fun x => ?_⟩
  calc _ ≤ (A * Real.exp (R * ‖x‖)) * (C * Real.exp (-(c * ‖x‖ ^ 2))) := by
        rw [norm_mul]; exact mul_le_mul (hm x) (H x) (norm_nonneg _) (by positivity)
    _ = A * C * (Real.exp (R * ‖x‖) * Real.exp (-(c * ‖x‖ ^ 2))) := by ring
    _ ≤ _ := by rw [mul_assoc (A * C)]; exact mul_le_mul_of_nonneg_left (absorb hc _ _) (by positivity)
theorem Dec.bdd {f : (κ → ℂ) → ℂ} (hf : Dec f) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, c, hc, H⟩ := hf
  have := Dec.nonneg H
  refine ⟨C, fun x => (H x).trans (mul_le_of_le_one_right this ?_)⟩
  rw [Real.exp_le_one_iff, neg_nonpos]; positivity
theorem int_w : Integrable (fun x : κ → ℂ => ((1 + ‖x‖ ^ 2) ^ (Fintype.card κ + 1))⁻¹) := by
  have := integrable_rpow_neg_one_add_norm_sq (E := κ → ℂ) (μ := volume) (r := 2 * (Fintype.card κ + 1 : ℕ))
    (by simp [Module.finrank_pi_fintype]; linarith)
  refine this.congr (.of_forall fun x => ?_)
  simp only []
  rw [show -(2 * ((Fintype.card κ + 1 : ℕ) : ℝ)) / 2 = -((Fintype.card κ + 1 : ℕ) : ℝ) by ring,
    Real.rpow_neg (by positivity), Real.rpow_natCast]
theorem int_gauss {c : ℝ} (hc : 0 < c) : Integrable (fun x : κ → ℂ => Real.exp (-(c * ‖x‖ ^ 2))) := by
  set n := Fintype.card κ + 1
  refine (int_w.const_mul (Real.exp c * n.factorial / c ^ n)).mono' (by fun_prop) (.of_forall fun x => ?_)
  have h := Real.pow_div_factorial_le_exp (c * (1 + ‖x‖ ^ 2)) (by positivity) n
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
  rw [mul_add, mul_one, Real.exp_add, ← mul_one_add, mul_pow, div_le_iff₀ (by positivity)] at h
  rw [← div_eq_mul_inv, div_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
theorem Dec.int {f : (κ → ℂ) → ℂ} (hf : Dec f) (hm : AEStronglyMeasurable f volume) : Integrable f := by
  obtain ⟨C, c, hc, H⟩ := hf
  exact ((int_gauss hc).const_mul C).mono' hm (.of_forall H)
theorem Dec.memLp {f : (κ → ℂ) → ℂ} (hf : Dec f) (hm : AEStronglyMeasurable f volume) : MemLp f 2 := by
  obtain ⟨C, hC⟩ := hf.bdd
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((hf.int hm).norm.const_mul C).mono' (hm.norm.pow 2) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), sq]; gcongr; exact hC x
end UnitaryWhittaker.O
end
end
section
open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.O
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem gam_mem {Z : Matrix κ κ ℂ} (h : InHermitianUpperHalfSpace Z) : gam Z ∈ PolynomialGaussianSpace κ :=
  Submodule.subset_span ⟨1, Z, h, by simp⟩
theorem mul_mem (I : κ ⊕ κ) {f : (κ → ℂ) → ℂ} (hf : f ∈ PolynomialGaussianSpace κ) :
    (fun x => Sum.elim x (star x) I * f x) ∈ PolynomialGaussianSpace κ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨P, Z, h, rfl⟩ := hf
    exact Submodule.subset_span ⟨MvPolynomial.X I * P, Z, h, by simp [mul_assoc]⟩
  | zero => convert (PolynomialGaussianSpace κ).zero_mem using 1; ext; simp
  | add f g _ _ hf hg => convert (PolynomialGaussianSpace κ).add_mem hf hg using 1; ext; simp [mul_add]
  | smul c f _ hf => convert (PolynomialGaussianSpace κ).smul_mem c hf using 1; ext; simp [mul_left_comm]
def G (Z : Matrix κ κ ℂ) (h : InHermitianUpperHalfSpace Z) : PolynomialGaussianSpace κ := ⟨gam Z, gam_mem h⟩
def X (I : κ ⊕ κ) : Module.End ℂ (PolynomialGaussianSpace κ) where
  toFun f := ⟨fun x => Sum.elim x (star x) I * f.1 x, mul_mem I f.2⟩
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]
theorem X_val (I : κ ⊕ κ) (f : PolynomialGaussianSpace κ) (x) : (X I f).1 x = Sum.elim x (star x) I * f.1 x := rfl
theorem ind (P : PolynomialGaussianSpace κ → Prop) (hG : ∀ Z h, P (G Z h)) (h0 : P 0) (ha : ∀ f g, P f → P g → P (f + g))
    (hs : ∀ (c : ℂ) f, P f → P (c • f)) (hX : ∀ I f, P f → P (X I f)) (f : PolynomialGaussianSpace κ) : P f := by
  obtain ⟨f, hf⟩ := f
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨Q, Z, h, rfl⟩ := hf
    have : ∀ Q : MvPolynomial (κ ⊕ κ) ℂ, ∀ hQ,
        P ⟨fun x => MvPolynomial.eval (Sum.elim x (star x)) Q * gam Z x, hQ⟩ := fun Q => by
      induction Q using MvPolynomial.induction_on with
      | C a => intro hQ; convert hs a _ (hG Z h) using 1; ext x; simp [G]
      | add p p' hp hp' =>
        intro hQ
        convert ha _ _ (hp (Submodule.subset_span ⟨p, Z, h, rfl⟩)) (hp' (Submodule.subset_span ⟨p', Z, h, rfl⟩))
          using 1
        ext x; simp [add_mul]
      | mul_X p I hp =>
        intro hQ
        convert hX I _ (hp (Submodule.subset_span ⟨p, Z, h, rfl⟩)) using 1
        ext x; simp only [X_val, map_mul, MvPolynomial.eval_X]; ring
    exact this Q _
  | zero => exact h0
  | add f g hf hg h1 h2 => exact ha ⟨f, hf⟩ ⟨g, hg⟩ h1 h2
  | smul c f hf h1 => exact hs c ⟨f, hf⟩ h1
def co : κ ⊕ κ → (κ → ℂ) →L[ℝ] ℂ := Sum.elim (fun i => ContinuousLinearMap.proj i)
  fun i => (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)
theorem co_eq (I : κ ⊕ κ) (x : κ → ℂ) : Sum.elim x (star x) I = co I x := by cases I <;> rfl
theorem co_le (I : κ ⊕ κ) (x : κ → ℂ) : ‖co I x‖ ≤ ‖x‖ := by
  cases I <;> simp [co, norm_le_pi_norm]
theorem q_co (Z : Matrix κ κ ℂ) : q Z = fun x => ∑ i, ∑ j, co (.inl i) x * Z i j * co (.inr j) x := rfl
theorem smooth (f : PolynomialGaussianSpace κ) : ContDiff ℝ 2 f.1 := by
  induction f using ind with
  | hG Z h =>
    have : (G Z h).1 = fun x => Complex.exp (Real.pi * Complex.I * q Z x) := funext (gam_eq Z)
    have h1 : ContDiff ℝ 2 (q Z) := by
      rw [q_co]
      exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
        ((co (.inl i)).contDiff.mul contDiff_const).mul (co (.inr j)).contDiff
    rw [this]
    exact ((contDiff_const (c := (Real.pi * Complex.I : ℂ))).mul h1).cexp
  | h0 => exact contDiff_const
  | ha f g hf hg => exact hf.add hg
  | hs c f hf => exact hf.const_smul c
  | hX I f hf =>
    have : (X I f).1 = fun x => co I x * f.1 x := funext fun x => by rw [X_val, co_eq]
    rw [this]; exact (co I).contDiff.mul hf
theorem diff (f : PolynomialGaussianSpace κ) : Differentiable ℝ f.1 := (smooth f).differentiable (by simp)
theorem cont (f : PolynomialGaussianSpace κ) : Continuous f.1 := (diff f).continuous
theorem dec (f : PolynomialGaussianSpace κ) : Dec f.1 := by
  induction f using ind with
  | hG Z h => exact dec_gam h
  | h0 => exact ⟨0, 1, one_pos, by simp⟩
  | ha f g hf hg => exact hf.add hg
  | hs c f hf => exact hf.mul (m := fun _ => c) (A := ‖c‖) (R := 0) (by simp)
  | hX I f hf =>
    refine hf.mul (m := fun x => Sum.elim x (star x) I) (A := 1) (R := 1) fun x => ?_
    rw [co_eq, one_mul, one_mul]
    linarith [co_le I x, Real.add_one_le_exp ‖x‖]
theorem fd_X (I : κ ⊕ κ) (f : PolynomialGaussianSpace κ) (x v) :
    fderiv ℝ (X I f).1 x v = co I v * f.1 x + co I x * fderiv ℝ f.1 x v := by
  have : (X I f).1 = fun x => co I x * f.1 x := funext fun x => by rw [X_val, co_eq]
  rw [this, ((co I).hasFDerivAt.fun_mul (diff f x).hasFDerivAt).fderiv]
  simp; ring
theorem fd_gam (Z : Matrix κ κ ℂ) (x v) : fderiv ℝ (gam Z) x v = Real.pi * Complex.I *
    (∑ i, ∑ j, (v i * Z i j * conj (x j) + x i * Z i j * conj (v j))) * gam Z x := by
  have h1 : HasFDerivAt (𝕜 := ℝ) (q Z) _ x :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      (((co (.inl i)).hasFDerivAt (x := x)).mul_const (Z i j)).fun_mul (co (.inr j)).hasFDerivAt
  have := ((h1.const_mul (Real.pi * Complex.I : ℂ)).cexp).fderiv
  rw [show gam Z = fun x => Complex.exp (Real.pi * Complex.I * q Z x) from funext (gam_eq Z), this]
  simp only [_root_.smul_apply, _root_.sum_apply, _root_.add_apply,
    smul_eq_mul]
  rw [mul_comm]; congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [co]; ring
theorem sum_val {α : Type} (s : Finset α) (F : α → PolynomialGaussianSpace κ) (x) : (∑ a ∈ s, F a).1 x = ∑ a ∈ s, (F a).1 x := by
  simp
theorem fd_G (Z : Matrix κ κ ℂ) (h : InHermitianUpperHalfSpace Z) (v) : (fun x => fderiv ℝ (G Z h).1 x v) =
    ((Real.pi * Complex.I : ℂ) • ∑ i, ∑ j, ((v i * Z i j) • X (.inr j) (G Z h) +
      (Z i j * conj (v j)) • X (.inl i) (G Z h))).1 := by
  ext x
  simp only [G, fd_gam, Submodule.coe_smul, Pi.smul_apply, sum_val, Submodule.coe_add, Pi.add_apply, X_val,
    smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, RCLike.star_def, mul_assoc, Finset.sum_mul]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem fd_add (f g : PolynomialGaussianSpace κ) (x) : fderiv ℝ (f + g).1 x = fderiv ℝ f.1 x + fderiv ℝ g.1 x :=
  fderiv_add (diff f x) (diff g x)
theorem fd_smul (c : ℂ) (f : PolynomialGaussianSpace κ) (x) : fderiv ℝ (c • f).1 x = c • fderiv ℝ f.1 x :=
  fderiv_const_smul (diff f x) c
theorem fd_mem (v) (f : PolynomialGaussianSpace κ) : (fun x => fderiv ℝ f.1 x v) ∈ PolynomialGaussianSpace κ := by
  induction f using ind with
  | hG Z h => rw [fd_G]; exact Subtype.prop _
  | h0 => convert (PolynomialGaussianSpace κ).zero_mem using 1; ext; simp
  | ha f g hf hg => simp only [fd_add]; exact (PolynomialGaussianSpace κ).add_mem hf hg
  | hs c f hf => simp only [fd_smul]; exact (PolynomialGaussianSpace κ).smul_mem c hf
  | hX I f hf =>
    simp only [fd_X, ← co_eq]; exact (PolynomialGaussianSpace κ).add_mem ((PolynomialGaussianSpace κ).smul_mem _ f.2) (mul_mem I hf)
def D (v : κ → ℂ) : Module.End ℂ (PolynomialGaussianSpace κ) where
  toFun f := ⟨fun x => fderiv ℝ f.1 x v, fd_mem v f⟩
  map_add' f g := by ext x; simp only [fd_add]; rfl
  map_smul' c f := by ext x; simp only [fd_smul]; rfl
theorem D_val (v) (f : PolynomialGaussianSpace κ) (x) : (D v f).1 x = fderiv ℝ f.1 x v := rfl
theorem XX (I J : κ ⊕ κ) : X I * X J = X J * X I := by
  ext f x; simp only [Module.End.mul_apply, X_val]; ring
theorem deriv_mul_coord_commutation (v) (I : κ ⊕ κ) : D v * X I = X I * D v + co I v • 1 := by
  ext f x
  simp only [Module.End.mul_apply, X_val, D_val, fd_X, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    co_eq, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring
theorem DD (v w : κ → ℂ) : D v * D w = D w * D v := by
  ext f x
  have h : ∀ v w, fderiv ℝ (fun y => fderiv ℝ f.1 y w) x v = fderiv ℝ (fderiv ℝ f.1) x v w := fun v w => by
    rw [fderiv_clm_apply (((smooth f).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x)
      (differentiableAt_const _)]
    simp
  show fderiv ℝ (fun y => fderiv ℝ f.1 y w) x v = fderiv ℝ (fun y => fderiv ℝ f.1 y v) x w
  rw [h, h]
  exact ((smooth f).contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
def W (s : ℂ) (i : κ) : Module.End ℂ (PolynomialGaussianSpace κ) :=
  (2 : ℂ)⁻¹ • (D (Pi.single i 1) + (s * Complex.I) • D (Pi.single i Complex.I))
theorem W_val (s i) (f : PolynomialGaussianSpace κ) : (W s i f).1 = wd s i f.1 := by
  ext x; simp [W, wd, D_val]; ring
theorem WW (s t : ℂ) (i j : κ) : W s i * W t j = W t j * W s i := by
  simp only [W, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, DD (Pi.single i _), smul_add, smul_smul]
  module
theorem weylOperator_mul_coord_commutation (s : ℂ) (i : κ) (I : κ ⊕ κ) : W s i * X I = X I * W s i +
    (Sum.elim (fun j => if i = j then (1 - s) / 2 else 0) (fun j => if i = j then (1 + s) / 2 else 0) I : ℂ) • 1 := by
  simp only [W, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, deriv_mul_coord_commutation, smul_add, smul_smul]
  have : (Sum.elim (fun j => if i = j then (1 - s) / 2 else 0) (fun j => if i = j then (1 + s) / 2 else 0) I : ℂ) =
      2⁻¹ * co I (Pi.single i 1) + 2⁻¹ * (s * Complex.I * co I (Pi.single i Complex.I)) := by
    rcases I with j | j <;> by_cases h : i = j <;> simp [co, h, eq_comm, mul_assoc] <;> ring
  rw [this]; module
def a : κ ⊕ κ → Module.End ℂ (PolynomialGaussianSpace κ) :=
  Sum.elim (fun i => X (.inl i)) fun i => (-(Real.pi * Complex.I : ℂ)⁻¹) • W 1 i
def b : κ ⊕ κ → Module.End ℂ (PolynomialGaussianSpace κ) :=
  Sum.elim (fun i => W (-1) i) fun i => (Real.pi * Complex.I : ℂ) • X (.inr i)
theorem a_eq (I) (f : PolynomialGaussianSpace κ) : (a I f).1 = creationOperator I f.1 := by
  cases I <;> ext x <;> simp [a, creationOperator, X_val, W_val]
theorem b_eq (I) (f : PolynomialGaussianSpace κ) : (b I f).1 = bW I f.1 := by
  cases I <;> ext x <;> simp [b, bW, X_val, W_val, mul_assoc]
theorem piI : (Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
theorem aa (I J : κ ⊕ κ) : a I * a J = a J * a I := by
  rcases I with i | i <;> rcases J with j | j <;> simp [a, XX (.inl i), WW 1 1 i j, weylOperator_mul_coord_commutation]
theorem bb (I J : κ ⊕ κ) : b I * b J = b J * b I := by
  rcases I with i | i <;> rcases J with j | j <;> simp [b, XX (.inr i), WW (-1) (-1) i j, weylOperator_mul_coord_commutation]
theorem ba (I J : κ ⊕ κ) : b I * a J = a J * b I + if I = J then 1 else 0 := by
  rcases I with i | i <;> rcases J with j | j
  · by_cases h : i = j <;> simp [a, b, weylOperator_mul_coord_commutation, h]
  · simp [a, b, WW 1 (-1) j i]
  · simp [a, b, XX (.inr i)]
  · simp only [a, b, Sum.elim_inr, smul_mul_assoc, mul_smul_comm, weylOperator_mul_coord_commutation, smul_smul, Sum.inr.injEq]
    rw [neg_mul, mul_neg, inv_mul_cancel₀ piI, mul_inv_cancel₀ piI]
    by_cases h : i = j
    · simp [h]; module
    · simp [h, Ne.symm h]
theorem ba' (I J : κ ⊕ κ) : b I * a J - a J * b I = if I = J then 1 else 0 := by
  rw [ba]; ext1 f; simp only [LinearMap.sub_apply, LinearMap.add_apply, add_sub_cancel_left]
end UnitaryWhittaker.O
end
end
section
open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.O
variable {κ : Type} [Fintype κ] [DecidableEq κ]
open scoped InnerProductSpace
abbrev L2 (κ : Type) [Fintype κ] := Lp ℂ 2 (volume : Measure (κ → ℂ))
theorem memLp (f : PolynomialGaussianSpace κ) : MemLp f.1 2 := (dec f).memLp (cont f).aestronglyMeasurable
theorem int (f : PolynomialGaussianSpace κ) : Integrable f.1 := (dec f).int (cont f).aestronglyMeasurable
def j : PolynomialGaussianSpace κ →ₗ[ℂ] L2 κ where
  toFun f := (memLp f).toLp f.1
  map_add' f g := MemLp.toLp_add (memLp f) (memLp g)
  map_smul' c f := MemLp.toLp_const_smul c (memLp f)
theorem j_ae (f : PolynomialGaussianSpace κ) : j f =ᵐ[volume] f.1 := MemLp.coeFn_toLp (memLp f)
theorem j_inj {f : PolynomialGaussianSpace κ} (h : j f = 0) : f = 0 := by
  have h1 : f.1 =ᵐ[volume] (0 : (κ → ℂ) → ℂ) := (j_ae f).symm.trans (h ▸ Lp.coeFn_zero _ _ _)
  exact Subtype.ext ((Continuous.ae_eq_iff_eq volume (cont f) continuous_zero).1 h1)
theorem inner_j_eq_integral (h f : PolynomialGaussianSpace κ) : ⟪j h, j f⟫_ℂ = ∫ x, conj (h.1 x) * f.1 x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [j_ae h, j_ae f] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]
theorem int2 (h f : PolynomialGaussianSpace κ) : Integrable fun x => conj (h.1 x) * f.1 x := by
  obtain ⟨C, hC⟩ := (dec h).bdd
  exact (int f).bdd_mul (c := C) (Complex.continuous_conj.comp (cont h)).aestronglyMeasurable
    (.of_forall fun x => by simpa using hC x)
theorem adj_X (I : κ ⊕ κ) (h f : PolynomialGaussianSpace κ) : ⟪j (X I h), j f⟫_ℂ = ⟪j h, j (X I.swap f)⟫_ℂ := by
  rw [inner_j_eq_integral, inner_j_eq_integral]; congr 1; ext x
  cases I <;> simp [X_val] <;> ring
theorem adj_D (v) (h f : PolynomialGaussianSpace κ) : ⟪j (D v h), j f⟫_ℂ = -⟪j h, j (D v f)⟫_ℂ := by
  have hd : ∀ x, HasFDerivAt (fun x => conj (h.1 x)) _ x := fun x =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (diff h x).hasFDerivAt
  have e : ∀ x, fderiv ℝ (fun x => conj (h.1 x)) x v = conj ((D v h).1 x) := fun x => by
    rw [(hd x).fderiv]; rfl
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun x => conj (h.1 x)) (g := f.1) (by simpa only [e] using int2 (D v h) f) (int2 h (D v f)) (int2 h f)
    (fun x _ => (hd x).differentiableAt) (fun x _ => diff f x)
  rw [inner_j_eq_integral, inner_j_eq_integral]; simp only [e] at this
  exact (neg_eq_iff_eq_neg.1 this.symm)
theorem int_D (v) (f : PolynomialGaussianSpace κ) : ∫ x, (D v f).1 x = 0 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun _ => (1 : ℂ)) (g := f.1) (by simp) (by simp only [one_mul]; exact int (D v f)) (by simpa using int f)
    (fun x _ => differentiableAt_const _) (fun x _ => diff f x)
  simpa [D_val] using this
theorem adj_W (s : ℂ) (i) (h f : PolynomialGaussianSpace κ) : ⟪j (W s i h), j f⟫_ℂ = -⟪j h, j (W (-conj s) i f)⟫_ℂ := by
  simp [W, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, adj_D, map_ofNat]
  ring
theorem polynomialGaussian_neg_smul (c : ℂ) (f : PolynomialGaussianSpace κ) : (-c) • f = -(c • f) := neg_smul c f
theorem polynomialGaussian_sub_smul (c d : ℂ) (f : PolynomialGaussianSpace κ) : (c - d) • f = c • f - d • f := sub_smul c d f
theorem smn (c : ℂ) (f : PolynomialGaussianSpace κ) : c • (-f) = -(c • f) := smul_neg c f
abbrev V (κ : Type) := (κ ⊕ κ → ℂ) × (κ ⊕ κ → ℂ)
def R (v : V κ) : Module.End ℂ (PolynomialGaussianSpace κ) := ∑ I, v.1 I • a I + ∑ I, v.2 I • b I
theorem R_app (v : V κ) (f : PolynomialGaussianSpace κ) : R v f = ∑ I, v.1 I • a I f + ∑ I, v.2 I • b I f := by
  simp [R]
theorem R_add (v w : V κ) (f : PolynomialGaussianSpace κ) : R (v + w) f = R v f + R w f := by
  simp only [R_app, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
def om (v w : V κ) : ℂ := v.2 ⬝ᵥ w.1 - w.2 ⬝ᵥ v.1
theorem R_comm (v w : V κ) (f : PolynomialGaussianSpace κ) : R v (R w f) = R w (R v f) + om v w • f := by
  have h1 : ∀ I J, a I (a J f) = a J (a I f) := fun I J => LinearMap.congr_fun (aa I J) f
  have h2 : ∀ I J, b I (b J f) = b J (b I f) := fun I J => LinearMap.congr_fun (bb I J) f
  have h3 : ∀ I J, b I (a J f) = a J (b I f) + if I = J then f else 0 := fun I J => by
    have := LinearMap.congr_fun (ba I J) f
    split_ifs at this ⊢ <;> simpa using this
  have k : ∀ (p r : κ ⊕ κ → ℂ) (F : κ ⊕ κ → κ ⊕ κ → PolynomialGaussianSpace κ), ∑ I, ∑ J, (p I * r J) • F I J =
      ∑ I, ∑ J, (r I * p J) • F J I := fun p r F => by
    rw [Finset.sum_comm]; simp only [mul_comm]
  simp only [R_app, map_add, map_sum, map_smul, smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib, h3,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, om, dotProduct, polynomialGaussian_sub_smul, Finset.sum_smul]
  rw [k w.1 v.1, k w.2 v.2, k w.1 v.2, k w.2 v.1]
  simp only [h1, h2, mul_comm (v.1 _) (w.2 _), mul_comm (w.1 _) (v.2 _)]
  abel
def st (v : V κ) : V κ := ((-Real.pi : ℂ) • SplitHermitianForm₃ κ *ᵥ star v.2, (-Real.pi : ℂ)⁻¹ • star v.1 ᵥ* SplitHermitianForm₃ κ)
theorem S_mul (u : κ ⊕ κ → ℂ) : SplitHermitianForm₃ κ *ᵥ u =
    Sum.elim (fun i => Complex.I * u (.inr i)) fun i => -Complex.I * u (.inl i) := by
  ext I; cases I <;> simp [SplitHermitianForm₃, mulVec, dotProduct, one_apply]
theorem mul_S (u : κ ⊕ κ → ℂ) : u ᵥ* SplitHermitianForm₃ κ =
    Sum.elim (fun i => -Complex.I * u (.inr i)) fun i => Complex.I * u (.inl i) := by
  ext I; cases I <;> simp [SplitHermitianForm₃, vecMul, dotProduct, one_apply, mul_comm]
theorem adj_R (v : V κ) (h f : PolynomialGaussianSpace κ) : ⟪j (R v h), j f⟫_ℂ = ⟪j h, j (R (st v) f)⟫_ℂ := by
  have hp : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [R_app, st, S_mul, mul_S, map_add, map_sum, map_smul, inner_add_left, inner_add_right, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right, Fintype.sum_sum_type, a, b, Sum.elim_inl, Sum.elim_inr,
    LinearMap.smul_apply, adj_X, adj_W, Pi.smul_apply, smul_eq_mul, Pi.star_apply, RCLike.star_def, map_one,
    map_neg, neg_neg, Sum.swap_inl, Sum.swap_inr, map_inv₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hI : (Complex.I)⁻¹ = -Complex.I := Complex.inv_I
  simp only [mul_inv, mul_neg, inv_neg, hI]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring
theorem adj_R' (v : V κ) (h f : PolynomialGaussianSpace κ) : ⟪j h, j (R v f)⟫_ℂ = ⟪j (R (st v) h), j f⟫_ℂ := by
  rw [← inner_conj_symm, adj_R, inner_conj_symm]
def Ann (Z : Matrix κ κ ℂ) (v : V κ) : Prop :=
  v.1 ∘ .inl = Z *ᵥ (v.1 ∘ .inr) ∧ v.2 ∘ .inr = -((v.2 ∘ .inl) ᵥ* Z)
theorem W_G (s : ℂ) (k) (Z : Matrix κ κ ℂ) (h : InHermitianUpperHalfSpace Z) (x) : (W s k (G Z h)).1 x = Real.pi * Complex.I *
    ((1 - s) / 2 * ∑ j, Z k j * conj (x j) + (1 + s) / 2 * ∑ i, x i * Z i k) * gam Z x := by
  rw [W_val, wd]
  simp only [G, fd_gam, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => x i * Z i j * conj ((Pi.single k 1 : κ → ℂ) j)),
    Finset.sum_comm (f := fun i j => x i * Z i j * conj ((Pi.single k Complex.I : κ → ℂ) j))]
  simp only [Pi.single_apply, ite_mul, zero_mul, apply_ite conj, map_zero, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_one, Complex.conj_I, one_mul, mul_one,
    mul_assoc Complex.I, ← Finset.mul_sum, ← Finset.sum_mul]
  ring_nf
  simp only [Complex.I_pow_three]
  ring
theorem a_G (k) (Z : Matrix κ κ ℂ) (h : InHermitianUpperHalfSpace Z) : a (.inr k) (G Z h) = -∑ i, Z i k • a (.inl i) (G Z h) := by
  ext x
  have := piI
  simp only [a, Sum.elim_inl, Sum.elim_inr, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, W_G,
    Submodule.coe_neg, Pi.neg_apply, sum_val, X_val, smul_eq_mul]
  simp only [← mul_assoc, ← Finset.sum_mul, mul_comm (Z _ k) (x _)]
  simp only [G]
  field_simp; ring
theorem b_G (k) (Z : Matrix κ κ ℂ) (h : InHermitianUpperHalfSpace Z) : b (.inl k) (G Z h) = ∑ i, Z k i • b (.inr i) (G Z h) := by
  ext x
  simp only [b, Sum.elim_inl, Sum.elim_inr, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, W_G,
    sum_val, X_val, smul_eq_mul, Pi.star_apply, RCLike.star_def]
  norm_num [G]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem Ann.kill {Z : Matrix κ κ ℂ} {v : V κ} (hv : Ann Z v) (h : InHermitianUpperHalfSpace Z) : R v (G Z h) = 0 := by
  have h1 : ∀ i, v.1 (.inl i) = ∑ k, Z i k * v.1 (.inr k) := fun i => congrFun hv.1 i
  have h2 : ∀ i, v.2 (.inr i) = -∑ k, v.2 (.inl k) * Z k i := fun i => congrFun hv.2 i
  simp only [R_app, Fintype.sum_sum_type, a_G, b_G, h1, h2, Finset.sum_smul, polynomialGaussian_neg_smul, smn, Finset.smul_sum,
    smul_smul, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i k => (Z i k * v.1 (.inr k)) • a (.inl i) (G Z h)),
    Finset.sum_comm (f := fun i k => (v.2 (.inl k) * Z k i) • b (.inr i) (G Z h))]
  simp only [mul_comm (Z _ _)]; abel
theorem Ann.st {Z : Matrix κ κ ℂ} {v : V κ} (hv : Ann Zᴴ v) : Ann Z (st v) := by
  have h1 : ∀ i, v.1 (.inl i) = ∑ k, conj (Z k i) * v.1 (.inr k) := fun i => congrFun hv.1 i
  have h2 : ∀ i, v.2 (.inr i) = -∑ k, v.2 (.inl k) * conj (Z i k) := fun i => congrFun hv.2 i
  constructor <;> ext i <;>
    simp [O.st, S_mul, mul_S, mulVec, vecMul, dotProduct, h1, h2, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun i _ => by ring
theorem decomp {Y Z : Matrix κ κ ℂ} (h : IsUnit (Z - Y).det) (v : V κ) : ∃ n n', Ann Y n ∧ Ann Z n' ∧ v = n + n' := by
  obtain ⟨s, hs⟩ : ∃ s, (Z - Y) *ᵥ s = v.1 ∘ .inl - Y *ᵥ (v.1 ∘ .inr) :=
    ⟨(Z - Y)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]⟩
  obtain ⟨z, hz⟩ : ∃ z, z ᵥ* (Z - Y) = -(v.2 ∘ .inr) - (v.2 ∘ .inl) ᵥ* Y :=
    ⟨_ ᵥ* (Z - Y)⁻¹, by rw [vecMul_vecMul, nonsing_inv_mul _ h, vecMul_one]⟩
  refine ⟨v - (Sum.elim (Z *ᵥ s) s, Sum.elim z (-(z ᵥ* Z))), (Sum.elim (Z *ᵥ s) s, Sum.elim z (-(z ᵥ* Z))),
    ⟨?_, ?_⟩, ⟨rfl, rfl⟩, by simp⟩
  · show v.1 ∘ .inl - Z *ᵥ s = Y *ᵥ (v.1 ∘ .inr - s)
    rw [sub_mulVec] at hs; rw [mulVec_sub]; linear_combination -hs
  · show v.2 ∘ .inr - -(z ᵥ* Z) = -((v.2 ∘ .inl - z) ᵥ* Y)
    rw [vecMul_sub] at hz; rw [sub_vecMul]; linear_combination hz
end UnitaryWhittaker.O
end
end
section
open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.O
variable {κ : Type} [Fintype κ] [DecidableEq κ]
open SymplecticTransfer LocalHarmonicAnalysis
theorem splitHermitianForm_mul_self : SplitHermitianForm₃ κ * SplitHermitianForm₃ κ = 1 := by
  simp [SplitHermitianForm₃, fromBlocks_multiply, smul_smul, fromBlocks_one]
theorem splitHermitianForm_conjTranspose : (SplitHermitianForm₃ κ)ᴴ = SplitHermitianForm₃ κ := by
  simp [SplitHermitianForm₃, fromBlocks_conjTranspose]
theorem mat_mul (g h : UC (SplitHermitianForm₃ κ)) : mat (g * h) = mat g * mat h := rfl
theorem mat_one : mat (1 : UC (SplitHermitianForm₃ κ)) = 1 := rfl
theorem mul_inv (g : UC (SplitHermitianForm₃ κ)) : mat g * mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel, mat_one]
theorem inv_mul (g : UC (SplitHermitianForm₃ κ)) : mat g⁻¹ * mat g = 1 := by rw [← mat_mul, inv_mul_cancel, mat_one]
theorem hS (g : UC (SplitHermitianForm₃ κ)) : mat g * SplitHermitianForm₃ κ * (mat g)ᴴ = SplitHermitianForm₃ κ := g.2
theorem inv_eq (g : UC (SplitHermitianForm₃ κ)) : mat g⁻¹ = SplitHermitianForm₃ κ * (mat g)ᴴ * SplitHermitianForm₃ κ := by
  have : mat g * (SplitHermitianForm₃ κ * (mat g)ᴴ * SplitHermitianForm₃ κ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hS, splitHermitianForm_mul_self]
  rw [← Matrix.mul_one (mat g⁻¹), ← this, ← Matrix.mul_assoc, inv_mul, Matrix.one_mul]
theorem hS1 (g : UC (SplitHermitianForm₃ κ)) : (mat g)ᴴ * SplitHermitianForm₃ κ = SplitHermitianForm₃ κ * mat g⁻¹ := by
  rw [inv_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, splitHermitianForm_mul_self, Matrix.one_mul]
theorem hS2 (g : UC (SplitHermitianForm₃ κ)) : SplitHermitianForm₃ κ * (mat g⁻¹)ᴴ = mat g * SplitHermitianForm₃ κ := by
  rw [inv_eq]; simp only [conjTranspose_mul, splitHermitianForm_conjTranspose, conjTranspose_conjTranspose, ← Matrix.mul_assoc, splitHermitianForm_mul_self,
    Matrix.one_mul]
def act (g : UC (SplitHermitianForm₃ κ)) (v : V κ) : V κ := (mat g *ᵥ v.1, v.2 ᵥ* mat g⁻¹)
theorem act_add (g : UC (SplitHermitianForm₃ κ)) (v w : V κ) : act g (v + w) = act g v + act g w := by
  simp [act, mulVec_add, add_vecMul]
theorem act_mul (g h : UC (SplitHermitianForm₃ κ)) (v : V κ) : act (g * h) v = act g (act h v) := by
  simp only [act, mulVec_mulVec, vecMul_vecMul, _root_.mul_inv_rev, mat_mul]
theorem act_one (v : V κ) : act 1 v = v := by simp [act, mat_one]
theorem om_act_act (g : UC (SplitHermitianForm₃ κ)) (v w : V κ) : om (act g v) (act g w) = om v w := by
  simp only [om, act, dotProduct_mulVec, vecMul_vecMul, inv_mul, vecMul_one]
theorem st_act (g : UC (SplitHermitianForm₃ κ)) (v : V κ) : st (act g v) = act g (st v) := by
  simp only [st, act, star_vecMul, star_mulVec, mulVec_mulVec, vecMul_vecMul, hS1, hS2, mulVec_smul, smul_vecMul]
def MoebiusNumerator (g : UC (SplitHermitianForm₃ κ)) (Z : Matrix κ κ ℂ) := (mat g).toBlocks₁₁ * Z + (mat g).toBlocks₁₂
def LowerBlockAffineMap (g : UC (SplitHermitianForm₃ κ)) (Z : Matrix κ κ ℂ) := (mat g).toBlocks₂₁ * Z + (mat g).toBlocks₂₂
def mo (g : UC (SplitHermitianForm₃ κ)) (Z : Matrix κ κ ℂ) := MoebiusNumerator g Z * (LowerBlockAffineMap g Z)⁻¹
theorem mul_rows (g : UC (SplitHermitianForm₃ κ)) (Z : Matrix κ κ ℂ) : mat g * fromRows Z 1 = fromRows (MoebiusNumerator g Z) (LowerBlockAffineMap g Z) := by
  conv_lhs => rw [← fromBlocks_toBlocks (mat g)]
  rw [fromBlocks_mul_fromRows]; simp [MoebiusNumerator, LowerBlockAffineMap]
theorem fromRows_conjTranspose_mul_splitHermitianForm (A B C E : Matrix κ κ ℂ) : (fromRows A B)ᴴ * SplitHermitianForm₃ κ * fromRows C E = Complex.I • (Aᴴ * E - Bᴴ * C) := by
  rw [Matrix.mul_assoc, SplitHermitianForm₃, fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows]
  simp [smul_sub, sub_eq_add_neg]
theorem key (g : UC (SplitHermitianForm₃ κ)) (Y Z : Matrix κ κ ℂ) :
    (MoebiusNumerator g Y)ᴴ * LowerBlockAffineMap g Z - (LowerBlockAffineMap g Y)ᴴ * MoebiusNumerator g Z = Yᴴ - Z := by
  have h := fromRows_conjTranspose_mul_splitHermitianForm (MoebiusNumerator g Y) (LowerBlockAffineMap g Y) (MoebiusNumerator g Z) (LowerBlockAffineMap g Z)
  rw [← mul_rows, ← mul_rows, conjTranspose_mul, Matrix.mul_assoc _ _ (SplitHermitianForm₃ κ), hS1, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (mat g⁻¹), inv_mul, Matrix.one_mul, ← Matrix.mul_assoc, fromRows_conjTranspose_mul_splitHermitianForm] at h
  simpa using (smul_right_injective _ Complex.I_ne_zero h).symm
theorem N_unit (g : UC (SplitHermitianForm₃ κ)) {Z : Matrix κ κ ℂ} (h : InHermitianUpperHalfSpace Z) : IsUnit (LowerBlockAffineMap g Z).det := by
  rw [isUnit_iff_ne_zero, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv, h0⟩
  have h1 := h.dotProduct_mulVec_pos hv
  have : star v ⬝ᵥ (Z - Zᴴ) *ᵥ v = 0 := by
    rw [← neg_sub, ← key g Z Z, neg_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h0, mulVec_zero,
      zero_sub, neg_neg, dotProduct_mulVec, ← star_mulVec, h0]; simp
  rw [smul_mulVec, dotProduct_smul, this] at h1; simp at h1
theorem moN (g : UC (SplitHermitianForm₃ κ)) {Z : Matrix κ κ ℂ} (h : InHermitianUpperHalfSpace Z) : mo g Z * LowerBlockAffineMap g Z = MoebiusNumerator g Z := by
  rw [mo, Matrix.mul_assoc, nonsing_inv_mul _ (N_unit g h), Matrix.mul_one]
theorem conjTranspose_mul_mo_sub_mul (g : UC (SplitHermitianForm₃ κ)) {Y Z : Matrix κ κ ℂ} (hY : InHermitianUpperHalfSpace Y) (hZ : InHermitianUpperHalfSpace Z) :
    (LowerBlockAffineMap g Y)ᴴ * (mo g Z - (mo g Y)ᴴ) * LowerBlockAffineMap g Z = Z - Yᴴ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, moN g hZ, ← conjTranspose_mul, moN g hY, ← neg_sub,
    key, neg_sub]
theorem Hp_mo (g : UC (SplitHermitianForm₃ κ)) {Z : Matrix κ κ ℂ} (h : InHermitianUpperHalfSpace Z) : InHermitianUpperHalfSpace (mo g Z) := by
  have hu := N_unit g h
  have := Matrix.PosDef.conjTranspose_mul_mul_same h (B := (LowerBlockAffineMap g Z)⁻¹)
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det _ hu)))
  unfold InHermitianUpperHalfSpace; convert this using 1
  rw [Matrix.mul_smul, Matrix.smul_mul, ← conjTranspose_mul_mo_sub_mul g h h]
  congr 1
  simp only [← Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ hu]
  simp only [Matrix.mul_assoc, mul_nonsing_inv _ hu]; simp
theorem mul_rows' (g : UC (SplitHermitianForm₃ κ)) {Z : Matrix κ κ ℂ} (h : InHermitianUpperHalfSpace Z) :
    mat g * fromRows Z 1 = fromRows (mo g Z) 1 * LowerBlockAffineMap g Z := by
  rw [mul_rows, fromRows_mul, moN g h, Matrix.one_mul]
theorem automorphyFactor_cocycle (g k : UC (SplitHermitianForm₃ κ)) {Z : Matrix κ κ ℂ} (h : InHermitianUpperHalfSpace Z) :
    LowerBlockAffineMap (g * k) Z = LowerBlockAffineMap g (mo k Z) * LowerBlockAffineMap k Z ∧ mo (g * k) Z = mo g (mo k Z) := by
  have h1 := mul_rows (g * k) Z
  rw [mat_mul, Matrix.mul_assoc, mul_rows' k h, ← Matrix.mul_assoc, mul_rows, fromRows_mul] at h1
  obtain ⟨h2, h3⟩ := fromRows_inj h1
  refine ⟨h3.symm, ?_⟩
  rw [mo, ← h2, ← h3, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (LowerBlockAffineMap k Z),
    mul_nonsing_inv _ (N_unit k h), Matrix.one_mul]; rfl
theorem N_one (Z : Matrix κ κ ℂ) : LowerBlockAffineMap 1 Z = 1 := by
  simp [LowerBlockAffineMap, mat_one, ← fromBlocks_one]
theorem M_one (Z : Matrix κ κ ℂ) : MoebiusNumerator 1 Z = Z := by
  simp [MoebiusNumerator, mat_one, ← fromBlocks_one]
theorem moebiusAction_one₂ (Z : Matrix κ κ ℂ) : mo 1 Z = Z := by simp [mo, N_one, M_one]
theorem ann_iff (Z : Matrix κ κ ℂ) (v : V κ) :
    Ann Z v ↔ (∃ y, v.1 = fromRows Z 1 *ᵥ y) ∧ v.2 ᵥ* fromRows Z 1 = 0 := by
  refine and_congr ⟨fun h => ⟨v.1 ∘ .inr, ?_⟩, ?_⟩ ?_
  · rw [fromRows_mulVec, ← h, one_mulVec, Sum.elim_comp_inl_inr]
  · rintro ⟨y, hy⟩; rw [hy, fromRows_mulVec]; simp
  · conv_rhs => rw [← Sum.elim_comp_inl_inr v.2, sumElim_vecMul_fromRows, vecMul_one, add_comm,
      add_eq_zero_iff_eq_neg]
theorem Ann.act {Z : Matrix κ κ ℂ} {v : V κ} (hv : Ann Z v) (h : InHermitianUpperHalfSpace Z) (g : UC (SplitHermitianForm₃ κ)) : Ann (mo g Z) (act g v) := by
  rw [ann_iff] at hv ⊢
  obtain ⟨⟨y, hy⟩, h2⟩ := hv
  refine ⟨⟨LowerBlockAffineMap g Z *ᵥ y, ?_⟩, ?_⟩
  · simp only [O.act, hy, mulVec_mulVec, mul_rows' g h]
  · have : mat g⁻¹ * fromRows (mo g Z) 1 = fromRows Z 1 * (LowerBlockAffineMap g Z)⁻¹ := by
      rw [← Matrix.mul_one (fromRows (mo g Z) 1), ← mul_nonsing_inv _ (N_unit g h), ← Matrix.mul_assoc (fromRows _ _),
        mul_nonsing_inv _ (N_unit g h), ← mul_rows' g h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_mul,
        Matrix.one_mul]
    simp only [O.act, vecMul_vecMul, this]
    rw [← vecMul_vecMul, h2, zero_vecMul]

def HasMatrixDerivAt {m n : Type} (Z : ℝ → Matrix m n ℂ) (Z' : Matrix m n ℂ) (t : ℝ) : Prop :=
  ∀ i k, HasDerivAt (fun s => Z s i k) (Z' i k) t
theorem HasMatrixDerivAt.const {m n : Type} (Z : Matrix m n ℂ) (t : ℝ) : HasMatrixDerivAt (fun _ => Z) 0 t := fun _ _ => hasDerivAt_const _ _
theorem HasMatrixDerivAt.add {m n : Type} {Z W : ℝ → Matrix m n ℂ} {Z' W' t} (h : HasMatrixDerivAt Z Z' t) (h' : HasMatrixDerivAt W W' t) :
    HasMatrixDerivAt (fun s => Z s + W s) (Z' + W') t := fun i k => (h i k).add (h' i k)
theorem HasMatrixDerivAt.mul {Z W : ℝ → Matrix κ κ ℂ} {Z' W' t} (h : HasMatrixDerivAt Z Z' t) (h' : HasMatrixDerivAt W W' t) :
    HasMatrixDerivAt (fun s => Z s * W s) (Z' * W t + Z t * W') t := fun i k => by
  simp only [mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (h i l).mul (h' l k)
theorem HasMatrixDerivAt.det {Z : ℝ → Matrix κ κ ℂ} {Z' t} (h : HasMatrixDerivAt Z Z' t) :
    HasDerivAt (fun s => (Z s).det) (adjugate (Z t) * Z').trace t := by
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun (σ : Equiv.Perm κ) _ =>
    (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  rw [show (fun s => (Z s).det) = _ from funext fun s => det_apply' (Z s)]
  refine h1.congr_deriv (Eq.symm ?_)
  have : ∀ i, (adjugate (Z t) * Z') i i = ((Z t).updateCol i (fun k => Z' k i)).det := fun i => by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]; rfl
  simp only [trace, diag, this, det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), updateCol_self, smul_eq_mul, mul_comm (Z' _ _)]
  congr 2
  exact Finset.prod_congr rfl fun k hk => updateCol_ne (Finset.ne_of_mem_erase hk)
theorem HasMatrixDerivAt.inv {N : ℝ → Matrix κ κ ℂ} {N' t} (h : HasMatrixDerivAt N N' t) (hu : ∀ s, IsUnit (N s).det) (h1 : N t = 1) :
    HasMatrixDerivAt (fun s => (N s)⁻¹) (-N') t := by
  have hd : ∀ i k, DifferentiableAt ℝ (fun s => (N s)⁻¹ i k) t := fun i k => by
    simp only [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
    refine (h.det.differentiableAt.inv (hu t).ne_zero).mul (HasMatrixDerivAt.det (Z' := N'.updateRow k 0) ?_).differentiableAt
    intro a b
    by_cases e : a = k
    · simpa [e] using hasDerivAt_const _ _
    · simpa [updateRow_ne e] using h a b
  have h2 : HasMatrixDerivAt (fun s => (N s)⁻¹) (of fun i k => deriv (fun s => (N s)⁻¹ i k) t) t := fun i k => (hd i k).hasDerivAt
  have h3 := h.mul h2
  simp only [mul_nonsing_inv _ (hu _), h1, inv_one, Matrix.mul_one, Matrix.one_mul] at h3
  convert h2 using 1
  ext i k
  have := (h3 i k).unique (HasMatrixDerivAt.const 1 t i k)
  rw [Matrix.add_apply] at this
  simpa using (neg_eq_of_add_eq_zero_right this)
open scoped Matrix.Norms.Operator in
theorem HasMatrixDerivAt.exp (X : Matrix κ κ ℂ) : HasMatrixDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := fun i k => by
  have := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 this i) k
end UnitaryWhittaker.O
end
end
section
open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.O
variable {κ : Type} [Fintype κ] [DecidableEq κ]
open scoped InnerProductSpace Topology
def GaussianExponentMap (x : κ → ℂ) : (κ → κ → ℂ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun Z => Real.pi * Complex.I * q Z x
    map_add' := fun Z W => by rw [← mul_add]; exact congrArg _ (q_add Z W x)
    map_smul' := fun c Z => by
      have := q_smul (c : ℂ) Z x
      rw [show ((c : ℂ) • Z : Matrix κ κ ℂ) = c • Z from rfl] at this
      simp only [this, RingHom.id_apply, Complex.real_smul]; ring }
theorem Lx_apply (x : κ → ℂ) (Z : κ → κ → ℂ) : GaussianExponentMap x Z = Real.pi * Complex.I * q Z x := rfl
theorem norm_Lx_le (x : κ → ℂ) : ‖GaussianExponentMap x‖ ≤ Real.pi * ((Fintype.card κ : ℝ) ^ 2 * ‖x‖ ^ 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Z => by
    rw [Lx_apply, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (q_le Z x) Real.pi_pos.le
theorem continuous_gaussianExponentMap : Continuous (GaussianExponentMap (κ := κ)) := continuous_clm_apply.2 fun Z => by
  simp only [Lx_apply]; exact continuous_const.mul (q_cont Z)
theorem gam_cont (Z : Matrix κ κ ℂ) : Continuous (gam Z) := by
  rw [show gam Z = _ from funext (gam_eq Z)]; exact (continuous_const.mul (q_cont Z)).cexp
theorem near {Z : κ → κ → ℂ} (hZ : InHermitianUpperHalfSpace Z) : ∃ c > 0, ∃ ε > 0, ∀ W ∈ Metric.ball Z ε, ∀ x,
    ‖gam W x‖ ≤ Real.exp (-(c * ‖x‖ ^ 2)) := by
  obtain ⟨c, hc, H⟩ := Hp_lower hZ
  set K : ℝ := (Fintype.card κ : ℝ) ^ 2
  have hK : 0 ≤ K := by positivity
  refine ⟨Real.pi * (c / 2), by positivity, c / 2 / (K + 1), by positivity, fun W hW x => ?_⟩
  rw [norm_gam, Real.exp_le_exp, neg_le_neg_iff, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  rw [mem_ball_iff_norm, lt_div_iff₀ (by positivity)] at hW
  have h1 := q_le (W - Z) x
  have h2 := (Complex.abs_im_le_norm _).trans h1
  rw [show q (W - Z) x = q W x - q Z x from q_sub W Z x, Complex.sub_im, abs_le] at h2
  have h3 : K * ‖x‖ ^ 2 * ‖W - Z‖ ≤ c / 2 * ‖x‖ ^ 2 := by
    rw [mul_right_comm]; gcongr; nlinarith [norm_nonneg (W - Z)]
  linarith [H x, h2.1]
theorem int_bd {c C K : ℝ} (hc0 : 0 < c) (hC0 : 0 ≤ C) (hK : 0 ≤ K) : Integrable fun x : κ → ℂ =>
    ‖((C * (Real.pi * (K * ‖x‖ ^ 2)) : ℝ) : ℂ) * Real.exp (-(c * ‖x‖ ^ 2))‖ := by
  refine (Dec.int (Dec.mul (A := C * (Real.pi * K)) (R := 2) ⟨1, c, hc0, fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]⟩ fun x => ?_)
    (Continuous.aestronglyMeasurable (by fun_prop))).norm
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc, mul_assoc, mul_comm 2, Real.exp_mul,
    Real.rpow_two]
  gcongr; linarith [Real.add_one_le_exp ‖x‖]
theorem fd_Z (c : ℂ) (x) (W : κ → κ → ℂ) :
    HasFDerivAt (fun W : κ → κ → ℂ => c * gam W x) ((c * gam W x) • GaussianExponentMap x) W := by
  have := ((GaussianExponentMap x).hasFDerivAt (x := W)).cexp.const_mul c
  rw [smul_smul] at this
  have e : ∀ W : κ → κ → ℂ, gam W x = Complex.exp (GaussianExponentMap x W) := fun W => gam_eq W x
  simpa only [e] using this
theorem fd_int {h : (κ → ℂ) → ℂ} (hc : Continuous h) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C) {Z : κ → κ → ℂ} (hZ : InHermitianUpperHalfSpace Z) :
    Integrable (fun x => (h x * gam Z x) • GaussianExponentMap x) ∧
    HasFDerivAt (fun W : κ → κ → ℂ => ∫ x, h x * gam W x) (∫ x, (h x * gam Z x) • GaussianExponentMap x) Z := by
  obtain ⟨c, hc0, ε, hε, H⟩ := near hZ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set K : ℝ := (Fintype.card κ : ℝ) ^ 2
  have hb := int_bd (κ := κ) hc0 hC0 (K := K) (by positivity)
  have hle : ∀ x, ∀ W ∈ Metric.ball Z ε, ‖(h x * gam W x) • GaussianExponentMap x‖ ≤
      ‖((C * (Real.pi * (K * ‖x‖ ^ 2)) : ℝ) : ℂ) * Real.exp (-(c * ‖x‖ ^ 2))‖ := fun x W hW => by
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_right_comm]
    have := hC x; have := H W hW x; have := norm_Lx_le x
    gcongr
  have hm : AEStronglyMeasurable (fun x => (h x * gam Z x) • GaussianExponentMap x) volume :=
    Continuous.aestronglyMeasurable (by have := gam_cont Z; have := continuous_gaussianExponentMap (κ := κ); fun_prop)
  have hm' : ∀ W : κ → κ → ℂ, AEStronglyMeasurable (fun x => h x * gam W x) volume := fun W =>
    Continuous.aestronglyMeasurable (by have := gam_cont W; fun_prop)
  have hi : Integrable fun x => h x * gam Z x :=
    ((dec_gam hZ).int (gam_cont Z).aestronglyMeasurable).bdd_mul hc.aestronglyMeasurable (.of_forall hC)
  refine ⟨hb.mono' hm (.of_forall fun x => hle x Z (Metric.mem_ball_self hε)), ?_⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun W x => (h x * gam W x) • GaussianExponentMap x)
    (F := fun (W : κ → κ → ℂ) x => h x * gam W x) (Metric.ball_mem_nhds Z hε) (.of_forall hm') hi hm (.of_forall hle) hb (.of_forall fun x W _ => fd_Z _ x W)
def Q (Y : Matrix κ κ ℂ) (f : PolynomialGaussianSpace κ) : PolynomialGaussianSpace κ := ∑ i, ∑ k, Y i k • a (.inl i) (b (.inr k) f)
theorem Q_val (Y : Matrix κ κ ℂ) (f : PolynomialGaussianSpace κ) (x) : (Q Y f).1 x = f.1 x * (Real.pi * Complex.I * q Y x) := by
  simp only [Q, sum_val, a, b, Sum.elim_inl, Sum.elim_inr, LinearMap.smul_apply, map_smul, Submodule.coe_smul,
    Pi.smul_apply, X_val, smul_eq_mul, q, Finset.mul_sum, Pi.star_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem der_int {h : (κ → ℂ) → ℂ} (hc : Continuous h) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C) {Z : ℝ → Matrix κ κ ℂ} {Z' t}
    (hd : HasMatrixDerivAt Z Z' t) (hZ : InHermitianUpperHalfSpace (Z t)) :
    HasDerivAt (fun s => ∫ x, h x * gam (Z s) x) (∫ x, h x * (Q Z' (G _ hZ)).1 x) t := by
  obtain ⟨h1, h2⟩ := fd_int hc hC hZ
  have h3 : HasDerivAt (F := κ → κ → ℂ) Z Z' t := hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => hd i k
  refine (h2.comp_hasDerivAt t h3).congr_deriv ?_
  rw [ContinuousLinearMap.integral_apply h1]
  simp only [Q_val, _root_.smul_apply, Lx_apply, smul_eq_mul, mul_assoc, G]
def io : PolynomialGaussianSpace κ →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f.1 x
  map_add' f g := integral_add (int f) (int g)
  map_smul' c f := integral_const_mul c f.1
theorem io_b_inl_eq_zero (k) (f : PolynomialGaussianSpace κ) : io (b (.inl k) f) = 0 := by
  have : ∀ v, io (D v f) = 0 := fun v => int_D v f
  simp [b, W, this]
theorem io_Q_eq_neg_trace_mul (Y : Matrix κ κ ℂ) {Z : Matrix κ κ ℂ} (h : InHermitianUpperHalfSpace Z) :
    io (Q Y (G Z h)) = -(Z⁻¹ * Y).trace * io (G Z h) := by
  set m : Matrix κ κ ℂ := of fun k i => io (a (.inl i) (b (.inr k) (G Z h))) with hm
  have h1 : Z * m = -io (G Z h) • 1 := by
    ext k i
    have h2 := congrArg io (LinearMap.congr_fun (ba (.inl k) (.inl i)) (G Z h))
    simp only [Module.End.mul_apply, io_b_inl_eq_zero, LinearMap.add_apply, b_G, map_add, map_sum, map_smul,
      Sum.inl.injEq, smul_eq_mul] at h2
    rw [mul_apply, Matrix.smul_apply, one_apply]
    simp only [hm, of_apply]
    split_ifs at h2 ⊢
    · simpa using (eq_neg_of_add_eq_zero_left h2.symm)
    · simpa using h2.symm
  have h3 : m = -io (G Z h) • Z⁻¹ := by
    rw [← Matrix.one_mul m, ← nonsing_inv_mul _ (Hp_det h), Matrix.mul_assoc, h1]; simp
  have h4 : io (Q Y (G Z h)) = (Y * m).trace := by
    simp [Q, trace, mul_apply, hm]
  rw [h4, h3, Matrix.mul_smul, trace_smul, trace_mul_comm]; simp [mul_comm]
theorem io_mul_det_eq {Z W : Matrix κ κ ℂ} (hZ : InHermitianUpperHalfSpace Z) (hW : InHermitianUpperHalfSpace W) : io (G Z hZ) * Z.det = io (G W hW) * W.det := by
  have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, InHermitianUpperHalfSpace (Z + (t : ℂ) • (W - Z)) := fun t ht => by
    have e : (2 * Complex.I)⁻¹ • (Z + (t : ℂ) • (W - Z) - (Z + (t : ℂ) • (W - Z))ᴴ) =
        (1 - t) • (2 * Complex.I)⁻¹ • (Z - Zᴴ) + t • (2 * Complex.I)⁻¹ • (W - Wᴴ) := by
      ext i k; simp; ring
    unfold InHermitianUpperHalfSpace; rw [e]
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0; rw [sub_zero, one_smul, zero_smul, add_zero]; exact hZ
    · exact Matrix.PosDef.posSemidef_add (hZ.posSemidef.smul (sub_nonneg.2 ht.2)) (Matrix.PosDef.smul hW h0)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (∫ x, 1 * gam (Z + (t : ℂ) • (W - Z)) x) *
      (Z + (t : ℂ) • (W - Z)).det) 0 t := fun t ht => by
    have h1 : HasMatrixDerivAt (fun t : ℝ => Z + (t : ℂ) • (W - Z)) (W - Z) t := fun i k => by
      simpa using (((hasDerivAt_id t).ofReal_comp).mul_const ((W - Z) i k)).const_add (Z i k)
    refine ((der_int continuous_const (C := 1) (by simp) h1 (hp t ht)).mul h1.det).congr_deriv ?_
    have h2 := io_Q_eq_neg_trace_mul (W - Z) (hp t ht)
    simp only [one_mul]
    rw [show ∫ x, (Q (W - Z) (G _ (hp t ht))).1 x = _ from h2, inv_def, Ring.inverse_eq_inv', Matrix.smul_mul,
      trace_smul, smul_eq_mul]
    have := (Hp_det (hp t ht)).ne_zero
    show _ + io (G _ (hp t ht)) * _ = 0
    field_simp; ring
  have := constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (by simp)
  simpa [io, G] using this.symm
theorem inner_gaussian_gaussian {Y Z : Matrix κ κ ℂ} (hY : InHermitianUpperHalfSpace Y) (hZ : InHermitianUpperHalfSpace Z) :
    ⟪j (G Y hY), j (G Z hZ)⟫_ℂ = io (G _ (Hp_sub hY hZ)) := by
  rw [inner_j_eq_integral]; simp only [G, gam_conj]; rfl
def TransformedGaussian (g : UC (SplitHermitianForm₃ κ)) (Z : Matrix κ κ ℂ) (h : InHermitianUpperHalfSpace Z) : PolynomialGaussianSpace κ := (LowerBlockAffineMap g Z).det⁻¹ • G (mo g Z) (Hp_mo g h)
theorem inner_Gg_eq (g : UC (SplitHermitianForm₃ κ)) {Y Z : Matrix κ κ ℂ} (hY : InHermitianUpperHalfSpace Y) (hZ : InHermitianUpperHalfSpace Z) :
    ⟪j (TransformedGaussian g Y hY), j (TransformedGaussian g Z hZ)⟫_ℂ = ⟪j (G Y hY), j (G Z hZ)⟫_ℂ := by
  simp only [TransformedGaussian, map_smul, inner_smul_left, inner_smul_right, inner_gaussian_gaussian]
  have h1 := io_mul_det_eq (Hp_sub hY hZ) (Hp_sub (Hp_mo g hY) (Hp_mo g hZ))
  rw [← congrArg det (conjTranspose_mul_mo_sub_mul g hY hZ), det_mul, det_mul, det_conjTranspose] at h1
  have h2 := (Hp_det (Hp_sub (Hp_mo g hY) (Hp_mo g hZ))).ne_zero
  have h3 := (N_unit g hY).ne_zero
  have h4 := (N_unit g hZ).ne_zero
  have h5 : conj (LowerBlockAffineMap g Y).det ≠ 0 := by simpa using h3
  rw [map_inv₀]
  rw [RCLike.star_def] at h1
  field_simp
  apply mul_right_cancel₀ h2
  linear_combination -h1
theorem cont_G (h : PolynomialGaussianSpace κ) {Z : Matrix κ κ ℂ} (hZ : InHermitianUpperHalfSpace Z) :
    Continuous fun g => ⟪j h, j (TransformedGaussian g Z hZ)⟫_ℂ := by
  have hm : Continuous (mat : UC (SplitHermitianForm₃ κ) → _) := Units.continuous_val.comp continuous_subtype_val
  have hb : ∀ (p r : κ → κ ⊕ κ), Continuous fun g : UC (SplitHermitianForm₃ κ) => of fun i k => mat g (p i) (r k) := fun p r =>
    continuous_matrix fun i k => hm.matrix_elem _ _
  have hN : Continuous fun g => LowerBlockAffineMap g Z := ((hb _ _).matrix_mul continuous_const).add (hb _ _)
  have hM : Continuous fun g => MoebiusNumerator g Z := ((hb _ _).matrix_mul continuous_const).add (hb _ _)
  have hi : Continuous fun g => (LowerBlockAffineMap g Z).det⁻¹ := hN.matrix_det.inv₀ fun g => (N_unit g hZ).ne_zero
  have hmo : Continuous fun g => mo g Z := by
    simp only [mo, inv_def, Ring.inverse_eq_inv']
    exact hM.matrix_mul (hi.smul hN.matrix_adjugate)
  simp only [TransformedGaussian, map_smul, inner_smul_right, inner_j_eq_integral]
  refine hi.mul (continuous_iff_continuousAt.2 fun g => ?_)
  obtain ⟨C, hC⟩ := (dec h).bdd
  exact ContinuousAt.comp (f := fun g => mo g Z)
    (fd_int (Complex.continuous_conj.comp (cont h)) (C := C) (by simpa using hC) (Hp_mo g hZ)).2.continuousAt
    hmo.continuousAt
end UnitaryWhittaker.O
end
end
section
open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.O
variable {κ : Type} [Fintype κ] [DecidableEq κ]
open scoped InnerProductSpace
section vac
variable {M : Type} [AddCommGroup M] [Module ℂ M] (σ : V κ → M →ₗ[ℂ] M)
def wordAction (l : List (V κ)) (φ : M) : M := l.foldr (fun v m => σ v m) φ
def fil (φ : M) (k : ℕ) : Submodule ℂ M := Submodule.span ℂ {m | ∃ l : List (V κ), l.length < k ∧ m = wordAction σ l φ}
theorem fil_act (φ : M) (k : ℕ) (v) {m} (hm : m ∈ fil σ φ k) : σ v m ∈ fil σ φ (k + 1) := by
  have : fil σ φ k ≤ (fil σ φ (k + 1)).comap (σ v) := Submodule.span_le.2 (by
    rintro _ ⟨l, hl, rfl⟩
    exact Submodule.subset_span ⟨v :: l, by simpa using hl, rfl⟩)
  exact this hm
variable {σ} (hadd : ∀ v w m, σ (v + w) m = σ v m + σ w m)
  (hcomm : ∀ v w m, σ v (σ w m) = σ w (σ v m) + om v w • m)
include hcomm in
theorem fil_ann {φ : M} {n} (hn : σ n φ = 0) (l : List (V κ)) : σ n (wordAction σ l φ) ∈ fil σ φ l.length := by
  induction l with
  | nil => show σ n φ ∈ _; rw [hn]; exact Submodule.zero_mem _
  | cons v l ih =>
    show σ n (σ v (wordAction σ l φ)) ∈ _
    rw [hcomm]
    exact Submodule.add_mem _ (fil_act σ φ _ v ih)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, by simp, rfl⟩))
include hadd hcomm in
theorem functional_word_eq_zero (E : M →ₗ[ℂ] ℂ) {φ : M} (h0 : E φ = 0)
    (hd : ∀ v, ∃ n n', v = n + n' ∧ (∀ m, E (σ n m) = 0) ∧ σ n' φ = 0) (l : List (V κ)) : E (wordAction σ l φ) = 0 := by
  have : ∀ k, fil σ φ k ≤ LinearMap.ker E := fun k => by
    induction k with
    | zero => exact Submodule.span_le.2 (by rintro _ ⟨l, hl, -⟩; simp at hl)
    | succ k ih =>
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l, hl, rfl⟩
      rcases l with _ | ⟨v, l⟩
      · exact h0
      · obtain ⟨n, n', rfl, h1, h2⟩ := hd v
        show E (σ (n + n') (wordAction σ l φ)) = 0
        rw [hadd, map_add, h1, zero_add]
        refine ih (Submodule.span_mono ?_ (fil_ann hcomm h2 l))
        rintro _ ⟨l', hl', rfl⟩
        exact ⟨l', by simp at hl; omega, rfl⟩
  exact this _ (Submodule.subset_span ⟨l, Nat.lt_succ_self _, rfl⟩)
end vac
def ea (I : κ ⊕ κ) : V κ := (Pi.single I 1, 0)
def eb (I : κ ⊕ κ) : V κ := (0, Pi.single I 1)
theorem R_ea_apply (I) (f : PolynomialGaussianSpace κ) : R (ea I) f = a I f := by
  simp [R_app, ea, Pi.single_apply, ite_smul]
theorem R_eb_apply (I) (f : PolynomialGaussianSpace κ) : R (eb I) f = b I f := by
  simp [R_app, eb, Pi.single_apply, ite_smul]
theorem polynomialGaussianSpace_induction (P : PolynomialGaussianSpace κ → Prop) (hG : ∀ Z h, P (G Z h)) (h0 : P 0) (ha : ∀ f g, P f → P g → P (f + g))
    (hs : ∀ (c : ℂ) f, P f → P (c • f)) (h1 : ∀ i f, P f → P (a (.inl i) f)) (h2 : ∀ i f, P f → P (b (.inr i) f))
    (f : PolynomialGaussianSpace κ) : P f := ind P hG h0 ha hs (fun I f hf => by
      rcases I with i | i
      · exact h1 i f hf
      · have := hs (Real.pi * Complex.I)⁻¹ _ (h2 i f hf)
        simp only [b, Sum.elim_inr, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ piI, one_smul] at this
        exact this) f
theorem polynomialGaussianSpace_induction_R (P : PolynomialGaussianSpace κ → Prop) (hG : ∀ Z h, P (G Z h)) (h0 : P 0) (ha : ∀ f g, P f → P g → P (f + g))
    (hs : ∀ (c : ℂ) f, P f → P (c • f)) (h1 : ∀ v f, P f → P (R v f)) (f : PolynomialGaussianSpace κ) : P f :=
  polynomialGaussianSpace_induction P hG h0 ha hs (fun i f hf => R_ea_apply (.inl i) f ▸ h1 _ f hf) (fun i f hf => R_eb_apply (.inr i) f ▸ h1 _ f hf) f
variable (g : UC (SplitHermitianForm₃ κ))
def sg (v : V κ) : PolynomialGaussianSpace κ × PolynomialGaussianSpace κ →ₗ[ℂ] PolynomialGaussianSpace κ × PolynomialGaussianSpace κ := (R v).prodMap (R (act g v))
def Γ : Submodule ℂ (PolynomialGaussianSpace κ × PolynomialGaussianSpace κ) := Submodule.span ℂ {p | ∃ Z h l, p = wordAction (sg g) l (G Z h, TransformedGaussian g Z h)}
theorem Γ_act (v) {p} (hp : p ∈ Γ g) : sg g v p ∈ Γ g := by
  have : Γ g ≤ (Γ g).comap (sg g v) := Submodule.span_le.2 (by
    rintro _ ⟨Z, h, l, rfl⟩
    exact Submodule.subset_span ⟨Z, h, v :: l, rfl⟩)
  exact this hp
def E (p : PolynomialGaussianSpace κ × PolynomialGaussianSpace κ) : PolynomialGaussianSpace κ × PolynomialGaussianSpace κ →ₗ[ℂ] ℂ where
  toFun r := ⟪j p.1, j r.1⟫_ℂ - ⟪j p.2, j r.2⟫_ℂ
  map_add' r s := by simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_right]; ring
  map_smul' c r := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring
theorem E_act (p r v) : E p (sg g v r) = E (sg g (st v) p) r := by
  simp only [E, sg, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, adj_R', st_act]
theorem E_act' (p r v) : E (sg g v p) r = E p (sg g (st v) r) := by
  simp only [E, sg, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, adj_R, st_act]
theorem sg_eq_zero_of_ann {Z v} (h : InHermitianUpperHalfSpace Z) (hv : Ann Z v) : sg g v (G Z h, TransformedGaussian g Z h) = 0 := by
  simp only [sg, LinearMap.prodMap_apply, TransformedGaussian, map_smul, hv.kill, (hv.act h g).kill, smul_zero]; rfl
theorem iso0 {Y} (hY : InHermitianUpperHalfSpace Y) {r} (hr : r ∈ Γ g) : E (G Y hY, TransformedGaussian g Y hY) r = 0 := by
  have : Γ g ≤ LinearMap.ker (E (G Y hY, TransformedGaussian g Y hY)) := Submodule.span_le.2 (by
    rintro _ ⟨Z, h, l, rfl⟩
    refine functional_word_eq_zero (fun v w m => ?_) (fun v w m => ?_) _ ?_ (fun v => ?_) l
    · simp only [sg, LinearMap.prodMap_apply, act_add, R_add]; rfl
    · simp only [sg, LinearMap.prodMap_apply]
      rw [R_comm v w, R_comm (act g v), om_act_act]; rfl
    · exact sub_eq_zero.2 (inner_Gg_eq g hY h).symm
    · obtain ⟨n, n', h1, h2, h3⟩ := decomp (Hp_det (Hp_sub hY h)) v
      refine ⟨n, n', h3, fun m => ?_, sg_eq_zero_of_ann g h h2⟩
      rw [E_act, sg_eq_zero_of_ann g hY h1.st]; simp [E])
  exact this hr
theorem iso {p} (hp : p ∈ Γ g) : ∀ r ∈ Γ g, E p r = 0 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨Z, h, l, rfl⟩ := hp
    induction l with
    | nil => exact fun r hr => iso0 g h hr
    | cons v l ih => exact fun r hr => (E_act' g _ r v).trans (ih _ (Γ_act g _ hr))
  | zero => simp [E]
  | add p p' _ _ h h' =>
    intro r hr
    have := h r hr; have := h' r hr
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, map_add, inner_add_left] at *
    grind
  | smul c p _ h =>
    intro r hr
    have := h r hr
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd, map_smul, inner_smul_left] at *
    rw [← mul_sub, this, mul_zero]
theorem Γ_uniq {f f1 f2} (h1 : (f, f1) ∈ Γ g) (h2 : (f, f2) ∈ Γ g) : f1 = f2 := by
  have h := Submodule.sub_mem _ h1 h2
  have := iso g h _ h
  simp only [E, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_sub_mk, sub_self, map_zero, inner_zero_left, zero_sub,
    neg_eq_zero, inner_self_eq_zero] at this
  exact sub_eq_zero.1 (j_inj this)
theorem Γ_G (Z h) : (G Z h, TransformedGaussian g Z h) ∈ Γ g := Submodule.subset_span ⟨Z, h, [], rfl⟩
theorem Γ_ex (f : PolynomialGaussianSpace κ) : ∃ f', (f, f') ∈ Γ g := by
  induction f using polynomialGaussianSpace_induction_R with
  | hG Z h => exact ⟨_, Γ_G g Z h⟩
  | h0 => exact ⟨0, Submodule.zero_mem _⟩
  | ha f f' h h' => exact ⟨_, Submodule.add_mem _ h.choose_spec h'.choose_spec⟩
  | hs c f h => exact ⟨_, Submodule.smul_mem _ c h.choose_spec⟩
  | h1 v f h => exact ⟨_, Γ_act g v h.choose_spec⟩
def Ω0 : Module.End ℂ (PolynomialGaussianSpace κ) where
  toFun f := (Γ_ex g f).choose
  map_add' f f' := Γ_uniq g (Γ_ex g _).choose_spec
    (Submodule.add_mem _ (Γ_ex g f).choose_spec (Γ_ex g f').choose_spec)
  map_smul' c f := Γ_uniq g (Γ_ex g _).choose_spec (Submodule.smul_mem _ c (Γ_ex g f).choose_spec)
theorem Ω0_mem (f) : (f, Ω0 g f) ∈ Γ g := (Γ_ex g f).choose_spec
theorem Ω0_G (Z h) : Ω0 g (G Z h) = TransformedGaussian g Z h := Γ_uniq g (Ω0_mem g _) (Γ_G g Z h)
theorem Ω0_R (v f) : Ω0 g (R v f) = R (act g v) (Ω0 g f) := Γ_uniq g (Ω0_mem g _) (Γ_act g v (Ω0_mem g f))
theorem inner_Omega0_Omega0 (h f) : ⟪j (Ω0 g h), j (Ω0 g f)⟫_ℂ = ⟪j h, j f⟫_ℂ :=
  (sub_eq_zero.1 (iso g (Ω0_mem g h) _ (Ω0_mem g f))).symm
theorem G_congr {Z W : Matrix κ κ ℂ} (e : Z = W) (h h') : G Z h = G W h' := by subst e; rfl
theorem Gg_one_eq (Z : Matrix κ κ ℂ) (h) : TransformedGaussian 1 Z h = G Z h := by
  rw [TransformedGaussian, N_one, det_one, inv_one, one_smul]; exact G_congr (moebiusAction_one₂ Z) _ _
def Ω : UC (SplitHermitianForm₃ κ) →* Module.End ℂ (PolynomialGaussianSpace κ) where
  toFun := Ω0
  map_one' := LinearMap.ext fun f => by
    induction f using polynomialGaussianSpace_induction_R with
    | hG Z h => rw [Ω0_G, Gg_one_eq]; rfl
    | h0 => simp
    | ha f f' h h' => simp only [map_add, h, h']
    | hs c f h => simp only [map_smul, h]
    | h1 v f h => rw [Ω0_R, act_one, h]; rfl
  map_mul' g k := LinearMap.ext fun f => by
    rw [Module.End.mul_apply]
    induction f using polynomialGaussianSpace_induction_R with
    | hG Z h =>
      simp only [Ω0_G, TransformedGaussian, map_smul, smul_smul, (automorphyFactor_cocycle g k h).1, det_mul, _root_.mul_inv_rev]
      exact congrArg _ (G_congr (automorphyFactor_cocycle g k h).2 _ _)
    | h0 => simp
    | ha f f' h h' => simp only [map_add, h, h']
    | hs c f h => simp only [map_smul, h]
    | h1 v f h => simp only [Ω0_R, act_mul, h]
theorem Ω_G (Z h) : Ω g (G Z h) = TransformedGaussian g Z h := Ω0_G g Z h
theorem Ω_R (v f) : Ω g (R v f) = R (act g v) (Ω g f) := Ω0_R g v f
theorem inner_Omega_Omega (h f) : ⟪j (Ω g h), j (Ω g f)⟫_ℂ = ⟪j h, j f⟫_ℂ := inner_Omega0_Omega0 g h f
theorem Ω_norm (f) : ‖j (Ω g f)‖ = ‖j f‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, inner_Omega_Omega, ← norm_eq_sqrt_re_inner]
theorem Ω_a (I f) : Ω g (a I f) = ∑ J, mat g J I • a J (Ω g f) := by
  rw [← R_ea_apply, Ω_R, R_app]; simp [act, ea]
theorem Ω_b (I f) : Ω g (b I f) = ∑ J, mat g⁻¹ I J • b J (Ω g f) := by
  rw [← R_eb_apply, Ω_R, R_app]; simp [act, eb]
theorem Ω_P (hg : (mat g).toBlocks₂₁ = 0) (f : PolynomialGaussianSpace κ) : ∀ x, (Ω g f).1 x = star (mat g).toBlocks₁₁.det *
    gam ((mat g).toBlocks₁₂ * (mat g).toBlocks₁₁ᴴ) x * f.1 (x ᵥ* (mat g).toBlocks₁₁) := by
  have hi : (mat g⁻¹).toBlocks₂₁ = 0 ∧ (mat g⁻¹).toBlocks₂₂ = (mat g).toBlocks₁₁ᴴ := by
    rw [inv_eq]
    conv_lhs => rw [← fromBlocks_toBlocks (mat g)]
    conv_rhs => lhs; rw [← fromBlocks_toBlocks (mat g)]
    simp [SplitHermitianForm₃, fromBlocks_conjTranspose, fromBlocks_multiply, hg, smul_smul]
  have h1 : (mat g).toBlocks₂₂ * (mat g).toBlocks₁₁ᴴ = 1 := by
    have := congrArg toBlocks₂₂ (mul_inv g)
    rw [← fromBlocks_toBlocks (mat g), ← fromBlocks_toBlocks (mat g⁻¹), fromBlocks_multiply, ← fromBlocks_one] at this
    simpa only [hg, hi.2, toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add] using this
  induction f using polynomialGaussianSpace_induction with
  | hG Z h =>
    intro x
    have h2 : (mat g).toBlocks₂₂.det⁻¹ = star (mat g).toBlocks₁₁.det := by
      rw [← det_conjTranspose]; exact inv_eq_of_mul_eq_one_right (by rw [← det_mul, h1, det_one])
    rw [Ω_G]
    simp only [TransformedGaussian, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, G, mo, LowerBlockAffineMap, MoebiusNumerator, hg, Matrix.zero_mul,
      zero_add, h2, inv_eq_right_inv h1, Matrix.add_mul, gam_add]
    rw [mul_comm (gam _ x), ← mul_assoc]
    simp only [gam, star_vecMul, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
  | h0 => simp
  | ha f f' h h' => intro x; simp only [map_add, Submodule.coe_add, Pi.add_apply, h, h', mul_add]
  | hs c f h => intro x; simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, h, smul_eq_mul]; ring
  | h1 i f h =>
    intro x
    have : ∀ k, mat g (.inr k) (.inl i) = 0 := fun k => congrFun (congrFun hg k) i
    simp only [Ω_a, Fintype.sum_sum_type, this, zero_smul, Finset.sum_const_zero, add_zero]
    simp only [sum_val, Submodule.coe_smul, Pi.smul_apply, a, Sum.elim_inl, X_val, h, smul_eq_mul, ← mul_assoc,
      ← Finset.sum_mul]
    simp only [vecMul, dotProduct, toBlocks₁₁, of_apply, mul_comm (x _)]; ring
  | h2 i f h =>
    intro x
    have : ∀ k, mat g⁻¹ (.inr i) (.inl k) = 0 := fun k => congrFun (congrFun hi.1 i) k
    have h3 : ∀ k, mat g⁻¹ (.inr i) (.inr k) = conj (mat g (.inl k) (.inl i)) := fun k => congrFun (congrFun hi.2 i) k
    simp only [Ω_b, Fintype.sum_sum_type, this, h3, zero_smul, Finset.sum_const_zero, zero_add]
    simp only [sum_val, Submodule.coe_smul, Pi.smul_apply, b, Sum.elim_inr, X_val, h, smul_eq_mul,
      LinearMap.smul_apply, Pi.star_apply, RCLike.star_def]
    rw [show (x ᵥ* (mat g).toBlocks₁₁) i = ∑ k, x k * mat g (.inl k) (.inl i) from rfl]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
end UnitaryWhittaker.O
end
end
section
open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.O
variable {κ : Type} [Fintype κ] [DecidableEq κ]
open scoped InnerProductSpace
section mom
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → κ → ℂ}
theorem lin_poly (L : StrongDual ℝ (κ → ℂ)) : ∃ P : MvPolynomial (κ ⊕ κ) ℂ, ∀ x : κ → ℂ,
    MvPolynomial.eval (Sum.elim x (star x)) P = L x * Complex.I := by
  refine ⟨∑ i, (MvPolynomial.C ((L (Pi.single i 1) * Complex.I + L (Pi.single i Complex.I)) / 2) *
    MvPolynomial.X (.inl i) + MvPolynomial.C ((L (Pi.single i 1) * Complex.I - L (Pi.single i Complex.I)) / 2) *
    MvPolynomial.X (.inr i)), fun x => ?_⟩
  have : x = ∑ i, ((x i).re • (Pi.single i 1 : κ → ℂ) + (x i).im • (Pi.single i Complex.I : κ → ℂ)) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
  conv_rhs => rw [this]
  simp only [map_sum, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
    map_smul, smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply Complex.ext <;> simp <;> ring
theorem ex1 (t : ℝ) : HasSum (fun n : ℕ => t ^ n / n.factorial) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
theorem ex2 (t : ℂ) : HasSum (fun n : ℕ => t ^ n / n.factorial) (Complex.exp t) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp t
theorem fourier_integral_eq_zero_of_moments_eq_zero {G : Y → ℂ} (hp : Measurable p) (hi : ∀ R : ℝ, Integrable (fun y => G y * Real.exp (R * ‖p y‖)) μ)
    (h0 : ∀ P : MvPolynomial (κ ⊕ κ) ℂ, ∫ y, G y * MvPolynomial.eval (Sum.elim (p y) (star (p y))) P ∂μ = 0)
    (L : StrongDual ℝ (κ → ℂ)) : ∫ y, G y * Complex.exp (L (p y) * Complex.I) ∂μ = 0 := by
  obtain ⟨P, hP⟩ := lin_poly L
  have hG : AEStronglyMeasurable G μ := by simpa using (hi 0).1
  have hs : ∀ y, HasSum (fun n : ℕ => ‖G y‖ * ((‖L‖ * ‖p y‖) ^ n / n.factorial)) (‖G y‖ * Real.exp (‖L‖ * ‖p y‖)) :=
    fun y => (ex1 _).mul_left _
  have hL : Measurable fun y => (L (p y) : ℂ) := by fun_prop
  have := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun (n : ℕ) y => G y * ((L (p y) * Complex.I) ^ n / n.factorial))
    (f := fun y => G y * Complex.exp (L (p y) * Complex.I))
    (fun n y => ‖G y‖ * ((‖L‖ * ‖p y‖) ^ n / n.factorial))
    (fun n => hG.mul (((hL.mul_const _).pow_const n).div_const _).aestronglyMeasurable)
    (fun n => .of_forall fun y => by
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_natCast]
      gcongr; exact L.le_opNorm _)
    (.of_forall fun y => (hs y).summable)
    (by simp only [(hs _).tsum_eq]; simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] using (hi ‖L‖).norm)
    (.of_forall fun y => (ex2 _).mul_left _)
  refine this.unique ?_
  convert hasSum_zero with n
  rw [← h0 (MvPolynomial.C (n.factorial : ℂ)⁻¹ * P ^ n)]
  simp only [map_mul, map_pow, MvPolynomial.eval_C, hP, div_eq_inv_mul]
def nu (μ : Measure Y) (p : Y → κ → ℂ) (u : Y → ℝ) := (μ.withDensity fun y => ENNReal.ofReal (u y)).map p
theorem nu_int (hp : Measurable p) {u : Y → ℝ} (hu : Integrable u μ) {φ : (κ → ℂ) → ℂ} (hφ : Measurable φ) :
    ∫ x, φ x ∂nu μ p u = ∫ y, (max (u y) 0 : ℝ) * φ (p y) ∂μ := by
  rw [nu, integral_map hp.aemeasurable hφ.aestronglyMeasurable]
  exact integral_withDensity_eq_integral_smul₀ hu.1.aemeasurable.real_toNNReal _
theorem nu_sub (hp : Measurable p) {u : Y → ℝ} (hu : Integrable u μ) {φ : (κ → ℂ) → ℂ} (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    ∫ y, u y * φ (p y) ∂μ = ∫ x, φ x ∂nu μ p u - ∫ x, φ x ∂nu μ p (-u) := by
  have hb : ∀ w : Y → ℝ, Integrable w μ → Integrable (fun y => (max (w y) 0 : ℝ) * φ (p y)) μ := fun w hw =>
    hw.pos_part.ofReal.mul_bdd (hφ.comp hp).aestronglyMeasurable (.of_forall fun y => hC _)
  rw [nu_int hp hu hφ, nu_int hp hu.neg hφ, ← integral_sub (hb _ hu) (hb _ hu.neg)]
  congr 1; ext y
  rw [← sub_mul, ← Complex.ofReal_sub, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
theorem real_case (hp : Measurable p) {u : Y → ℝ} (hu : Integrable u μ)
    (h : ∀ L : StrongDual ℝ (κ → ℂ), ∫ y, u y * Complex.exp (L (p y) * Complex.I) ∂μ = 0)
    {φ : (κ → ℂ) → ℂ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) : ∫ y, u y * φ (p y) ∂μ = 0 := by
  have fin : ∀ w : Y → ℝ, Integrable w μ → IsFiniteMeasure (nu μ p w) := fun w hw => by
    have := isFiniteMeasure_withDensity_ofReal hw.2
    unfold nu; infer_instance
  have := fin _ hu; have := fin _ hu.neg
  have e : nu μ p u = nu μ p (-u) := Measure.ext_of_charFunDual (funext fun L => by
    rw [charFunDual_apply, charFunDual_apply, ← sub_eq_zero, ← nu_sub hp hu (C := 1) (by fun_prop)
      fun x => (Complex.norm_exp_ofReal_mul_I _).le, h])
  rw [nu_sub hp hu hφ hC, ← e, sub_self]
theorem integral_eq_zero_of_moments_eq_zero {G : Y → ℂ} (hp : Measurable p) (hi : ∀ R : ℝ, Integrable (fun y => G y * Real.exp (R * ‖p y‖)) μ)
    (h0 : ∀ P : MvPolynomial (κ ⊕ κ) ℂ, ∫ y, G y * MvPolynomial.eval (Sum.elim (p y) (star (p y))) P ∂μ = 0)
    {φ : (κ → ℂ) → ℂ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) : ∫ y, G y * φ (p y) ∂μ = 0 := by
  have hG : Integrable G μ := by simpa using hi 0
  have hr : Integrable (fun y => (G y).re) μ := hG.re
  have him : Integrable (fun y => (G y).im) μ := hG.im
  have sp : ∀ (c : ℂ) (ψ : (κ → ℂ) → ℂ) (C : ℝ), Measurable ψ → (∀ x, ‖ψ x‖ ≤ C) →
      ∫ y, ((G y).re + c * (G y).im) * ψ (p y) ∂μ = ∫ y, (G y).re * ψ (p y) ∂μ + c * ∫ y, (G y).im * ψ (p y) ∂μ :=
    fun c ψ C hψ hC => by
      have hb : ∀ w : Y → ℝ, Integrable w μ → Integrable (fun y => w y * ψ (p y)) μ := fun w hw =>
        hw.ofReal.mul_bdd (hψ.comp hp).aestronglyMeasurable (.of_forall fun y => hC _)
      rw [← integral_const_mul, ← integral_add (hb _ hr) ((hb _ him).const_mul c)]
      congr 1; ext y; ring
  have e1 : ∀ z : ℂ, z.re + Complex.I * z.im = z := fun z => by rw [mul_comm, Complex.re_add_im]
  have e2 : ∀ z : ℂ, z.re + -Complex.I * z.im = conj z := fun z => by apply Complex.ext <;> simp
  have hL : ∀ L : StrongDual ℝ (κ → ℂ), ∫ y, (G y).re * Complex.exp (L (p y) * Complex.I) ∂μ = 0 ∧
      ∫ y, (G y).im * Complex.exp (L (p y) * Complex.I) ∂μ = 0 := fun L => by
    have h1 := sp Complex.I (fun x => Complex.exp (L x * Complex.I)) 1 (by fun_prop)
      fun x => (Complex.norm_exp_ofReal_mul_I _).le
    have h2 := sp (-Complex.I) (fun x => Complex.exp (L x * Complex.I)) 1 (by fun_prop)
      fun x => (Complex.norm_exp_ofReal_mul_I _).le
    have h3 := congrArg conj (fourier_integral_eq_zero_of_moments_eq_zero hp hi h0 (-L))
    rw [← integral_conj] at h3
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, _root_.neg_apply, Complex.ofReal_neg,
      map_neg, neg_mul_neg, map_zero] at h3
    simp only [e1, fourier_integral_eq_zero_of_moments_eq_zero hp hi h0 L] at h1
    simp only [e2, h3] at h2
    refine ⟨by linear_combination -(h1 + h2) / 2, ?_⟩
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination (h2 - h1) / 2
  have := sp Complex.I φ C hφ hC
  simp only [e1] at this
  rw [this, real_case hp hr (fun L => (hL L).1) hφ hC, real_case hp him (fun L => (hL L).2) hφ hC]; simp
end mom
theorem dense : DenseRange (j (κ := κ)) := by
  have : (LinearMap.range (j (κ := κ))).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal'] at hf
    have ip : ∀ h : PolynomialGaussianSpace κ, ∫ x, conj (f x) * h.1 x = 0 := fun h => by
      rw [← hf (j h) ⟨h, rfl⟩, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [j_ae h] with x h1
      rw [h1, RCLike.inner_apply, mul_comm]
    have hc : MemLp (fun x => conj (f x)) 2 := (Lp.memLp f).star
    have hi : ∀ R : ℝ, Integrable fun x => conj (f x) * gam (Complex.I • 1) x * Real.exp (R * ‖x‖) := fun R => by
      have h1 := (dec_gam (κ := κ) Hp_I).mul (m := fun x => Real.exp (R * ‖x‖)) (A := 1) (R := R) fun x => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
      have h2 := h1.memLp (Continuous.aestronglyMeasurable (by
        have : Continuous (gam (Complex.I • (1 : Matrix κ κ ℂ))) := cont (G _ Hp_I)
        fun_prop))
      refine (hc.integrable_mul h2).congr (.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring
    have h0 := (show Integrable fun x => conj (f x) * gam (Complex.I • 1) x by
      simpa using hi 0).ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => by
        have := integral_eq_zero_of_moments_eq_zero (p := id) measurable_id hi (fun P => by
          have := ip ⟨_, Submodule.subset_span ⟨P, _, Hp_I, rfl⟩⟩
          simpa only [id, mul_assoc, mul_comm (gam _ _)] using this)
          (φ := s.indicator 1) (measurable_one.indicator hs) (C := 1) fun x => by
            by_cases h : x ∈ s <;> simp [h]
        rw [← this, ← integral_indicator hs]
        congr 1; ext x; by_cases h : x ∈ s <;> simp [h]
    rw [Submodule.mem_bot, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [h0] with x hx
    simpa [gam] using hx
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top, this]
end UnitaryWhittaker.O
namespace UnitaryWhittaker
theorem stMom : DeterminacyOfMoments := fun κ _ Y _ μ p G hp hi h0 φ hφ ⟨_, hC⟩ => by
  classical exact O.integral_eq_zero_of_moments_eq_zero hp hi h0 hφ hC
end UnitaryWhittaker
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Dual
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {A : Type} [Ring A]
theorem one {a b : ι → ι' → A}
    (h : ∀ i α j β, b i α * a j β = a j β * b i α + if i = j ∧ α = β then 1 else 0)
    {E : Matrix ι ι A} (hE : ∀ i j, E i j = ∑ α, a i α * b j α) (i β) :
    ∑ j, (E - Fintype.card ι • (1 : Matrix ι ι A)) i j * a j β = ∑ j, ∑ α, a i α * a j β * b j α := by
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, hE, Finset.sum_mul, mul_assoc, h, mul_add,
    Finset.sum_add_distrib, Matrix.smul_apply, Matrix.one_apply, true_and]
  simp
theorem pow_comm {x : A} {F : Matrix ι' ι' A} (h : ∀ α β, x * F α β = F α β * x) (k : ℕ) :
    ∀ α β, x * (F ^ k) α β = (F ^ k) α β * x := by
  induction k with
  | zero => intro α β; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    intro α β
    rw [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ => by rw [← mul_assoc, ih, mul_assoc, h, mul_assoc]
theorem pw {a : ι → ι' → A} {E : Matrix ι ι A} {F : Matrix ι' ι' A} (c : ∀ i j α β, E i j * F α β = F α β * E i j)
    (h : ∀ i β, ∑ j, E i j * a j β = ∑ α, F β α * a i α) (k : ℕ) :
    ∀ i β, ∑ j, (E ^ k) i j * a j β = ∑ α, (F ^ k) β α * a i α := by
  induction k with
  | zero => intro i β; simp [Matrix.one_apply]
  | succ k ih =>
    intro i β
    calc _ = ∑ l, E i l * ∑ j, (E ^ k) l j * a j β := by
          simp only [pow_succ', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      _ = ∑ α, (F ^ k) β α * ∑ l, E i l * a l α := by
          simp only [ih, Finset.mul_sum, ← mul_assoc, pow_comm (c i _)]; exact Finset.sum_comm
      _ = _ := by
          simp only [h, pow_succ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
theorem sh_eq {a b : ι → ι' → A} {E : Matrix ι ι A} (hE : ∀ i j, E i j = ∑ α, a i α * b j α) (k : ℕ) :
    shT E k = ∑ i, ∑ β, (∑ j, ((E - Fintype.card ι • 1) ^ k) i j * a j β) * b i β := by
  have : Commute E (E - Fintype.card ι • 1) := (Commute.refl E).sub_right ((Commute.one_right E).smul_right _)
  rw [shT, (this.pow_right k).eq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [hE j i, Finset.mul_sum]
end Dual
open UnitaryWhittaker.Dual in
theorem stDual : StDual := by
  intro ι ι' _ _ _ _ A _ _ a b ha hb h E E' hE hE' k
  have h1 : ∀ i α j β, b (i, α) * a (j, β) = a (j, β) * b (i, α) + if i = j ∧ α = β then 1 else 0 :=
    fun i α j β => by
      have := h (i, α) (j, β)
      simp only [Prod.mk.injEq] at this
      rw [← this]; abel
  have h2 : ∀ α i β j, b (i, α) * a (j, β) = a (j, β) * b (i, α) + if α = β ∧ i = j then 1 else 0 :=
    fun α i β j => by simp only [h1, and_comm]
  have c : ∀ i j α β, E i j * E' α β = E' α β * E i j := fun i j α β => by
    have e1 : ∀ p q r s, a p * b q * (a r * b s) = a p * a r * (b q * b s) + if q = r then a p * b s else 0 :=
      fun p q r s => by
        rw [mul_assoc, ← mul_assoc (b q), eq_add_of_sub_eq (h q r)]
        split_ifs <;> noncomm_ring
    rw [hE, hE', Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [e1, Finset.sum_add_distrib, Prod.mk.injEq, ite_and]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [ha, hb]
    · simp
  rw [sh_eq (a := fun i α => a (i, α)) (b := fun i α => b (i, α)) hE,
    sh_eq (a := fun α i => a (i, α)) (b := fun α i => b (i, α)) hE', Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ => ?_
  rw [pw (a := fun i α => a (i, α)) (F := E' - Fintype.card ι' • 1)]
  · intro i j α β
    have z : ∀ (n : ℕ) (p : Prop) [Decidable p] (x : A), Commute (n • if p then (1 : A) else 0) x :=
      fun n p _ x => Commute.smul_left (by split_ifs; exacts [.one_left x, .zero_left x]) n
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    exact (Commute.sub_left (Commute.sub_right (c i j α β) (z _ _ _).symm) (z _ _ _)).eq
  · intro i β
    rw [one (a := fun i α => a (i, α)) (b := fun i α => b (i, α)) h1 hE,
      one (a := fun α i => a (i, α)) (b := fun α i => b (i, α)) h2 hE', Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [ha]
end UnitaryWhittaker
end
end

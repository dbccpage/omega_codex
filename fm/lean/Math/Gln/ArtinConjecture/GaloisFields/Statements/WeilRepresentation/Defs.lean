import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.UnitaryWeilRepresentation
open Matrix MeasureTheory
open scoped Classical

variable {A : Type} [CommRing A] (c : A ≃+* A) {N : ℕ}

def dag {m n : Type} (x : Matrix m n A) : Matrix n m A := (x.map c)ᵀ

def IsInvol : Prop := ∀ a, c (c a) = a

def J (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) A := fromBlocks 0 1 (-1) 0

def DoubledUnitaryGroup (N : ℕ) : Subgroup (GL (Fin N ⊕ Fin N) A) where
  carrier := {g | dag c g.1 * J N * g.1 = J N}
  one_mem' := by simp [dag]
  mul_mem' {a b} ha hb := by
    have ha' : dag c a.1 * J N * a.1 = J N := ha
    have hb' : dag c b.1 * J N * b.1 = J N := hb
    show dag c (a * b).1 * J N * (a * b).1 = J N
    rw [Units.val_mul]
    have e : dag c (a.1 * b.1) = dag c b.1 * dag c a.1 := by simp [dag, Matrix.map_mul, Matrix.transpose_mul]
    calc dag c (a.1 * b.1) * J N * (a.1 * b.1) = dag c b.1 * (dag c a.1 * J N * a.1) * b.1 := by
          rw [e]; simp only [Matrix.mul_assoc]
      _ = J N := by rw [ha', hb']
  inv_mem' {a} ha := by
    have h1 : dag c (a⁻¹).1 * dag c a.1 = 1 := by
      simp [dag, ← Matrix.transpose_mul, ← Matrix.map_mul]
    have h2 : a.1 * (a⁻¹).1 = 1 := by simp
    show dag c (a⁻¹).1 * J N * (a⁻¹).1 = J N
    have ha' : dag c a.1 * J N * a.1 = J N := ha
    calc dag c (a⁻¹).1 * J N * (a⁻¹).1 = dag c (a⁻¹).1 * (dag c a.1 * J N * a.1) * (a⁻¹).1 := by rw [ha']
      _ = (dag c (a⁻¹).1 * dag c a.1) * J N * (a.1 * (a⁻¹).1) := by simp only [Matrix.mul_assoc]
      _ = J N := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

def IsHermForm (Q : Matrix (Fin N) (Fin N) A) : Prop := dag c Q = Q ∧ IsUnit Q.det

def HermitianUnitaryGroup (Q : Matrix (Fin N) (Fin N) A) : Subgroup (GL (Fin N) A) where
  carrier := {h | dag c h.1 * Q * h.1 = Q}
  one_mem' := by simp [dag]
  mul_mem' {a b} ha hb := by
    have ha' : dag c a.1 * Q * a.1 = Q := ha
    have hb' : dag c b.1 * Q * b.1 = Q := hb
    show dag c (a * b).1 * Q * (a * b).1 = Q
    rw [Units.val_mul]
    have e : dag c (a.1 * b.1) = dag c b.1 * dag c a.1 := by simp [dag, Matrix.map_mul, Matrix.transpose_mul]
    calc dag c (a.1 * b.1) * Q * (a.1 * b.1) = dag c b.1 * (dag c a.1 * Q * a.1) * b.1 := by
          rw [e]; simp only [Matrix.mul_assoc]
      _ = Q := by rw [ha', hb']
  inv_mem' {a} ha := by
    have h1 : dag c (a⁻¹).1 * dag c a.1 = 1 := by
      simp [dag, ← Matrix.transpose_mul, ← Matrix.map_mul]
    have h2 : a.1 * (a⁻¹).1 = 1 := by simp
    show dag c (a⁻¹).1 * Q * (a⁻¹).1 = Q
    have ha' : dag c a.1 * Q * a.1 = Q := ha
    calc dag c (a⁻¹).1 * Q * (a⁻¹).1 = dag c (a⁻¹).1 * (dag c a.1 * Q * a.1) * (a⁻¹).1 := by rw [ha']
      _ = (dag c (a⁻¹).1 * dag c a.1) * Q * (a.1 * (a⁻¹).1) := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

def eta (a : A) : ℂ := if ∃ b, b * c b = a then 1 else -1

def IsSplitting (N : ℕ) (χ : Aˣ →* ℂˣ) : Prop := ∀ a : Aˣ, c a.1 = a.1 → (χ a : ℂ) = eta c a.1 ^ N

structure Psi (A : Type) [CommRing A] (c : A ≃+* A) where
  ψ : AddChar A ℂ
  inv : ∀ a, ψ (c a) = ψ a
  nontriv : ∃ a, ψ a ≠ 1
  norm_one : ∀ a, ‖ψ a‖ = 1

def NonarchSchwartzMatrix (A : Type) [TopologicalSpace A] (N : ℕ) : Submodule ℂ (Matrix (Fin N) (Fin N) A → ℂ) where
  carrier := {φ | IsLocallyConstant φ ∧ HasCompactSupport φ}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' r _ ha := ⟨ha.1.comp (fun z => r • z), ha.2.mono (Function.support_const_smul_subset r _)⟩

def ArchSchwartzMatrix (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (N : ℕ) : Submodule ℂ (Matrix (Fin N) (Fin N) A → ℂ) where
  carrier := {φ | ∃ f : SchwartzMap (Fin N → Fin N → A) ℂ, ∀ x, φ x = f x}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨f + g, fun x => by rw [Pi.add_apply, hf, hg]; rfl⟩
  smul_mem' := by
    rintro r _ ⟨f, hf⟩; exact ⟨r • f, fun x => by rw [Pi.smul_apply, hf]; rfl⟩

def IsModulus {A : Type} [CommRing A] [MeasurableSpace A] (μ : Measure A) (abs : A → ℝ) : Prop :=
  ∀ a : Aˣ, 0 < abs a.1 ∧ μ.map (fun x => a.1 * x) = ENNReal.ofReal (abs a.1)⁻¹ • μ

structure Siegel {A : Type} [CommRing A] [MeasurableSpace A] (c : A ≃+* A) (N : ℕ) (ψ : Psi A c) (χ : Aˣ →* ℂˣ)
    (Q : Matrix (Fin N) (Fin N) A) (S : Submodule ℂ (Matrix (Fin N) (Fin N) A → ℂ)) (μ : Measure A) where
  ω : DoubledUnitaryGroup c N →* (S →ₗ[ℂ] S)
  abs : A → ℝ
  abs_mod : IsModulus μ abs
  γ : ℂ
  γ_ne : γ ≠ 0
  half : A
  half_two : half * 2 = 1
  t : Aˣ
  t_fix : c t.1 = t.1
  m : ∀ (g : DoubledUnitaryGroup c N) (a : GL (Fin N) A), g.1.1 = fromBlocks a.1 0 0 (dag c (a⁻¹).1) → ∀ φ x,
    (ω g φ).1 x = (χ (GeneralLinearGroup.det a) : ℂ) * (abs a.1.det : ℂ) ^ ((N : ℂ) / 2) * φ.1 (x * a.1)
  n : ∀ (g : DoubledUnitaryGroup c N) (b : Matrix (Fin N) (Fin N) A), dag c b = b → g.1.1 = fromBlocks 1 b 0 1 → ∀ φ x,
    (ω g φ).1 x = ψ.ψ (half * trace (b * dag c x * Q * x)) * φ.1 x
  w : ∀ (g : DoubledUnitaryGroup c N), g.1.1 = J N → ∀ φ x,
    (ω g φ).1 x = γ * ∫ y, φ.1 y * ψ.ψ (t.1 * trace (dag c y * Q * x)) ∂(Measure.pi fun _ => Measure.pi fun _ => μ)
  unitary : ∀ g φ, ∫⁻ x, ‖(ω g φ).1 x‖ₑ ^ 2 ∂(Measure.pi fun _ => Measure.pi fun _ => μ) =
    ∫⁻ x, ‖φ.1 x‖ₑ ^ 2 ∂(Measure.pi fun _ => Measure.pi fun _ => μ)
  target : ∀ h ∈ HermitianUnitaryGroup c Q, ∀ φ ∈ S, (fun x => φ ((h⁻¹).1 * x)) ∈ S

section Schr
variable {F Y Y' : Type} [Field F] [AddCommGroup Y] [Module F Y] [AddCommGroup Y'] [Module F Y']

def rho (ψ : AddChar F ℂ) (B : Y →ₗ[F] Y' →ₗ[F] F) (y : Y) (y' : Y') (φ : Y → ℂ) : Y → ℂ :=
  fun l => ψ (B (l + (2 : F)⁻¹ • y) y') * φ (l + y)

def sympl (B : Y →ₗ[F] Y' →ₗ[F] F) (x₁ x₂ : Y × Y') : F := B x₁.1 x₂.2 - B x₂.1 x₁.2

def IsLeviPair (B : Y →ₗ[F] Y' →ₗ[F] F) (L : Y ≃ₗ[F] Y) (L' : Y' ≃ₗ[F] Y') : Prop := ∀ y y', B (L y) (L' y') = B y y'

def levi (κ : ℂ) (L : Y ≃ₗ[F] Y) (φ : Y → ℂ) : Y → ℂ := fun l => κ * φ (L.symm l)
end Schr

def actSplit {F : Type} [Field F] (N : ℕ) (μ : Fˣ →* ℂˣ) (g₁ g₂ : GL (Fin N) F) (φ : Matrix (Fin N) (Fin N) F → ℂ) :
    Matrix (Fin N) (Fin N) F → ℂ :=
  fun l => ((μ (GeneralLinearGroup.det g₁ / GeneralLinearGroup.det g₂) : ℂˣ) : ℂ) ^ N * φ ((g₂⁻¹).1 * l * g₁.1)

def MatrixThetaSum (K : Type) [Field K] [NumberField K] (N : ℕ) (φ : Matrix (Fin N) (Fin N) (NumberField.AdeleRing (NumberField.RingOfIntegers K) K) → ℂ) : ℂ :=
  ∑' l : Matrix (Fin N) (Fin N) K, φ (l.map (algebraMap K _))

def matrixBiMul {F : Type} [Field F] {N : ℕ} (g₁ g₂ : GL (Fin N) F) : Matrix (Fin N) (Fin N) F ≃ₗ[F] Matrix (Fin N) (Fin N) F where
  toFun l := g₂.1 * l * (g₁⁻¹).1
  invFun l := (g₂⁻¹).1 * l * g₁.1
  map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r x := by simp
  left_inv l := by
    simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    simp [Matrix.mul_assoc]
  right_inv l := by
    simp only [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    simp [Matrix.mul_assoc]

def HeisRel : Prop := ∀ (F Y Y' : Type) [Field F] [AddCommGroup Y] [Module F Y] [AddCommGroup Y'] [Module F Y']
  (ψ : AddChar F ℂ) (B : Y →ₗ[F] Y' →ₗ[F] F), (2 : F) ≠ 0 → ∀ (y₁ y₂ : Y) (y₁' y₂' : Y') (φ : Y → ℂ),
    rho ψ B y₁ y₁' (rho ψ B y₂ y₂' φ) = ψ ((2 : F)⁻¹ * sympl B (y₁, y₁') (y₂, y₂')) • rho ψ B (y₁ + y₂) (y₁' + y₂') φ

def LeviK1 : Prop := ∀ (F Y Y' : Type) [Field F] [AddCommGroup Y] [Module F Y] [AddCommGroup Y'] [Module F Y']
  (ψ : AddChar F ℂ) (B : Y →ₗ[F] Y' →ₗ[F] F) (L : Y ≃ₗ[F] Y) (L' : Y' ≃ₗ[F] Y') (κ : ℂ), IsLeviPair B L L' →
    ∀ y y' (φ : Y → ℂ), levi κ L (rho ψ B y y' φ) = rho ψ B (L y) (L' y') (levi κ L φ)

def LeviActionFormula : Prop := ∀ (F : Type) [Field F] (N : ℕ) (μ : Fˣ →* ℂˣ) (g₁ g₂ : GL (Fin N) F) (φ : Matrix (Fin N) (Fin N) F → ℂ),
  ∃ d : Fˣ, (d : F) = LinearMap.det (matrixBiMul g₁ g₂).toLinearMap ∧
    levi ((μ d⁻¹ : ℂˣ) : ℂ) (matrixBiMul g₁ g₂) φ = actSplit N μ g₁ g₂ φ

def ActSplitMul : Prop := ∀ (F : Type) [Field F] (N : ℕ) (μ : Fˣ →* ℂˣ) (g₁ g₂ h₁ h₂ : GL (Fin N) F)
  (φ : Matrix (Fin N) (Fin N) F → ℂ), actSplit N μ (g₁ * h₁) (g₂ * h₂) φ = actSplit N μ g₁ g₂ (actSplit N μ h₁ h₂ φ)

def PsiCont {A : Type} [CommRing A] [TopologicalSpace A] {c : A ≃+* A} (ψ : Psi A c) : Prop := Continuous ψ.ψ

def KudlaSplittingSplit : Prop := ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F] [CharZero F]
  [MeasurableSpace F] [BorelSpace F] (N : ℕ) (ψ : Psi (F × F) (RingEquiv.prodComm)) (χ : (F × F)ˣ →* ℂˣ)
  (Q : Matrix (Fin N) (Fin N) (F × F)) (μ : Measure (F × F)), PsiCont ψ → IsSplitting RingEquiv.prodComm N χ →
  Continuous (fun a : (F × F)ˣ => (χ a : ℂ)) → IsHermForm RingEquiv.prodComm Q → μ.IsAddHaarMeasure →
    Nonempty (Siegel RingEquiv.prodComm N ψ χ Q (NonarchSchwartzMatrix (F × F) N) μ)

def KudlaSplittingField : Prop := ∀ (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [LocallyCompactSpace E] [CharZero E]
  [MeasurableSpace E] [BorelSpace E] (c : E ≃+* E), IsInvol c → (∃ x, c x ≠ x) → Continuous c → ∀ (N : ℕ) (ψ : Psi E c)
  (χ : Eˣ →* ℂˣ) (Q : Matrix (Fin N) (Fin N) E) (μ : Measure E), PsiCont ψ → IsSplitting c N χ →
  Continuous (fun a : Eˣ => (χ a : ℂ)) → IsHermForm c Q → μ.IsAddHaarMeasure → Nonempty (Siegel c N ψ χ Q (NonarchSchwartzMatrix E N) μ)

end ArtinGalois.UnitaryWeilRepresentation

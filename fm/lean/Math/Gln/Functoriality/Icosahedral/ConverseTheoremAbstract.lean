import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.Cv
structure AD (k A F : Type) [Field k] [CommRing A] [TopologicalSpace A] [MeasurableSpace A] [NormedField F] where
  φ : k →+* A
  π : A →+* F
  ι : F →ₙ+* A
  χ : AddChar A ℂ
  m : Measure A
  ϖ : Fˣ
  prob : IsProbabilityMeasure m
  cpt : ∃ C, IsCompact C ∧ m Cᶜ = 0
  χc : Continuous χ
  χn : ∀ x, ‖χ x‖ = 1
  χr : ∀ q, χ (φ q) = 1
  tr : ∀ f : A → ℂ, Continuous f → (∀ q x, f (φ q + x) = f x) → ∀ a, ∫ x, f (x + a) ∂m = ∫ x, f x ∂m
  sc : ∀ f : A → ℂ, Continuous f → (∀ q x, f (φ q + x) = f x) → ∀ c : k, c ≠ 0 → ∫ x, f (φ c * x) ∂m = ∫ x, f x ∂m
  uq : ∀ f : A → ℂ, Continuous f → (∀ q x, f (φ q + x) = f x) → (∀ c : k, ∫ x, f x * χ (-(φ c * x)) ∂m = 0) → f = 0
  πι : ∀ x, π (ι x) = x
  mul : ∀ a x, a * ι x = ι (π a * x)
  den : DenseRange fun q : k => π (φ q)
  ϖ1 : ‖ϖ.val‖ < 1
  dsc : ∀ x : F, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ.val‖
  c0 : ∀ x : F, ‖x‖ ≤ 1 → χ (ι x) = 1
  c1 : ∀ x : F, (∀ y : F, ‖y‖ ≤ 1 → χ (ι (x * y)) = 1) → ‖x‖ ≤ 1
section loc
variable {F : Type} [NormedField F]
def fl (i j : Fin 5) : ℕ := if i.val % 2 = 0 ∧ j.val % 2 = 1 then 0 else 1
def l0 (j : Fin 5) : ℕ := if j = 2 ∨ j = 4 then 1 else 0
def InLevelSubgroupGL5 (ϖ : Fˣ) (g : GL (Fin 5) F) : Prop := ∀ i j, ‖(g.val - 1) i j‖ ≤ ‖ϖ.val‖ ^ fl i j
def InLevelSubgroup (ϖ : Fˣ) (r : ℕ) (g : GL (Fin 5) F) : Prop := InLevelSubgroupGL5 ϖ g ∧ ∀ j, ‖(g.val - 1) 4 j‖ ≤ ‖ϖ.val‖ ^ (r + l0 j)
def characterArgumentGL5 (ϖ : Fˣ) (g : GL (Fin 5) F) : F :=
  (ϖ⁻¹).val * g.val 0 1 + (ϖ⁻¹).val ^ 2 * g.val 1 0 + (ϖ⁻¹).val * g.val 2 3 + (ϖ⁻¹).val ^ 2 * g.val 3 4
def dg (ϖ : Fˣ) (a : Fin 5 → ℕ) : GL (Fin 5) F :=
  ⟨diagonal fun i => (ϖ⁻¹).val ^ a i, diagonal fun i => ϖ.val ^ a i,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext i; rw [← mul_pow]; simp,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext i; rw [← mul_pow]; simp⟩
def yY (ϖ : Fˣ) : GL (Fin 5) F := dg ϖ ![0, 0, 3, 2, 0]
def y0 (ϖ : Fˣ) : GL (Fin 5) F := dg ϖ ![4, 3, 3, 2, 0]
def InJ (ϖ : Fˣ) (j : GL (Fin 2) F) : Prop := ‖j.val 0 0 - 1‖ ≤ ‖ϖ.val‖ ∧ ‖j.val 0 1‖ ≤ 1 ∧ ‖j.val 1 0‖ ≤ ‖ϖ.val‖ ∧ ‖j.val 1 1 - 1‖ ≤ ‖ϖ.val‖
def characterArgumentGL2 (ϖ : Fˣ) (j : GL (Fin 2) F) : F := (ϖ⁻¹).val * j.val 0 1 + (ϖ⁻¹).val ^ 2 * j.val 1 0
end loc
section uni
variable {A : Type} [CommRing A]
def nn (a : Fin 4 → A) : GL (Fin 5) A := RamanujanSelberg.uni (i := 4) fun p : RamanujanSelberg.Blk 5 4 => a ⟨p.1.1.val, p.2.1⟩
def el (i j : Fin 5) (x : A) : GL (Fin 5) A := if h : i = j then 1 else
  ⟨1 + single i j x, 1 - single i j x, by
    have : single i j x * single i j x = 0 := single_mul_single_of_ne (h := Ne.symm h) ..
    simp [add_mul, mul_sub, this], by
    have : single i j x * single i j x = 0 := single_mul_single_of_ne (h := Ne.symm h) ..
    simp [mul_add, sub_mul, this]⟩
def mm (t : Fin 3 → A) : GL (Fin 5) A := el 0 3 (t 0) * el 1 3 (t 1) * el 2 3 (t 2)
def InP (g : GL (Fin 5) A) : Prop := ∀ j, g.val 4 j = if j = 4 then 1 else 0
def InSubgroupQ (g : GL (Fin 5) A) : Prop := ∀ i, g.val i 2 = if i = 2 then 1 else 0
end uni
namespace AD
variable {k A F : Type} [Field k] [CommRing A] [TopologicalSpace A] [MeasurableSpace A] [NormedField F] (D : AD k A F)
def rat : GL (Fin 5) k →* GL (Fin 5) A := GeneralLinearGroup.map D.φ
def loc : GL (Fin 5) A →* GL (Fin 5) F := GeneralLinearGroup.map D.π
def jl : GL (Fin 5) F →* GL (Fin 5) A := RamanujanSelberg.emb D.ι
def Lam (g : GL (Fin 5) F) : ℂ := D.χ (D.ι (characterArgumentGL5 D.ϖ g))
def cf1 (f : GL (Fin 5) A → ℂ) (g : GL (Fin 5) A) : ℂ := ∫ a : Fin 4 → A, f (nn a * g) * D.χ (-a 3) ∂Measure.pi fun _ => D.m
def cfY (f : GL (Fin 5) A → ℂ) (g : GL (Fin 5) A) : ℂ := ∫ t : Fin 3 → A, D.cf1 f (mm t * g) * D.χ (-t 2) ∂Measure.pi fun _ => D.m
structure UV (r : ℕ) (U V : GL (Fin 5) A → ℂ) : Prop where
  r1 : 1 ≤ r
  cU : Continuous U
  cV : Continuous V
  leftInvariantSubgroup : ∀ γ, InP γ → ∀ g, U (D.rat γ * g) = U g
  qV : ∀ γ, InSubgroupQ γ → ∀ g, V (D.rat γ * g) = V g
  leftInvariantScalar : ∀ (c : kˣ) g, U (D.rat (GeneralLinearGroup.scalar _ c) * g) = U g
  zV : ∀ (c : kˣ) g, V (D.rat (GeneralLinearGroup.scalar _ c) * g) = V g
  kU : ∀ κ, InLevelSubgroup D.ϖ r κ → ∀ g, U (g * D.jl κ) = D.Lam κ * U g
  kV : ∀ κ, InLevelSubgroup D.ϖ r κ → ∀ g, V (g * D.jl κ) = D.Lam κ * V g
  yy : ∀ g, InLevelSubgroup D.ϖ r ((yY D.ϖ)⁻¹ * D.loc g) → D.cfY U g = D.cfY V g
end AD
def ForallAbstractAdelicData (P : ∀ (k A F : Type) [Field k] [CommRing A] [TopologicalSpace A] [MeasurableSpace A] [NormedField F], AD k A F → Prop) : Prop :=
  ∀ (k A F : Type) [Field k] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A] [NormedField F] [IsUltrametricDist F] (D : AD k A F), P k A F D
def Grp : Prop := ∀ (F : Type) [NormedField F] [IsUltrametricDist F] (ϖ : Fˣ), ‖ϖ.val‖ < 1 →
  (InLevelSubgroupGL5 ϖ 1 ∧ ∀ g h, InLevelSubgroupGL5 ϖ g → InLevelSubgroupGL5 ϖ g⁻¹ ∧ (InLevelSubgroupGL5 ϖ h → InLevelSubgroupGL5 ϖ (g * h) ∧ ‖characterArgumentGL5 ϖ (g * h) - characterArgumentGL5 ϖ g - characterArgumentGL5 ϖ h‖ ≤ 1)) ∧
  ∀ r, 1 ≤ r → InLevelSubgroup ϖ r 1 ∧ (∀ g h, InLevelSubgroup ϖ r g → InLevelSubgroup ϖ r g⁻¹ ∧ (InLevelSubgroup ϖ r h → InLevelSubgroup ϖ r (g * h))) ∧
    (∀ g, InLevelSubgroupGL5 ϖ g → InP g → InLevelSubgroup ϖ r g) ∧
    ∀ g, InLevelSubgroup ϖ r g → ∃ p κ, g = p * κ ∧ InP p ∧ InLevelSubgroupGL5 ϖ p ∧ InLevelSubgroup ϖ r κ ∧ characterArgumentGL5 ϖ κ = 0 ∧ ∀ i j, ‖(κ.val - 1) i j‖ ≤ ‖ϖ.val‖ ^ r
def SecondStepClaim : Prop := ForallAbstractAdelicData fun _ _ _ _ _ _ _ _ D => ∀ r U V, D.UV r U V → ∀ g,
  InLevelSubgroup D.ϖ r ((dg D.ϖ ![0, 0, 0, 2, 0])⁻¹ * D.loc g) → D.cf1 U g = D.cf1 V g
def Claim : Prop := ForallAbstractAdelicData fun _ _ _ _ _ _ _ _ D => ∀ r U V, D.UV r U V → ∀ g, InLevelSubgroup D.ϖ r (D.loc g) →
  ∫ s, (U (el 2 4 s * g) - V (el 2 4 s * g)) ∂D.m = 0
def End : Prop := ForallAbstractAdelicData fun k _ _ _ _ _ _ _ D => ∀ r U V, D.UV r U V → ∀ g, InLevelSubgroup D.ϖ r (D.loc g) → ∀ t : k,
  ‖D.π (D.φ t)‖ ≤ ‖D.ϖ.val‖ ^ r → U (D.rat (el 4 0 t) * g) = U g
def Core : Prop := ForallAbstractAdelicData fun _ _ _ _ _ _ _ _ D => ∀ r U V, D.UV r U V → ∀ g, InLevelSubgroup D.ϖ r (D.loc g) → ∀ γ,
  InLevelSubgroup D.ϖ r (D.loc (D.rat γ)) → U (D.rat γ * g) = U g
def TCl2 : Prop := Grp → SecondStepClaim
def TClaim : Prop := Grp → SecondStepClaim → Claim
def TEnd : Prop := Grp → Claim → End
def ConverseTheoremCore : Prop := Grp → End → Core
end IcosahedralArtin.Cv

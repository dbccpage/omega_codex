import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

abbrev Mat (S : Type) (n : ℕ) := Matrix (Fin n) (Fin n) S
abbrev Ten (S J : Type) (n : ℕ) := (J → Fin n) → S

def StandardAlternatingMatrix₂ (S : Type) [Ring S] (g : ℕ) : Mat S (g + g) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 1 (-1) 0)

section
variable {S J : Type} [CommRing S] [Fintype J] [DecidableEq J]

def IsSymplecticMatrix (T : Mat S (g + g)) : Prop := Tᵀ * StandardAlternatingMatrix₂ S g * T = StandardAlternatingMatrix₂ S g
def IsInSymplecticLieAlgebra (X : Mat S (g + g)) : Prop := Xᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * X = 0

def stabL (W : Submodule S (Ten S J (g + g))) : Set (Mat S (g + g)) :=
  {X | IsInSymplecticLieAlgebra X ∧ ∀ w ∈ W, der X w ∈ W}
def stabG (W : Submodule S (Ten S J (g + g))) : Set (Mat S (g + g)) :=
  {T | IsSymplecticMatrix T ∧ ∀ w ∈ W, ev w T ∈ W}
end

def bc {R I : Type} (S : Type) [CommRing R] [CommRing S] [Algebra R S] (W : Submodule R (I → R)) :
    Submodule S (I → S) :=
  Submodule.span S ((fun w i => algebraMap R S (w i)) '' (W : Set (I → R)))

noncomputable def nm {a b S : Type} [Fintype a] [Fintype b] [Norm S] (X : Matrix a b S) : ℝ :=
  ∑ i, ∑ j, ‖X i j‖

def cx (T : Mat ℝ n) : Mat ℂ n := T.map (↑)
def qr (T : Mat ℚ n) : Mat ℝ n := T.map (↑)
def zq (T : Mat ℤ n) : Mat ℚ n := T.map (↑)
def zr (m : Fin n → ℤ) : Fin n → ℝ := fun i => m i
noncomputable def rr (N : ℕ) (m : Fin n → ℤ) : Fin n → ℝ := fun i => (m i : ℝ) / N
def Den (d : ℕ) (T : Mat ℚ n) : Prop := d ≠ 0 ∧ ∃ M : Mat ℤ n, zq M = (d : ℚ) • T

noncomputable def NormalizedPeriodMatrix (Ω : Mat ℂ g) : Matrix (Fin g) (Fin (g + g)) ℂ :=
  of fun i => Fin.append (Ω i) (Pi.single i 1)
def Sieg (Ω : Mat ℂ g) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef
def Reg (H : ℝ) (Ω : Mat ℂ g) : Prop := ∀ v : Fin g → ℝ, v ⬝ᵥ v ≤ H * (v ⬝ᵥ Ω.map im *ᵥ v)
def Sim (T T' : Mat ℂ (g + g)) : Prop :=
  ∃ A : Mat ℂ g, IsUnit A ∧ NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T = A * (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T')
noncomputable def per (T : Mat ℂ (g + g)) : Mat ℂ g :=
  ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T).submatrix id (Fin.natAdd g))⁻¹ * (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T).submatrix id (Fin.castAdd g)
def InU (T : Mat ℂ (g + g)) : Prop := ∃ s : Mat ℝ (g + g), IsSymplecticMatrix s ∧ Sim T (cx s)
def Hol (Φ : Mat ℂ (g + g) → ℂ) : Prop :=
  (∀ T, InU T → DifferentiableAt ℂ (fun M : Fin (g + g) → Fin (g + g) → ℂ => Φ (of M)) (of.symm T)) ∧
    ∀ T T', InU T' → Sim T T' → Φ T = Φ T'
noncomputable def FrameComplexStructure₅ (k : Mat ℝ (g + g)) : Mat ℝ (g + g) := k⁻¹ * StandardAlternatingMatrix₂ ℝ g * k

section
variable {J : Type} [Fintype J] [DecidableEq J]
def Step (W : Submodule ℝ (Ten ℝ J (g + g))) (r : ℝ) (k k' : Mat ℝ (g + g)) : Prop :=
  IsSymplecticMatrix k ∧ IsSymplecticMatrix k' ∧ nm (k' * k⁻¹ - 1) ≤ r ∧ ∃ T ∈ stabG (bc ℂ W),
    nm (cx k * T * (cx k)⁻¹ - 1) ≤ r ∧ Sim (cx k * T) (cx k')
def Reach (W : Submodule ℝ (Ten ℝ J (g + g))) (r : ℝ) (m : ℕ) (k k' : Mat ℝ (g + g)) : Prop :=
  ∃ c : ℕ → Mat ℝ (g + g), c 0 = k ∧ c m = k' ∧ ∀ i < m, Step W r (c i) (c (i + 1))
def Tiny (W : Submodule ℝ (Ten ℝ J (g + g))) (Φ : Mat ℂ (g + g) → ℂ) (k : Mat ℝ (g + g))
    (r η : ℝ) : Prop :=
  ∀ T ∈ stabG (bc ℂ W), nm (cx k * T * (cx k)⁻¹ - 1) ≤ r → ‖Φ (cx k * T)‖ ≤ η
end

section
variable {d : ℕ}
def ip (A B : Mat ℝ n) : ℝ := (Aᵀ * B).trace
def Orth (e : Fin d → Mat ℝ n) : Prop := ∀ i j, ip (e i) (e j) = if i = j then 1 else 0
def lin (b : Fin d → Mat ℝ n) : Submodule ℝ (Mat ℝ n) := Submodule.span ℝ (Set.range b)
def SubAlg (L : Submodule ℝ (Mat ℝ (g + g))) : Prop :=
  (∀ X ∈ L, IsInSymplecticLieAlgebra X) ∧ ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L
def Nrm (L : Submodule ℝ (Mat ℝ n)) (Z : Mat ℝ n) : Prop := ∀ X ∈ L, Z * X - X * Z ∈ L
noncomputable def sym (X : Mat ℝ n) : Mat ℝ n := (1 / 2 : ℝ) • (X + Xᵀ)
def AdjointOffFrameNormSq (e : Fin d → Mat ℝ n) (Z : Mat ℝ n) : ℝ :=
  ∑ i, ip (Z * e i - e i * Z) (Z * e i - e i * Z) - ∑ i, ∑ j, ip (e j) (Z * e i - e i * Z) ^ 2
noncomputable def uu (b : Fin d → Mat ℝ n) (k : Mat ℝ n) : ℝ :=
  Real.log (of fun i j => ip (k * b i * k⁻¹) (k * b j * k⁻¹)).det / 2
noncomputable def eb (b : Fin d → Mat ℝ n) (y : Fin d → ℝ) : Mat ℝ n :=
  NormedSpace.exp (∑ i, y i • b i)
def Gain (b : Fin d → Mat ℝ (g + g)) (k : Mat ℝ (g + g)) (r c : ℝ) : Prop :=
  ∃ X ∈ lin b, nm (k * X * k⁻¹) ≤ 1 ∧ ∃ l : ℝ → ℝ, Continuous l ∧
    2 * Real.pi * c ≤ ∫ t in (0 : ℝ)..2 * Real.pi, l t ∧ ∀ (t : ℝ) s, IsSymplecticMatrix s →
      Sim (cx k * NormedSpace.exp (circleMap 0 r t • cx X)) (cx s) → uu b k + l t ≤ uu b s
end

def fs {R : Type} (x : Fin (g + g) → R) : Fin g → R := fun i => x (Fin.castAdd g i)
def sn {R : Type} (x : Fin (g + g) → R) : Fin g → R := fun i => x (Fin.natAdd g i)
def RealAlternatingForm (x y : Fin (g + g) → ℝ) : ℝ := x ⬝ᵥ StandardAlternatingMatrix₂ ℝ g *ᵥ y
noncomputable def thetaConstantWithChar (Ω : Mat ℂ g) (x : Fin (g + g) → ℝ) : ℂ :=
  ∑' l : Fin g → ℤ, exp (Real.pi * I * ((zc l + rc (fs x)) ⬝ᵥ Ω *ᵥ (zc l + rc (fs x))
    + ((2 : ℂ) • zc l + rc (fs x)) ⬝ᵥ rc (sn x)))
noncomputable def tr (b : Fin (g + g) → ℝ) (F : (Fin (g + g) → ℝ) → ℂ) (x : Fin (g + g) → ℝ) : ℂ :=
  ee (RealAlternatingForm b x / 2) * F (x + b)
def IsSec (Ω : Mat ℂ g) (F : (Fin (g + g) → ℝ) → ℂ) : Prop :=
  ∃ f : (Fin g → ℂ) → ℂ, Differentiable ℂ f ∧
    ∀ x, F x = exp (Real.pi * I * (rc (fs x) ⬝ᵥ NormalizedPeriodMatrix Ω *ᵥ rc x)) * f (NormalizedPeriodMatrix Ω *ᵥ rc x)
def SignSec (Ω : Mat ℂ g) (F : (Fin (g + g) → ℝ) → ℂ) : Prop :=
  IsSec Ω F ∧ ∀ l : Fin (g + g) → ℤ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ tr (zr l) F = ε • F
abbrev CharacteristicVector₂ (n : ℕ) := Fin n → Fin 4
noncomputable def ch (β : CharacteristicVector₂ n) : Fin n → ℝ := fun i => ((β i : ℕ) : ℝ) / 4

structure Facts (g : ℕ) : Prop where
  sec : ∀ Ω : Mat ℂ g, Sieg Ω → IsSec Ω (thetaConstantWithChar Ω)
  per : ∀ Ω : Mat ℂ g, Sieg Ω → ∀ l : Fin (g + g) → ℤ,
    tr (zr l) (thetaConstantWithChar Ω) = (-1 : ℂ) ^ (fs l ⬝ᵥ sn l) • thetaConstantWithChar Ω
  uniq : ∀ (Ω : Mat ℂ g) F, Sieg Ω → IsSec Ω F →
    (∀ l : Fin (g + g) → ℤ, tr (zr l) F = (-1 : ℂ) ^ (fs l ⬝ᵥ sn l) • F) → ∃ c : ℂ, F = c • thetaConstantWithChar Ω
  sign : ∀ (Ω : Mat ℂ g) F, Sieg Ω → SignSec Ω F →
    ∃ (c : ℂ) (h : Fin (g + g) → ℤ), F = c • tr (rr 2 h) (thetaConstantWithChar Ω)
  trans : ∀ (Ω : Mat ℂ g) F b, Sieg Ω → IsSec Ω F → IsSec Ω (tr b F)
  act : ∀ (k T : Mat ℝ (g + g)) F, IsSymplecticMatrix k → IsSymplecticMatrix T → IsSec (MumfordTateTateForms.per (cx k)) F →
    IsSec (MumfordTateTateForms.per (cx (k * T))) fun x => F (T *ᵥ x)
  nz : ∀ Ω : Mat ℂ g, Sieg Ω → ∀ x, ∃ β, thetaConstantWithChar Ω (x + ch β) ≠ 0
  inj : ∀ Ω : Mat ℂ g, Sieg Ω → ∀ x y (c : ℂ),
    (∀ β, tr (ch β) (thetaConstantWithChar Ω) x = c * tr (ch β) (thetaConstantWithChar Ω) y) → ∃ l, x - y = zr l
  big : ∀ Ω : Mat ℂ g, Sieg Ω → ∃ x, 1 ≤ ‖thetaConstantWithChar Ω x‖

def Conj (σ : ℂ ≃+* ℂ) (N : ℕ) (F F' : (Fin (g + g) → ℝ) → ℂ) (U : Mat ℤ (g + g)) (χ : ℤ) : Prop :=
  (∀ m, σ (F (rr N m)) = F' (rr N (U *ᵥ m))) ∧ σ (ee (1 / (2 * N ^ 2))) = ee (χ / (2 * N ^ 2)) ∧
    ∀ i j, (2 * N ^ 2 : ℤ) ∣ (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U - χ • StandardAlternatingMatrix₂ ℤ g) i j

def OpenKer {K : IntermediateField ℚ ℂ} (X : GalRep K n) : Prop :=
  ∀ N : ℕ, N ≠ 0 → ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧
    ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ z ∈ F, γ z = z) → X.r N γ = 1

structure Pt (g : ℕ) where
  k : Mat ℝ (g + g)
  sp : IsSymplecticMatrix k
  K : IntermediateField ℚ ℂ
  fin : FiniteDimensional ℚ K
  X : GalRep K (g + g)
  cont : OpenKer X
  c : ℂ
  c_ne : c ≠ 0
  law : ∀ (γ : ℂ ≃ₐ[K] ℂ) (N : ℕ), N ≠ 0 → ∃ U χ,
    Conj γ.toRingEquiv N (c • thetaConstantWithChar (per (cx k))) (c • thetaConstantWithChar (per (cx k))) U χ ∧
    (∀ i j, (32 : ℤ) ∣ (U - 1) i j) ∧ U.map (Int.cast : ℤ → ZMod N) = X.r N γ ∧
    (χ : ZMod N) = X.χ N γ
  H : ℝ
  size : ∀ (N : ℕ) m, N ≠ 0 → IsSmallAlgebraicInteger H (c * thetaConstantWithChar (per (cx k)) (rr N m))

section
variable {K : IntermediateField ℚ ℂ} {J : Type} [Fintype J] [DecidableEq J]
def FixMod (X : GalRep K n) (N : ℕ) (γ : ℂ ≃ₐ[K] ℂ) (j : ℕ) (w : Ten ℤ J n) : Prop :=
  ev (fun i => (w i : ZMod N)) (X.r N γ) = X.χ N γ ^ j • fun i => (w i : ZMod N)
def TateAt (X : GalRep K n) (p j : ℕ) (w : Ten ℤ J n) : Prop :=
  ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧
    ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ z ∈ F, γ z = z) → ∀ ν, FixMod X (p ^ ν) γ j w
def TateAll (X : GalRep K n) (j : ℕ) (W : Submodule ℚ (Ten ℚ J n)) : Prop :=
  ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ z ∈ F, γ z = z) →
    ∀ w : Ten ℤ J n, (fun i => (w i : ℚ)) ∈ W → ∀ N, N ≠ 0 → FixMod X N γ j w
def AllFix (X : GalRep K n) (j : ℕ) (W : Submodule ℚ (Ten ℚ J n)) : Prop :=
  ∀ γ (w : Ten ℤ J n), (fun i => (w i : ℚ)) ∈ W → ∀ N, N ≠ 0 → FixMod X N γ j w
def OnePrime (X : GalRep K n) : Prop :=
  ∀ j : ℕ, ∃ W : Submodule ℚ (Ten ℚ (Fin (2 * j)) n), TateAll X j W ∧
    ∀ p : ℕ, p.Prime → ∀ w, TateAt X p j w → (fun i => (w i : ℚ)) ∈ W
end

structure CMRep {K : IntermediateField ℚ ℂ} (X : GalRep K (g + g)) (b : Fin (g + g) → Fin g → ℂ) where
  span : Submodule.span ℝ (Set.range b) = ⊤
  cont : OpenKer X
  a : Mat ℂ g
  α : Mat ℤ (g + g)
  ha : ∀ j, a *ᵥ b j = ∑ i, α i j • b i
  sep : (α.map (Int.cast : ℤ → ℚ)).charpoly.Separable
  comm : ∀ N : ℕ, N ≠ 0 → ∀ γ, X.r N γ * α.map (↑) = α.map (↑) * X.r N γ
  hodge : ∀ z h, IsHodgeMatrix b z h → hᵀ * StandardAlternatingMatrix₂ ℝ g * h = Complex.normSq z • StandardAlternatingMatrix₂ ℝ g
  tate : ∀ N : ℕ, N ≠ 0 → ∀ γ, (X.r N γ)ᵀ * StandardAlternatingMatrix₂ (ZMod N) g * X.r N γ = X.χ N γ • StandardAlternatingMatrix₂ (ZMod N) g
  m₀ : ℕ
  loc : ∀ (p : ℕ) [Fact p.Prime], m₀ < p → ∀ (ι : Qb →+* PadicAlgCl p) (γ : ℂ ≃ₐ[K] ℂ),
    Inert ι γ.toRingEquiv → ∀ (m : ℕ) (c : Qb), (c : ℂ) = a.charpoly.eval (m : ℂ) → ‖ι c‖ = 1 →
      ∀ (ν : ℕ) (v : Fin (g + g) → ZMod (p ^ ν)), α.map (↑) *ᵥ v = m • v → X.r (p ^ ν) γ *ᵥ v = v
  unr : ∀ (q : ℕ) [Fact q.Prime], m₀ < q → ∀ (ι : Qb →+* PadicAlgCl q) (γ : ℂ ≃ₐ[K] ℂ),
    Inert ι γ.toRingEquiv → ∀ N : ℕ, N.Coprime q → X.r N γ = 1

end MumfordTateTateForms

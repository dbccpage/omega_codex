import Gln.AbelianVarieties.EffectiveTheta.Forms.Statement

namespace ThetaBound

open Matrix AbelianVarietyPoints NumberField CategoryTheory AlgebraicGeometry

abbrev Residues : Type := ∀ N : ℕ+, ZMod N

abbrev Rank (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure IsPolarisation (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def DualBound (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : endRing j →+ ℤ, ∃ b : endRing j, ∀ a : endRing j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def IsLinear (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def IsConjugate (r r' : Matrix κ κ Residues) (a a' : Matrix κ κ ℤ) : Prop := r' * a.map (↑) = a'.map (↑) * r

def IsConjugateForm (r : Matrix κ κ Residues) (c : Residues) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def HasPolarisedConjugates (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ Residues) (χ : G →* Residues) (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧ IsConjugateForm (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → IsConjugateForm (ρ s) (χ s) E E

end

def IsCyclotomic {K : Fld} (χ : Gal K →* Residues) : Prop :=
  ∀ (s : Gal K) (N : ℕ+) (ζ : Qb), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure PeriodFrame {K : Fld} (A : AbVar K) (e : Qb →+* ℂ) (g : ℕ) where
  chart : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, chart)
  exp : (Fin g → ℂ) →+ AdditivePoints₂ A (e.comp (algebraMap K Qb))
  period : Matrix (Fin g) (Rank g) ℂ
  complex : Matrix (Rank g) (Rank g) ℝ
  torsion : (Rank g → ℚ) →+ Geo A
  law : Gal K →* Matrix (Rank g) (Rank g) Residues
  dim_eq : dim A = g
  isExp : IsExp parameter exp
  isPeriod : IsPeriod period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : Rank g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, AdditivePoints₂.map A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  smul_torsion : ∀ (s : Gal K) (N : ℕ+) (m m' : Rank g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def PeriodFrames : Prop := ∀ (K : Fld) [NumberField K], (∃ χ : Gal K →* Residues, IsCyclotomic χ) ∧
  ∀ (A : AbVar K) (e : Qb →+* ℂ), Nonempty (PeriodFrame A e (dim A)) ∧ ∀ g (F : PeriodFrame A e g) (N : ℕ+),
    ∃ Z : Finset Qb, ∀ s : Gal K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def LinearMaps : Prop := ∀ (K : Fld) [NumberField K] (A B : AbVar K) (e : Qb →+* ℂ) (g : ℕ) (F : PeriodFrame A e g)
  (F' : PeriodFrame B e g) (a : Matrix (Rank g) (Rank g) ℤ), IsLinear F.complex F'.complex a →
    (∀ s, ∃ a', IsLinear F.complex F'.complex a' ∧ IsConjugate (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, IsConjugate (F.law s) (F'.law s) a a) → ∃ (f : A.X ≅ B.X) (φ : Geo A →+ Geo B),
        (∀ P, (φ P).hom = P.hom ≫ f.hom) ∧ ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def ConjugateForms : Prop := ∀ (K : Fld) [NumberField K] (A : AbVar K) (e : Qb →+* ℂ) (g : ℕ) (F : PeriodFrame A e g) χ,
  IsCyclotomic χ → ∀ E k, IsPolarisation F.complex E k → HasPolarisedConjugates F.complex F.law χ E

def TwistedSquares : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (endRing j)) (E : G → Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t →
  Fintype.card G ≤ t → DualBound j t.factorial → (∀ s, IsPolarisation j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : endRing j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → endRing j),
    IsPolarisation j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def InvariantForm : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ Residues) (χ : G →* Residues) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → DualBound j t.factorial → IsPolarisation j E t.factorial → HasPolarisedConjugates j ρ χ E →
  (∀ s a, IsLinear j j a → ∃ a', IsLinear j j a' ∧ IsConjugate (ρ s) (ρ s) a a') →
  ∃ E', IsPolarisation j E' (H t).factorial ∧ ∀ s, IsConjugateForm (ρ s) (χ s) E' E'

def TableCount : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ (n : ℕ) (K : Fld) [NumberField K] (G : Type) [Monoid G]
  [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
  ∃ S : Finset (Gal K →* G), S.card ≤ B n ∧ ∀ ρ : Gal K →* G,
    (∃ Z : Finset Qb, ∀ s : Gal K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
    (∀ (w : FinitePrime₃ K) (E : Emb w) (s : Gal K), n < E.p → IsFrob E.e 1 s.1 → ρ s = 1) → ρ ∈ S

end ThetaBound

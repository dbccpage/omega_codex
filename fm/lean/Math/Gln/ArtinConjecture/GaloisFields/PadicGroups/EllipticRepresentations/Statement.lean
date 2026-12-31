import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.EllipticPrimeRank
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF} {n : ℕ}
abbrev LocalResidueField₂ (x : LocalCorrespondence.LF) : Type := IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.F)

def IsoVec (e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (LocalResidueField₂ x)) (σ : Irr x n)
    (a : σ.V) : Prop :=
  ∀ (X : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F)) (g : x.G n),
    g.val = 1 + ϖ.val ^ (e - 1) • X.map (fun y => (y : x.K)) →
    σ.π g a = ψ₀ (Matrix.trace (β * X.map (IsLocalRing.residue _))) • a

def mult (e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (LocalResidueField₂ x)) (σ : Irr x n) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {a | IsoVec e ϖ ψ₀ β σ a})

def Ell (e : ℕ) (σ : Irr x n) : Prop := 2 ≤ e ∧ ∃ (ϖ : x.Kˣ) (ψ₀ : AddChar (LocalResidueField₂ x) ℂ)
  (β : Matrix (Fin n) (Fin n) (LocalResidueField₂ x)) (a : σ.V), RamanujanSelberg.Unif x.v ϖ ∧ ψ₀ ≠ 1 ∧ Irreducible β.charpoly ∧ a ≠ 0 ∧
    IsoVec e ϖ ψ₀ β σ a

def E1 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ x : LocalCorrespondence.LF, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ (∀ (e : ℕ) (σ : Irr x n), Ell e σ →
  σ.SC ∧ (∀ (ϖ : x.Kˣ) (ψ₀ : AddChar (LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (LocalResidueField₂ x)), RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 →
    Irreducible β.charpoly → mult e ϖ ψ₀ β σ = 0 ∨
      (c * (x.q : ℝ) ^ (e * n * (n - 1) / 2 : ℝ) ≤ mult e ϖ ψ₀ β σ ∧
        (mult e ϖ ψ₀ β σ : ℝ) ≤ C * (x.q : ℝ) ^ (e * n * (n - 1) / 2 : ℝ)))) ∧
  ∀ (e : ℕ) (ϖ : x.Kˣ) (z : ℂˣ) (m : ℕ) (τ : Fin m → Irr x n) (ω : Fin m → (x.Kˣ →* ℂˣ)), RamanujanSelberg.Unif x.v ϖ →
    (∀ i, Ell e (τ i) ∧ (τ i).IsCentralCharacter (ω i) ∧ ω i ϖ = z) →
    (∀ i j, (τ i).Iso (τ j) → i = j) → (m : ℝ) ≤ C * (x.q : ℝ) ^ (e * n)

def Congr (y : LocalCorrespondence.LF) (ϖ : y.Kˣ) (m : ℕ) (z : y.K) : Prop := ‖z - 1‖ ≤ ‖ϖ.val ^ m‖

def E2 : Prop := ∀ (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec), IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (σ : Irr x n), 2 ≤ n →
  Ell e σ → ∃ (y : LocalCorrespondence.LF) (j : Ext x y) (χ : WD y 1) (ϖ : x.Kˣ), j.deg = n ∧ RamanujanSelberg.Unif x.v ϖ ∧
    (∃ ϖ' : y.Kˣ, (ϖ' : y.K) = j.f ϖ ∧ RamanujanSelberg.Unif y.v ϖ') ∧
    WD.IsInd (fun _ : Fin 1 => j) (fun _ => χ) (r x n σ) ∧
    (∀ ϖ' : y.Kˣ, RamanujanSelberg.Unif y.v ϖ' →
      (∀ w : y.W, Congr y ϖ' e (a y w : y.K) → deg w = 0 → χ.ρ w = 1) ∧
      (∃ w : y.W, Congr y ϖ' (e - 1) (a y w : y.K) ∧ deg w = 0 ∧ χ.ρ w ≠ 1) ∧
      ∀ t : y.K ≃+* y.K, (∀ b, t (j.f b) = j.f b) → t ≠ RingEquiv.refl _ →
        ∃ w w' : y.W, Congr y ϖ' (e - 1) (a y w : y.K) ∧ deg w = 0 ∧ (a y w' : y.K) = t (a y w) ∧ χ.ρ w ≠ χ.ρ w')

def FloorCountTwoSidedBound : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k], ArtinGalois.FieldTowers.BaseField k →
  ∀ Tw : ArtinGalois.FieldTowers.Tower k, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁, (Tw.Floor e).Finite ∧
    c * Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) ≤ (Tw.Floor e).ncard ∧
    ((Tw.Floor e).ncard : ℝ) ≤ C * Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ)
end ArtinGalois.EllipticPrimeRank

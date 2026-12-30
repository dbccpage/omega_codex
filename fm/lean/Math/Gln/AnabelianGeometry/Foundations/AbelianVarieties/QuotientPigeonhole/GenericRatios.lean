import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.TwoPigeonholes

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

def GenericRatiosFree : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (ν n N : ℕ) (A : T.M) (ψ : Fin N → T.M → Ω), ¬ p ∣ ν → IsBasePointFreeFamily k T n A ψ →
    (∀ X Y : T.M, (∃ c : Ω, ∀ j, ψ j Y = c * ψ j X) → Y - X ∈ T.TorsionPreimageSubgroup ν) →
    ∀ X : T.M, T.Gen h (k0 K k Ω) X → ∀ j₀ : Fin N, ψ j₀ X ≠ 0 →
      ∃ i : Fin h → Fin N, AlgebraicIndependent (k0 K k Ω) (fun a => ψ (i a) X / ψ j₀ X)

def FreeFamiliesConjugate : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (x τ : Fin h → Ω),
    AlgebraicIndependent (k0 K k Ω) x → AlgebraicIndependent (k0 K k Ω) τ →
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) ∧ ∀ a, σ (x a) = τ a

def AutPreservesGeneric : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → ∀ X : T.M, T.Gen h (k0 K k Ω) X →
    T.Gen h (k0 K k Ω) (σ • X)

def HomogeneousRootsFinite : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (h D : ℕ)
    (G : MvPolynomial (Fin (h + 2)) L) (τ : Fin h → Ω) (w : Ω → Fin (h + 2) → Ω),
    G ≠ 0 → G.IsHomogeneous D → AlgebraicIndependent L τ →
    (∀ t, w t 0 = 1) → (∀ t a, w t (Fin.succ (Fin.castSucc a)) = τ a) →
    (∀ t, w t (Fin.succ (Fin.last h)) = t) →
    {t : Ω | MvPolynomial.aeval (w t) G = 0}.Finite

def HomogeneousScaling : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (r D : ℕ)
    (G : MvPolynomial (Fin r) L) (v : Fin r → Ω) (c : Ω), G.IsHomogeneous D →
    MvPolynomial.aeval (fun q => c * v q) G = c ^ D * MvPolynomial.aeval v G

theorem fin_funext_zero_middle_last {Ω : Type} {h : ℕ} (f g : Fin (h + 2) → Ω) (h0 : f 0 = g 0)
    (hm : ∀ a : Fin h, f (Fin.succ (Fin.castSucc a)) = g (Fin.succ (Fin.castSucc a)))
    (hl : f (Fin.succ (Fin.last h)) = g (Fin.succ (Fin.last h))) : f = g := by
  funext q
  induction q using Fin.cases with
  | zero => exact h0
  | succ q =>
    induction q using Fin.lastCases with
    | last => exact hl
    | cast a => exact hm a

end PadicSections.G.ZarhinThetaJacobians

import Gln.AnabelianGeometry.CoveringTowers.Forms.Statement
import Gln.AnabelianGeometry.CoveringTowers.Forms.TypeSteps
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Statements

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms

open NumberField Filter Topology

variable {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime]

def IsWeilGerm (t : galoisGroup K → PadicAlgCl p) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (e : AlgebraicClosure L ≃+* AlgebraicClosure K)
    (f : AnabelianReciprocityLaw.GaloisGroup L →ₜ* AnabelianReciprocityLaw.GaloisGroup K) (n : ℕ) (r : AbelianCuspForms.Rep L p n),
    (∀ σ x, f σ (e x) = e (σ x)) ∧ AbelianCuspForms.WeilOfWeightOne r ∧ ∀ᶠ σ in 𝓝 1, t (f σ) = (r σ).val.trace

def HasWeilGerm {Δ : Type} [Group Δ] [TopologicalSpace Δ] (X : Extension Δ (galoisGroup K))
    (s : X.group → PadicAlgCl p) : Prop :=
  ∃ t, IsWeilGerm t ∧ ∀ᶠ e in 𝓝 1, s e = t (X.proj e)

structure Corresponds (ι : PadicAlgCl p ≃+* ℂ) {H : OpenSubgroup (galoisGroup K)} (R : OpenRep p H)
    (π : List (AbelianCuspForms.WeightForm (fieldOf H))) : Prop where
  dim : (π.map (·.f.n)).sum = R.dim
  trace : ∀ᶠ v : AnabelianReciprocityLaw.Place K in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime →
    𝔓.LiesOver v.asIdeal → ∀ σ : AnabelianReciprocityLaw.GaloisGroup K, σ ∈ H →
      (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓) →
        R.character σ = ι.symm (heckeEigenvalue π 𝔓)
  det : ∀ d, R.dim = 2 * d → ((∀ᶠ w in cofinite, (π.map fun f => (f.α w).prod).prod = 1) ↔
    ∀ σ : H.toSubgroup, (R.rep σ).det = algebraMap ℚ_[p] _
      ((cyclotomicCharacter (AlgebraicClosure K) p (AlgEquiv.toRingEquiv σ.1) : ℤ_[p]) : ℚ_[p]) ^ d)

variable (K p) in
structure ReciprocityStep : Prop where
  dense : ∀ P : AnabelianReciprocityLaw.Place K → Prop, (∀ᶠ v in cofinite, P v) →
    Dense {σ : AnabelianReciprocityLaw.GaloisGroup K | ∃ v, P v ∧ AnabelianReciprocityLaw.IsFrobenius v σ}
  cyclotomic : ∀ᶠ v : AnabelianReciprocityLaw.Place K in cofinite, ∀ σ, AnabelianReciprocityLaw.IsFrobenius v σ →
    (cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p]) = v.asIdeal.absNorm
  galois : ∀ (ι : PadicAlgCl p ≃+* ℂ) (H : OpenSubgroup (galoisGroup K)) π, ∃ R : OpenRep p H,
    Corresponds ι R π ∧ IsWeilGerm R.character ∧ (2 ≤ π.length → R.IsReducible)
  automorphic : ∀ (ι : PadicAlgCl p ≃+* ℂ) (H : OpenSubgroup (galoisGroup K)) (R : OpenRep p H),
    IsWeilGerm R.character → ∃ π, Corresponds ι R π

variable (K p) in
structure GermStep : Prop where
  congr : ∀ s t : galoisGroup K → PadicAlgCl p, s =ᶠ[𝓝 1] t → IsWeilGerm s → IsWeilGerm t
  conj : ∀ (t : galoisGroup K → PadicAlgCl p) γ, IsWeilGerm t → IsWeilGerm fun σ => t (γ⁻¹ * σ * γ)
  sum : ∀ (I : Type) [Fintype I] (H : I → OpenSubgroup (galoisGroup K)) (R : ∀ i, OpenRep p (H i)),
    IsWeilGerm (fun σ => ∑ i, (R i).character σ) ↔ ∀ i, IsWeilGerm (R i).character
  abelian : ∀ (L : Type) [Field L] [NumberField L] (e : AlgebraicClosure L ≃+* AlgebraicClosure K)
    (f : AnabelianReciprocityLaw.GaloisGroup L →ₜ* AnabelianReciprocityLaw.GaloisGroup K) (n : ℕ) (r : AbelianCuspForms.Rep L p n)
    (t : galoisGroup K → PadicAlgCl p), (∀ σ x, f σ (e x) = e (σ x)) →
    (∀ᶠ σ in 𝓝 1, t (f σ) = (r σ).val.trace) → (IsWeilGerm t ↔ AnabelianReciprocityLaw.Galois.IsAbelianRep r)

variable (K p g) in
def WeilLayerStep : Prop :=
  ∀ Φ : GaloisAction K p g, Φ.HasWeilLayers ↔
    ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel → HasWeilGerm Φ (homologyTrace p N)

variable (K p g) in
def CurveStep : Prop :=
  ∀ Y : AnabelianReciprocityLaw.Extension K, Y.HasType g 0 → Y.IsCurve → (∃ Φ : GaloisAction K p g, Φ.IsQuotient Y) ∧
    ∀ Φ : GaloisAction K p g, Φ.IsQuotient Y → Φ.HasWeilLayers ∧
      ∀ (ρ : FullRepresentation p g (galoisGroup K)) (X : Level p g 1 (galoisGroup K))
        (f : Φ.Surjection X), ρ.IsCyclotomic → HasIntegerTraces ρ X (f.family p)

end MainClauses.AnabelianReciprocity.Tower.Forms

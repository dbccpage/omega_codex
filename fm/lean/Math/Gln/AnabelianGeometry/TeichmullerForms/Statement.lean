import Gln.AnabelianGeometry.TeichmullerForms.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms
open scoped ENNReal

structure Decomposition (g : ℕ) (P : ProfiniteGrp.{0}) (k : ℕ) : Prop where
  bounded_iff : ∀ Λ : Functional g P k, Λ.IsBounded ↔ Λ ∈ ⨆ C, summand P k C
  finiteHeight_iff : ∀ Λ : Functional g P k, Λ.HasFiniteHeight ↔ Λ.IsBounded
  direct : iSupIndep fun C : CurveClass g => summand P k C
  occurs : ∀ C : CurveClass g, summand P k C ≠ ⊥
  disjoint : ∀ (C C' : CurveClass g) (T : summand P k C →ₗ[Qbar] summand P k C'), C ≠ C' →
    (∀ α σ (Λ Λ' : summand P k C), Λ.1.TranslatesTo α σ Λ'.1 → (T Λ).1.TranslatesTo α σ (T Λ').1) → T = 0
  sameLine : ∀ (X Y : MarkedCurve g P) q q', X.Isomorphic Y → evaluation k Y q' ∈ Qbar ∙ evaluation k X q
  moves : ∀ (X : MarkedCurve g P) q α σ, ∃ Y e q', X.Induces Y e α σ ∧
    (evaluation k X q).TranslatesTo α σ (evaluation k Y q')
  independent : ∀ (n : ℕ) (X : Fin n → MarkedCurve g P) (q : ∀ i, (X i).Frame),
    (∀ i j, (X i).Isomorphic (X j) → i = j) → LinearIndependent Qbar fun i => evaluation k (X i) (q i)
  transitive : ∀ (X Y : MarkedCurve g P) (e : X.F ≃+* Y.F), ∃ α σ, ∀ e', X.Induces Y e' α σ ↔ e' = e
  line : ∀ (K : Type) [Field K] [NumberField K] [Algebra K Qbar] (Φ : OuterAction P K), Φ.IsCurve g →
    ∃ Λ : Functional g P k, Λ ≠ 0 ∧ Φ.forms g k = Set.range fun c : K => algebraMap K Qbar c • Λ
  zero : ∀ (K : Type) [Field K] [NumberField K] [Algebra K Qbar] (Φ : OuterAction P K), ¬ Φ.IsCurve g →
    Φ.forms g k = {0}
  cuspForm : ∀ f ∈ cuspForms g P k, IsCuspForm k f ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]), supNorm ι f < ∞
  translate : ∀ α σ (f : cuspForms g P k), ∃! f' : cuspForms g P k, IsTranslate α σ f.1 f'.1

def SpectralDecomposition : Prop :=
  ∀ g p : ℕ, 2 ≤ g → p.Prime → Nonempty (Curve g) ∧ (∃ P, IsProSurfaceGroup p g P) ∧
    ∀ P, IsProSurfaceGroup p g P → ∀ᶠ k in Filter.atTop, Decomposition g P k

end MainClauses.AnabelianReciprocity.Forms

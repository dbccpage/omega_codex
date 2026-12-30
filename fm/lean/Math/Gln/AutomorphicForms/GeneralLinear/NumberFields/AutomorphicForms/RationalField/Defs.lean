import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.UnconditionalSteps

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements
open SteinbergForms.Statement (IsIrreducibleCover)

section
variable {k : Type} [Field k] [NumberField k] (K : Type) [Field K] [NumberField K] [Algebra k K]
def jac (D : ℤ) (v : Pl k) : ℤ := jacobiSym (Ideal.absNorm v.asIdeal) D.natAbs
variable (k) in
def Law (D : ℤ) : Prop := Module.finrank k K = 2 ∧ ∀ w : Pl K, jac D (w.under (𝓞 k)) ≠ 0 →
  w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ (w.asIdeal.inertiaDeg (𝓞 k) = 1 ↔ jac D (w.under (𝓞 k)) = 1)
variable {K} in
def Lift (α : Sys k) (β : Sys K) : Prop := ∀ᶠ w : Pl K in cofinite, w.asIdeal.inertiaDeg (𝓞 k) = 1 → β w = α (w.under (𝓞 k))
end
def Prim (m ℓ : ℕ) : Prop := ∃ (r : ℕ) (g : (ZMod r)ˣ), r.Prime ∧ r ≡ 1 [MOD m] ∧ (g : ZMod r) = ℓ ∧ ∀ x, x ∈ Subgroup.zpowers g
def Pieces (γ : Sys ℚ) : Prop := ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (β : Sys F) (q : ℕ) (H : Subgroup (ZMod q)ˣ),
  IsIrreducibleCover β ∧ Lift γ β ∧ q ≠ 0 ∧ (∀ p ∈ P, ∃ x ∈ H, (x : ZMod q) = p) ∧
    ∀ w : Pl F, (∃ x ∈ H, (x : ZMod q) = Ideal.absNorm (w.under (𝓞 ℚ)).asIdeal) → w.asIdeal.inertiaDeg (𝓞 ℚ) = 1

def St_law : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (D : ℤ) (x : K), D % 8 = 1 → Module.finrank k K = 2 →
  x ^ 2 = D → x ∉ Set.range (algebraMap k K) → Law k K D
def St_eta : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (D : ℤ) (u : Pl k), D % 2 = 1 → Law k K D → jac D u = 1 → Eta K u
def St_dual : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F), Splits F (w.under (𝓞 ℚ)) → RamanujanBound.Change.SelfDual (RamanujanBound.Change.localAdditiveCharacter₂ 1 w)
def JacquetLanglandsAtOfDual : Prop := St_dual → ∀ (F : Type) [Field F] [NumberField F], JacquetLanglandsSteinberg.Biquadratic F → ∀ m ≥ 3, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → Prim m ℓ →
  (∀ v : Pl ℚ, (ℓ : 𝓞 ℚ) ∈ v.asIdeal → Splits F v) → ∀ α : Pl F → Fin m → ℂ, JacquetLanglandsSteinberg.Test m ℓ α → IsIrreducibleCover (sysOf α)
def St_patchQ : Prop := ∀ m ≥ 3, ∀ (α : Pl ℚ → Fin m → ℂ) (φ : G ℚ m → ℂ), Arcs.InClass α φ → φ ≠ 0 → (∀ z g, φ (blockScalarDiagonal m z * g) = φ g) →
  Pieces (sysOf α) → IsIrreducibleCover (sysOf α)
structure St_cover (K : Type) [Field K] [NumberField K] : Prop where
  twist : ∀ (β : Sys K) (s : ℂ), s.re = 0 → IsIrreducibleCover (fun v => (β v).map (Arcs.placeNormNegPow v s * ·)) → IsIrreducibleCover β
  res : ∀ γ : Sys ℚ, IsIrreducibleCover γ → IsIrreducibleCover (res K γ)
  norm : ∀ β : Sys K, IsIrreducibleCover β → (∀ᶠ v in cofinite, β v ≠ 0) → HasMeanInnerProduct (tr β) (tr β) 1
  rep : ∀ β : Sys K, IsIrreducibleCover β → ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L → LanglandsGroupTheory.Represents Θ β
def Pairs : Prop := ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  (∀ (K : Type) [Field K] [NumberField K] (α β : Sys K), LanglandsGroupTheory.Represents Θ α → LanglandsGroupTheory.Represents Θ β → ∃ n : ℕ, HasMeanInnerProduct (tr α) (tr β) n) ∧
  (∀ (K : Type) [Field K] [NumberField K] (γ : Sys ℚ) (β : Sys K) (c : ℂ), Tm γ → Tm β → HasMeanInnerProduct (tr γ) (tr (inductionToRat β)) c → HasMeanInnerProduct (tr (res K γ)) (tr β) c) ∧
  ∀ S (c γ δ : Sys ℚ), IsUnimodularCuspidalOff S c → LanglandsGroupTheory.Represents Θ γ → IsWeaklyAutomorphic δ → γ =ᶠ[cofinite] c + δ → LanglandsGroupTheory.Represents Θ c
def St_pairs : Prop := AutomorphyOverRat → Pairs
def St_indLaw : Prop := ∀ (F : Type) [Field F] [NumberField F] [Algebra GaussianRationalField F] (D : ℤ) (α : Sys GaussianRationalField) (β : Sys F), D ≠ 0 → Law GaussianRationalField F D → Lift α β →
  ∀ᶠ p : Pl ℚ in cofinite, (jac D p = 1 ∧ inductionToRat β p = 2 • inductionToRat α p) ∨ (jac D p = -1 ∧ tr (inductionToRat β) p = 0)
def St_indTest : Prop := AutomorphyOverRat → Pairs → St_rank → St_indLaw → (∀ (K : Type) [Field K] [NumberField K], St_cover K) → ∀ (α : Sys GaussianRationalField) (m : ℕ) (d : ℕ → ℕ), Tm α → 0 < m → d.Injective →
  (∀ i, (d i).Prime ∧ d i % 8 = 7) → (∀ D : ℤ, (∃ i, D = -d i) ∨ D = d 0 * d 1 → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra GaussianRationalField F) (β : Sys F),
    Law GaussianRationalField F D ∧ IsIrreducibleCover β ∧ (∀ w, (β w).card = m) ∧ Lift α β) → ∃ Y : RealIsobaricSum ℚ, Local.Has Y (inductionToRat α) ∧ ∀ i, m ≤ (Y.f i).n

end GeneralLinearForms.NoTransfers

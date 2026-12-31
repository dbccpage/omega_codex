import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement

noncomputable section

namespace PadicSections.G

open B

def TowerBaseChangeClosedFields : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → l ≠ p → UltralimitFunctionField.PicAll →
  ∀ (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab] [Algebra Lb Ab]
    [Field A'] [Algebra ka A'], CharP ka p → IsAlgClosed ka → IsAlgClosed A' →
  ∀ Sb : Fin n → HPlace ka Lb, HR.IsHyperbolicCurveData ka Lb Ab g Sb →
  ∃ (L' A'' : Type) (_ : Field L') (_ : Field A'') (_ : Algebra A' L') (_ : Algebra L' A'')
    (S' : Fin n → HPlace A' L'), HR.IsHyperbolicCurveData A' L' A'' g S' ∧
  ∃ jL : Lb →+* L',
    (∀ c : ka, jL (algebraMap ka Lb c) = algebraMap A' L' (algebraMap ka A' c)) ∧
    IntermediateField.adjoin A' (Set.range jL) = ⊤ ∧
    (∀ i, (S' i).1.comap jL = (Sb i).1) ∧
  ∃ j : twT ka Lb Ab l (Set.range Sb) →+* twT A' L' A'' l (Set.range S'),
    (∀ x : Lb, j (algebraMap Lb _ x) = algebraMap L' _ (jL x)) ∧
  ∃ res : towerGaloisGroup₂ A' L' A'' l (Set.range S') ≃ₜ* towerGaloisGroup₂ ka Lb Ab l (Set.range Sb),
    (∀ σ a, j (res σ a) = σ (j a)) ∧
    (∀ i (W' : towerPlace A' L' A'' l (Set.range S')), twOverSet A' L' {S' i} _ W'.1 →
      ∃ W : towerPlace ka Lb Ab l (Set.range Sb), twOverSet ka Lb {Sb i} _ W.1 ∧
        (twStab W').map res.toMulEquiv.toMonoidHom = twStab W) ∧
    ∀ (θ : Lb ≃+* Lb) (γ : A' ≃+* A'),
      (∀ c : ka, ∃ c' : ka, θ (algebraMap ka Lb c) = algebraMap ka Lb c' ∧
        γ (algebraMap ka A' c) = algebraMap ka A' c') →
      (∀ c' : ka, ∃ c : ka, θ (algebraMap ka Lb c) = algebraMap ka Lb c') →
      (∀ i, (Sb i).1.comap θ.toRingHom = (Sb i).1) →
      ∃ θ' : L' ≃+* L', (∀ a, θ' (algebraMap A' L' a) = algebraMap A' L' (γ a)) ∧
        (∀ x, θ' (jL x) = jL (θ x)) ∧
        (∀ θ'' : L' ≃+* L', (∀ a, θ'' (algebraMap A' L' a) = algebraMap A' L' (γ a)) →
          (∀ x, θ'' (jL x) = jL (θ x)) → θ'' = θ') ∧
        ∀ ψ : twT A' L' A'' l (Set.range S') ≃+* twT A' L' A'' l (Set.range S'),
          (∀ y : L', ψ (algebraMap L' _ y) = algebraMap L' _ (θ' y)) →
          ∀ a, ∃ b, ψ (j a) = j b

end PadicSections.G

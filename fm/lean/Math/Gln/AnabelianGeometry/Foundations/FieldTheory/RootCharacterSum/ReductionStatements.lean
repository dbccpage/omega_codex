import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.Defs

noncomputable section

namespace PadicSections
namespace G

def Rc2RedA : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : HE.RatFuncZModGaloisGroup p) (W : ValuationSubring (HE.RatFuncZModClosure p)) (N : ℕ), HE.Fr p x W N →
  ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, W.valuation (HE.cX p - c) < 1 →
  ∀ A Bb : Polynomial (Polynomial (HE.RatFuncZModClosure p)),
    (∀ k i, (A.coeff k).coeff i ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    (∀ k i, (Bb.coeff k).coeff i ∈ HE.kSet (K := RatFunc (ZMod p)) p) → A.Monic →
    (A.map (Polynomial.evalRingHom (HE.cX p))).Separable →
    (A.map (Polynomial.evalRingHom c)).Separable →
    (∀ r, (A.map (Polynomial.evalRingHom c)).eval r = 0 →
      (Bb.map (Polynomial.evalRingHom c)).eval r ≠ 0) →
    (∀ k, x ((A.map (Polynomial.evalRingHom (HE.cX p))).coeff k) =
      (A.map (Polynomial.evalRingHom (HE.cX p))).coeff k) →
    ∃ res : HE.RatFuncZModClosure p → HE.RatFuncZModClosure p,
      Set.BijOn res {α | (A.map (Polynomial.evalRingHom (HE.cX p))).eval α = 0 ∧ x α = α}
        {r | r ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧ r ^ (p ^ N) = r ∧
          (A.map (Polynomial.evalRingHom c)).eval r = 0} ∧
      ∀ α, (A.map (Polynomial.evalRingHom (HE.cX p))).eval α = 0 → x α = α →
      ∀ q, 1 ≤ q → q ∣ p ^ N - 1 → ∀ w : HE.RatFuncZModClosure p,
        w ^ q = (Bb.map (Polynomial.evalRingHom (HE.cX p))).eval α → (x w / w) ^ q = 1 →
        x w / w = ((Bb.map (Polynomial.evalRingHom c)).eval (res α)) ^ ((p ^ N - 1) / q)

def Rc2E1Units : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → ∀ (K : Type) [Field K] (D : HE.Datum K),
    (p : D.Om) = 0 → ∀ e1 : D.Om → HE.RatFuncZModClosure p, HE.IsConstantFieldEmbedding p D e1 → ∀ b : ℕ, ∀ ζ : HE.RatFuncZModClosure p,
      ζ ^ (HE.Qb l D b - 1) = 1 → ∃ r : (HE.rootsField D.Om l b)ˣ,
        e1 ((r : HE.rootsField D.Om l b) : D.Om) = ζ

end G
end PadicSections

end

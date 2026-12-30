import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDefs

namespace PadicSections
namespace MagnusFiltration

open Matrix

def RankThreeAdaptedLetters : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 4 ≤ g) (e : Fin 3 → (SL g → ℤ_[p])),
    LinearIndependent (ZMod p) (fun k i => PadicInt.toZMod (e k i)) →
    ∃ κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]), S2Adapted p g (by omega) κ ∧
      ∀ k, κ (e k) = Pi.single (rankThreeLetter g (by omega) k) 1

def RankThreeLinearData : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 3 ≤ g) (w : ℕ),
    Function.Injective (rankThreeLetter g hg) ∧
    (∀ f ∈ rankThreeSymbolSubgroup g (by omega), ∀ d, wordLengthPart d f ∈ rankThreeSymbolSubgroup g (by omega)) ∧
    (∀ f ∈ rankThreeSymbolSubgroup g (by omega), ∀ n, wordWeightPart (fun _ : SL g => w) n f ∈ rankThreeSymbolSubgroup g (by omega)) ∧
    (∀ f : IntWordComb (SL g), (p : ℤ) • f ∈ rankThreeSymbolSubgroup g (by omega) → f ∈ rankThreeSymbolSubgroup g (by omega)) ∧
    (∀ e c, Finsupp.single [e] c ∈ rankThreeSymbolSubgroup g (by omega)) ∧
    (∀ f ∈ rankThreeSymbolSubgroup g (by omega), f [] = 0) ∧
    (∀ u : Fin 3 → ZMod p, u ≠ 0 → ∀ f : ModPWordComb p (SL g), M3Homog 1 f →
      wordBracket (rankThreeLetter g hg) u f = 0 → ∃ t : ZMod p, f = t • letterSpanElement (rankThreeLetter g hg) u) ∧
    (∀ u : Fin 3 → ZMod p, u ≠ 0 → ∀ d, 2 ≤ d → ∀ f ∈ rankThreeSymbolSubgroup g (by omega), M3Homog d f →
      wordBracket (rankThreeLetter g hg) u (wordCombModP p f) = 0 → wordCombModP p f = 0) ∧
    (∀ d, 2 ≤ d → ∀ h : ModPWordComb p (SL g), M3Homog d h →
      (∀ k : Fin 3, ∃ f : ModPWordComb p (SL g), h = wordBracket (rankThreeLetter g hg) (Pi.single k 1) f) → h = 0) ∧
    (∀ d, 2 ≤ d → ∀ θ : (Fin 3 → ZMod p) →ₗ[ZMod p] ModPWordComb p (SL g),
      (∀ u, ∃ f ∈ rankThreeSymbolSubgroup g (by omega), M3Homog (d - 1) f ∧ θ u = wordBracket (rankThreeLetter g hg) u (wordCombModP p f)) →
      θ (Pi.single 0 1) = 0 →
      (d = 2 → ∃ c : ZMod p, ∀ u, θ u = c • wordBracket (rankThreeLetter g hg) u
        (letterSpanElement (rankThreeLetter g hg) (Pi.single 0 (1 : ZMod p)))) ∧
      (3 ≤ d → θ = 0))

def RankThreeNormalForms : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 3 ≤ g) (N w : ℕ)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])), S2Adapted p g (by omega) κ →
    (∀ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal (by omega) l) →
      RingQuot.mkRingHom (fun a b : FreeAlgebra ℤ (SL g) => a = adaptedSymplecticElement p N g (by omega) κ ∧ b = 0)
        (wordCombToFreeAlgebra s) = 0 → s = 0) ∧
    (∀ f : IntWordComb (SL g), (∀ l ∈ (wordNormalFormHom p N g (by omega) κ f).support, SNormal (by omega) l) ∧
      RingQuot.mkRingHom (fun a b : FreeAlgebra ℤ (SL g) => a = adaptedSymplecticElement p N g (by omega) κ ∧ b = 0)
        (wordCombToFreeAlgebra (wordNormalFormHom p N g (by omega) κ f)) =
      RingQuot.mkRingHom (fun a b : FreeAlgebra ℤ (SL g) => a = adaptedSymplecticElement p N g (by omega) κ ∧ b = 0)
        (wordCombToFreeAlgebra f)) ∧
    (∀ d f, M3Homog d f → M3Homog d (wordNormalFormHom p N g (by omega) κ f)) ∧
    (∀ n, ∀ f ∈ WordWeightFiltration p (fun _ : SL g => w) n, wordNormalFormHom p N g (by omega) κ f ∈ WordWeightFiltration p (fun _ => w) n) ∧
    (∀ f f' : IntWordComb (SL g), s3mulN p N g (by omega) κ f f' =
      wordNormalFormHom p N g (by omega) κ (Finsupp.sum f fun l c => Finsupp.sum f' fun l' c' =>
        Finsupp.single (l ++ l') (c * c'))) ∧
    (∀ (k : Fin 3) a,
      s3mulN p N g (by omega) κ (Finsupp.single [rankThreeLetter g hg k] 1) (Finsupp.single [a] 1) =
        Finsupp.single [rankThreeLetter g hg k, a] 1 ∧
      s3mulN p N g (by omega) κ (Finsupp.single [a] 1) (Finsupp.single [rankThreeLetter g hg k] 1) =
        Finsupp.single [a, rankThreeLetter g hg k] 1) ∧
    (∀ M a, normalFormDerivation p N g (by omega) κ M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a)) ∧
    (∀ M M' f, normalFormDerivation p N g (by omega) κ (M + M') f =
      normalFormDerivation p N g (by omega) κ M f + normalFormDerivation p N g (by omega) κ M' f) ∧
    (∀ (c : ℤ) M f, normalFormDerivation p N g (by omega) κ (c • M) f = c • normalFormDerivation p N g (by omega) κ M f) ∧
    (∀ m m', ∀ f ∈ WordWeightFiltration p (fun _ : SL g => w) m, ∀ f' ∈ WordWeightFiltration p (fun _ : SL g => w) m',
      s3mulN p N g (by omega) κ f f' ∈ WordWeightFiltration p (fun _ : SL g => w) (m + m')) ∧
    (∀ M n, ∀ f ∈ WordWeightFiltration p (fun _ : SL g => w) n,
      normalFormDerivation p N g (by omega) κ M f ∈ WordWeightFiltration p (fun _ : SL g => w) n) ∧
    (∀ M d f, M3Homog d f → M3Homog d (normalFormDerivation p N g (by omega) κ M f))

def AdaptedNormalWords : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 3 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])), S2Adapted p g (by omega) κ →
    ∀ (w n N : ℕ), 1 ≤ w → n ≤ N →
    (∀ q : SurfaceWordRing p g w n, ∃ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal (by omega) l) ∧
      SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s)) = q) ∧
    ∀ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal (by omega) l) →
      (SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s)) = 0 ↔ s ∈ WordWeightFiltration p (fun _ : SL g => w) n)

end MagnusFiltration
end PadicSections

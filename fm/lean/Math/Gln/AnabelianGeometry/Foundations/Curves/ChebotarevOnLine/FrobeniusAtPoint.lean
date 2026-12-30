import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevOnLine.FiniteOrbits
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.ConjugateProductFixed
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.FinitelyManyBadPoints

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusAtPoint

open Polynomial HE LineArithmeticStep ConstantResidueUnique ChebotarevFiniteFieldSplit ChebotarevPoints SeparableGeneratorBezout

variable (p : ℕ) [Fact p.Prime]

theorem pt {n : ℕ} (dd : Fin n → SeparablePolynomialData p) (N : Subgroup (RatFuncZModGaloisGroup p))
    (hdN : ∀ c : RatFuncZModGaloisGroup p, (∀ i, ∀ ρ ∈ (dd i).R, c ρ = ρ) → c ∈ N)
    (Si : Set (ValuationSubring (RatFunc (ZMod p))))
    (L : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) (σ : RatFuncZModGaloisGroup p)
    (hRL : ∀ i, ∀ ρ ∈ (dd i).R, ρ ∈ L) (hfix : ∀ i, ∀ ρ ∈ (dd i).R, σ ρ = ρ)
    {l f s b : ℕ} (hf : 1 ≤ f) (hlb : l ^ b ≠ 0) (hb : l ^ b ∣ p ^ f - 1)
    {ω : RatFuncZModClosure p} (hω : Orb p (f * s) ω) (hωL : ω ∈ L) (hσω : σ ω = ω)
    {w₀ : RatFuncZModClosure p} (hw₀ : w₀ ∈ kF p) {w₁ : Option (RatFuncZModClosure p)} (hw₁ : ∀ w ∈ w₁, w ∈ kF p)
    {y ζ : RatFuncZModClosure p} (hyL : y ∈ L) (hy : y ^ (l ^ b) = FrobeniusConjugateProduct (p ^ f) s w₀ w₁ (cX p))
    (hζ : ζ ∈ kF p) (hσy : σ y = ζ * y)
    {a : RatFuncZModClosure p} (ha : a ∈ ChebSet p L σ) (hD : ∀ i, aeval a (dd i).D ≠ 0)
    (hSi : ∀ k, ∀ W : ValuationSubring (RatFuncZModClosure p), W.valuation (cX p - a ^ (p ^ k)) < 1 →
      W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) ∉ Si)
    (hav0 : ∀ j, a ^ (p ^ j) ≠ w₀) (hav1 : ∀ w ∈ w₁, ∀ j, a ^ (p ^ j) ≠ w)
    (hph0 : ∀ j, w₀ ^ (p ^ j) ≠ a) (hph1 : ∀ w ∈ w₁, ∀ j, w ^ (p ^ j) ≠ a) :
    ∃ d : ℕ, Orb (p ^ f) d a ∧ s ∣ d ∧ Avoid (p ^ f) d a w₀ w₁ ∧
      FrobeniusConjugateProduct (p ^ f) s w₀ w₁ a ^ (((p ^ f) ^ d - 1) / l ^ b) = ζ ∧
      SplitOff p N Si (p ^ f) d a ∧
      ∀ z ∈ L, z ∈ kF p → σ z = z ^ ((p ^ f) ^ d) := by
  obtain ⟨m, hO, W, hα, hW⟩ := ha
  have hak : a ∈ kF p := (FrobeniusPeriodicSubfield.mem_sub (F := RatFuncZModClosure p) p).mpr ⟨m, hO.1, hO.2.1⟩
  have hfr : ∀ z ∈ L, z ∈ kF p → σ z = z ^ (p ^ m) := fun z hzL hzk =>
    KummerValuationApprox.frob_const p W σ m L hW hzL hzk
  have hωk : ω ∈ kF p := (FrobeniusPeriodicSubfield.mem_sub (F := RatFuncZModClosure p) p).mpr ⟨f * s, hω.1, hω.2.1⟩
  have hfsm : f * s ∣ m := FrobeniusOrbitFinite.dvd_of_orb p hω (by rw [← hfr ω hωL hωk, hσω])
  have hfm : f ∣ m := dvd_trans (dvd_mul_right f s) hfsm
  have hq : (p ^ f) ^ (m / f) = p ^ m := by rw [← pow_mul, Nat.mul_div_cancel' hfm]
  have hpow : ∀ i, a ^ ((p ^ f) ^ i) = a ^ (p ^ (f * i)) := fun i => by rw [pow_mul]
  refine ⟨m / f, FrobeniusOrbitFinite.orb_div p hO hf hfm, Nat.dvd_div_of_mul_dvd hfsm, ?_, ?_, ?_, ?_⟩
  · intro i _
    refine ⟨by rw [hpow]; exact hav0 _, fun w hw => by rw [hpow]; exact hav1 w hw _⟩
  · have hqq : ∀ j, w₀ ^ ((p ^ f) ^ j) = w₀ ^ (p ^ (f * j)) := fun j => by rw [pow_mul]
    have h1 : ∀ j < s, ∀ w ∈ w₁, w ^ ((p ^ f) ^ j) ≠ a := fun j _ w hw => by
      rw [← pow_mul]; exact hph1 w hw _
    have h0 : ∀ j < s, w₀ ^ ((p ^ f) ^ j) ≠ a := fun j _ => by rw [hqq]; exact hph0 _
    obtain ⟨hcl, hPk⟩ := ConjugateProductFixed.valuation_conjugateProduct_sub_lt_one p W hak hα (p ^ f) s hw₀ hw₁ h1
    have hP0 := ConjugateProductFixed.conjugateProduct_ne_zero p (p ^ f) s w₀ a w₁ h0 h1
    have hdiv : l ^ b ∣ p ^ m - 1 := by
      rw [← hq]
      refine dvd_trans hb ?_
      simpa using Nat.sub_dvd_pow_sub_pow (p ^ f) 1 (m / f)
    have hm1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have := KummerValuationApprox.kummer_val p W hak hα σ L hW hlb hyL hy hPk hP0 hcl hζ hσy hdiv hm1
    rw [hq]; exact this
  · exact ExceptionalPlacesFinite₂.splitOff_of p dd N hdN Si hak (fun i => ⟨hD i,
      KummerValuationApprox.roots_in p W hak hα σ hO L hW (dd i).F (dd i).monic (dd i).R (dd i).split
        (hRL i) (hfix i)⟩) hSi f (m / f)
  · intro z hzL hzk; rw [hq]; exact hfr z hzL hzk

end FrobeniusAtPoint
end G
end PadicSections

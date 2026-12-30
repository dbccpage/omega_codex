import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusElement
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isFrobeniusOverPlace_chosenFrobenius {p : ℕ} (hp : p.Prime) [Finite ka] [CharP ka p] (hK : B.IsFunField ka K)
    (x : B.HPlace ka K) : IsFrobeniusOverPlace x (frX x) := by
  obtain ⟨w, -, hb, g, hg⟩ := frobenius_element_exists p hp ka K hK x.1 x.2.2
  exact Classical.epsilon_spec (p := IsFrobeniusOverPlace x) ⟨g, w, hb, hg⟩

theorem pow_pow_mul_eq_self_of_pow_pow_eq_self₉ {R : Type} [Monoid R] {p n : ℕ} {c : R} (h : c ^ (p ^ n) = c) :
    ∀ k : ℕ, c ^ (p ^ (n * k)) = c
  | 0 => by simp
  | k + 1 => by rw [Nat.mul_succ, pow_add, pow_mul, pow_pow_mul_eq_self_of_pow_pow_eq_self₉ h k, h]

theorem mem_valuationSubring_of_pow_prime_pow_eq_self {p : ℕ} (hp : p.Prime) {F : Type} [Field F] (w : ValuationSubring F)
    {c : F} {n : ℕ} (hn : 1 ≤ n) (hc : c ^ (p ^ n) = c) : c ∈ w := by
  by_contra hcw
  rw [← w.valuation_le_one_iff, not_le] at hcw
  have h2 : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  have := lt_self_pow₀ hcw h2
  rw [← map_pow, hc] at this
  exact lt_irrefl _ this

theorem frobAt_apply_constant {p : ℕ} (hp : p.Prime) [CharP (HE.Cl K) p] (g : HE.GK K)
    (w : ValuationSubring (HE.Cl K)) (hg : HE.FrobAt g w) (c : HE.Cl K)
    (hc : c ∈ HE.kSet (K := K) p) :
    g c = c ^ Nat.card (IsLocalRing.ResidueField (HE.below w)) := by
  obtain ⟨n, hn, hcn⟩ := hc
  set Q := Nat.card (IsLocalRing.ResidueField (HE.below w))
  have hcw : c ∈ w := mem_valuationSubring_of_pow_prime_pow_eq_self hp w hn hcn
  have hv := hg.2 c hcw
  have hg1 : (g c) ^ (p ^ n) = g c := by rw [← map_pow, hcn]
  have hq1 : (c ^ Q) ^ (p ^ n) = c ^ Q := by rw [← pow_mul, mul_comm, pow_mul, hcn]
  set d := g c - c ^ Q
  have hd : d ^ (p ^ (n * n)) = d := by
    have : Fact p.Prime := ⟨hp⟩
    simp only [d]
    rw [sub_pow_char_pow, pow_pow_mul_eq_self_of_pow_pow_eq_self₉ hg1, pow_pow_mul_eq_self_of_pow_pow_eq_self₉ hq1]
  by_contra hne
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have h0 : 0 < w.valuation d := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hd0
  have h2 : 1 < p ^ (n * n) := Nat.one_lt_pow (by positivity) hp.one_lt
  have := pow_lt_self_of_lt_one₀ h0 hv h2
  rw [← map_pow, hd] at this
  exact lt_irrefl _ this

theorem card_residueField_eq_card_pow_deg₂ [Finite ka] (x : B.HPlace ka K)
    (hx : Nat.card (IsLocalRing.ResidueField x.1) ≠ 0) :
    Nat.card (IsLocalRing.ResidueField x.1) = Nat.card ka ^ x.deg := by
  letI := PlaceResidueAlgebra x
  have : Finite (IsLocalRing.ResidueField x.1) := Nat.finite_of_card_ne_zero hx
  have e := PlaceQuotientEquivResidue x
  have : Finite (x.ring ⧸ (x.max).comap x.ring.subtype) := Finite.of_equiv _ e.symm.toEquiv
  have : Module.Finite ka (x.ring ⧸ (x.max).comap x.ring.subtype) := Module.Finite.of_finite
  rw [← Nat.card_congr e.toEquiv]
  exact Module.natCard_eq_pow_finrank

theorem deg_eq_zero_of_isDivOf₃ (hK : B.IsFunField ka K) {a : K} (ha : a ≠ 0) {D : B.HDiv ka K}
    (hD : B.IsDivOf ka K a D) : D.deg = 0 := by
  have h1 := deg_nonpos_of_isDivOf hK ha hD
  have hD' : B.IsDivOf ka K a⁻¹ (-D) := fun V t ht => by
    rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]
  have h2 := deg_nonpos_of_isDivOf hK (inv_ne_zero ha) hD'
  have : (-D).deg = - D.deg := by
    unfold B.HDiv.deg
    rw [Finsupp.sum_neg_index (by simp)]
    simp [Finsupp.sum, neg_mul, Finset.sum_neg_distrib]
  omega

end FunctionFieldLFunctionRoots
end G
end PadicSections

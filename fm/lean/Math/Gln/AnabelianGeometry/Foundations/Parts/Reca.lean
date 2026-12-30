import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.Statement
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.UniformizerExistence

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def asTr (p : ℕ) (x : B.HPlace ka K) (φ : K) : IsLocalRing.ResidueField x.1 :=
  if h : φ ∈ x.1 then
    ∑ i ∈ Finset.range (Nat.log p (Nat.card (IsLocalRing.ResidueField x.1))),
      (IsLocalRing.residue x.1 ⟨φ, h⟩) ^ (p ^ i)
  else 0

def PartsDef1 : Prop := ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K] [CharP (HE.Cl K) p],
    B.IsFunField ka K →
  ∀ (φ : K) (y : HE.Cl K), y ^ p - y = algebraMap K (HE.Cl K) φ →
  ∀ (x : B.HPlace ka K), Og x φ 0 → ∀ g, IsFrobeniusOverPlace x g → ∀ n : ℕ, g y = y + n →
    (n : IsLocalRing.ResidueField x.1) = asTr p x φ

theorem asSh_iter {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (y c : R)
    (hy : y ^ p - y = c) (m : ℕ) : y ^ (p ^ m) = y + ∑ i ∈ Finset.range m, c ^ (p ^ i) := by
  have h1 : y ^ p = y + c := by rw [← hy]; ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, sum_pow_char, Finset.sum_range_succ', h1]
    simp only [← pow_mul, ← pow_succ, pow_zero, pow_one]
    ring

theorem asSh_holds : PartsDef1 := by
  intro p hp ka K _ _ _ _ _ _ hK φ y hy x hφ0 g hg n hn
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw, hFr⟩ := hg
  obtain ⟨t, ht⟩ := ExtensionUniformizerExists.ex hK.1 hK.2.1.choose_spec.1 hK.2.1.choose_spec.2 x
  have hφx : φ ∈ x.1 := by
    have := hφ0 t ht
    rw [zpow_zero] at this
    exact (x.1.valuation_le_one_iff φ).1 this
  have hbw : ∀ z : K, z ∈ x.1 → algebraMap K (HE.Cl K) z ∈ w := by
    intro z hz
    have : z ∈ HE.below w := by rw [hw]; exact hz
    exact this
  have hφw := hbw φ hφx
  have hyw : y ∈ w := by
    by_contra hyw
    rw [← w.valuation_le_one_iff, not_le] at hyw
    have h2 : w.valuation y < w.valuation (y ^ p) := by
      rw [map_pow]; exact lt_self_pow₀ hyw hp.one_lt
    have h3 : w.valuation (y ^ p - y) = w.valuation (y ^ p) := Valuation.map_sub_eq_of_lt_left _ h2
    rw [hy] at h3
    have h4 := (w.valuation_le_one_iff _).2 hφw
    rw [h3, map_pow] at h4
    exact absurd h4 (not_le.2 (one_lt_pow₀ hyw hp.ne_zero))
  have hNx : Nat.card (IsLocalRing.ResidueField (HE.below w)) =
      Nat.card (IsLocalRing.ResidueField x.1) := by rw [hw]
  have hN0 : Nat.card (IsLocalRing.ResidueField x.1) ≠ 0 := by
    intro h0
    have := hFr.2 0 w.zero_mem
    rw [hNx, h0, map_zero, pow_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hpow : Nat.card (IsLocalRing.ResidueField x.1) =
      p ^ Nat.log p (Nat.card (IsLocalRing.ResidueField x.1)) := by
    have := Fintype.ofFinite ka
    obtain ⟨f, -, hf⟩ := FiniteField.card ka p
    rw [card_residueField_eq_card_pow_deg₂ x hN0, Nat.card_eq_fintype_card, hf, ← pow_mul, Nat.log_pow hp.one_lt]
  have hv := hFr.2 y hyw
  rw [hNx, hpow, asSh_iter p y _ hy, hn] at hv
  set M := Nat.log p (Nat.card (IsLocalRing.ResidueField x.1)) with hM
  set zz : x.1 := (n : x.1) - ∑ i ∈ Finset.range M, (⟨φ, hφx⟩ : x.1) ^ (p ^ i) with hzz
  have hcoe : ((zz : x.1) : K) = (n : K) - ∑ i ∈ Finset.range M, φ ^ (p ^ i) := by
    simp [zz]
  have hvz : w.valuation (algebraMap K (HE.Cl K) (zz : K)) < 1 := by
    rw [hcoe]
    convert hv using 2
    simp only [map_sub, map_sum, map_pow, map_natCast]
    ring
  have hres : IsLocalRing.residue x.1 zz = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have h1 := congrArg (fun r : x.1 => w.valuation (algebraMap K (HE.Cl K) (r : K))) u.mul_inv
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at h1
    rw [hu] at h1
    have hle : w.valuation (algebraMap K (HE.Cl K) (((u⁻¹ : x.1ˣ) : x.1) : K)) ≤ 1 :=
      (w.valuation_le_one_iff _).2 (hbw _ ((u⁻¹ : x.1ˣ) : x.1).2)
    have h3 := lt_of_le_of_lt (mul_le_of_le_one_right' hle) hvz
    rw [h1] at h3
    exact lt_irrefl _ h3
  unfold asTr
  rw [dif_pos hφx]
  simp only [zz, map_sub, map_natCast, map_sum, map_pow] at hres
  exact sub_eq_zero.1 hres

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

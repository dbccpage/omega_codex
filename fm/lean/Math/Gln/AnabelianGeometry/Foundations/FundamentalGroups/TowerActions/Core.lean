import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits

namespace PadicSections
namespace G
namespace PBasisDerivation

open Finset

noncomputable section

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p] {F : Subfield Ω} {y : F}

theorem charP_subfield : CharP F p := CharP.subring Ω p F.toSubring

attribute [local instance] charP_subfield

theorem existsUnique_pBasis_expansion (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) (x : F) :
    ∃! c : Fin p → F, x = ∑ i, c i ^ p * y ^ (i : ℕ) := by
  obtain ⟨c, hc, hu⟩ := h.2 x x.2
  refine ⟨c, ?_, fun c' hc' => hu c' ?_⟩
  · apply Subtype.ext; rw [hc]; push_cast; rfl
  · rw [hc']; push_cast; rfl

def PBasisCoeff (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) (x : F) : Fin p → F := (existsUnique_pBasis_expansion h x).exists.choose

theorem pBasisCoeff_spec (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) (x : F) :
    x = ∑ i, PBasisCoeff h x i ^ p * y ^ (i : ℕ) := (existsUnique_pBasis_expansion h x).exists.choose_spec

theorem pBasisCoeff_eq (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) {x : F} {c : Fin p → F}
    (hc : x = ∑ i, c i ^ p * y ^ (i : ℕ)) : PBasisCoeff h x = c :=
  (existsUnique_pBasis_expansion h x).unique (pBasisCoeff_spec h x) hc

def PBasisDerivFun (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) (x : F) : F :=
  (∑ i : Fin p, ((i : ℕ) : F) * PBasisCoeff h x i ^ p * y ^ (i : ℕ)) * y⁻¹

theorem pBasisDerivFun_of (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) {x : F} {c : Fin p → F}
    (hc : x = ∑ i, c i ^ p * y ^ (i : ℕ)) :
    PBasisDerivFun h x = (∑ i : Fin p, ((i : ℕ) : F) * c i ^ p * y ^ (i : ℕ)) * y⁻¹ := by
  rw [PBasisDerivFun, pBasisCoeff_eq h hc]

theorem pBasisDerivFun_add (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) (x x' : F) :
    PBasisDerivFun h (x + x') = PBasisDerivFun h x + PBasisDerivFun h x' := by
  have e1 := pBasisCoeff_spec h x
  have e2 := pBasisCoeff_spec h x'
  have hs : x + x' = ∑ i, (PBasisCoeff h x i + PBasisCoeff h x' i) ^ p * y ^ (i : ℕ) := by
    conv_lhs => rw [e1, e2]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_pow_char]; ring
  rw [pBasisDerivFun_of h hs, PBasisDerivFun, PBasisDerivFun, ← add_mul, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_char]; ring

def PBasisDerivAddHom (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) : F →+ F := AddMonoidHom.mk' (PBasisDerivFun h) (pBasisDerivFun_add h)

theorem pBasisDerivAddHom_apply (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) (x : F) : PBasisDerivAddHom h x = PBasisDerivFun h x := rfl

theorem pBasisDerivFun_pow_mul_pow (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) (q : F) (e : ℕ) :
    PBasisDerivFun h (q ^ p * y ^ e) = (e : F) * q ^ p * y ^ e * y⁻¹ := by
  have hp0 : 0 < p := hp.out.pos
  set i0 : Fin p := ⟨e % p, Nat.mod_lt _ hp0⟩ with hi0
  have hq : q ^ p * y ^ e = (q * y ^ (e / p)) ^ p * y ^ (e % p) := by
    conv_lhs => rw [← Nat.div_add_mod e p]
    rw [pow_add, mul_pow, ← pow_mul, mul_comm (e / p) p]; ring
  have hs : q ^ p * y ^ e = ∑ i, (Pi.single i0 (q * y ^ (e / p)) : Fin p → F) i ^ p * y ^ (i : ℕ) := by
    rw [Finset.sum_eq_single i0]
    · rw [Pi.single_eq_same]; exact hq
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_pow hp0.ne', zero_mul]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [pBasisDerivFun_of h hs, Finset.sum_eq_single i0]
  · rw [Pi.single_eq_same]
    show ((e % p : ℕ) : F) * (q * y ^ (e / p)) ^ p * y ^ (e % p) * y⁻¹ = _
    rw [mul_assoc ((e % p : ℕ) : F), ← hq, CharP.cast_eq_mod F p e]; ring
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_pow hp0.ne', mul_zero, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem leibniz_sum_mul_sum (D : F →+ F) (m n : Fin p → F)
    (hmon : ∀ i k, D (m i * n k) = m i * D (n k) + n k * D (m i)) :
    D ((∑ i, m i) * (∑ k, n k)) = (∑ i, m i) * D (∑ k, n k) + (∑ k, n k) * D (∑ i, m i) := by
  rw [Finset.sum_mul_sum, map_sum, map_sum, map_sum]
  simp only [map_sum, hmon, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_comm

theorem leibniz_pBasisDerivAddHom_mul (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) (x x' : F) :
    PBasisDerivAddHom h (x * x') = x * PBasisDerivAddHom h x' + x' * PBasisDerivAddHom h x := by
  have e1 := pBasisCoeff_spec h x
  have e2 := pBasisCoeff_spec h x'
  have key := leibniz_sum_mul_sum (PBasisDerivAddHom h) (fun i : Fin p => PBasisCoeff h x i ^ p * y ^ (i : ℕ))
    (fun k : Fin p => PBasisCoeff h x' k ^ p * y ^ (k : ℕ)) (by
      intro i k
      simp only [pBasisDerivAddHom_apply]
      have hm : PBasisCoeff h x i ^ p * y ^ (i : ℕ) * (PBasisCoeff h x' k ^ p * y ^ (k : ℕ)) =
          (PBasisCoeff h x i * PBasisCoeff h x' k) ^ p * y ^ ((i : ℕ) + k) := by ring
      rw [hm, pBasisDerivFun_pow_mul_pow, pBasisDerivFun_pow_mul_pow, pBasisDerivFun_pow_mul_pow]; push_cast; ring)
  rw [← e1, ← e2] at key
  exact key

theorem pBasis_ne_zero (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) : y ≠ 0 := by
  intro hy
  have hp1 : 1 < p := hp.out.one_lt
  set i1 : Fin p := ⟨1, hp1⟩
  have r1 : y = ∑ i, (Pi.single i1 (1 : F) : Fin p → F) i ^ p * y ^ (i : ℕ) := by
    rw [Finset.sum_eq_single i1]
    · rw [Pi.single_eq_same, one_pow, one_mul]; show y = y ^ 1; rw [pow_one]
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_pow hp.out.pos.ne', zero_mul]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have r0 : y = ∑ i, (0 : Fin p → F) i ^ p * y ^ (i : ℕ) := by
    simp [zero_pow hp.out.pos.ne', hy]
  have := congrFun ((existsUnique_pBasis_expansion h y).unique r1 r0) i1
  rw [Pi.single_eq_same] at this
  exact one_ne_zero this

theorem pBasisDerivAddHom_self (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) : PBasisDerivAddHom h y = 1 := by
  rw [pBasisDerivAddHom_apply]
  have hm := pBasisDerivFun_pow_mul_pow h 1 1
  simp only [one_pow, one_mul, pow_one, Nat.cast_one] at hm
  rw [hm, mul_inv_cancel₀ (pBasis_ne_zero h)]

theorem pBasisDerivAddHom_eq_zero_iff (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) (x : F) :
    PBasisDerivAddHom h x = 0 ↔ ∃ z, z ^ p = x := by
  have hp0 : 0 < p := hp.out.pos
  constructor
  · intro hD
    rw [pBasisDerivAddHom_apply, PBasisDerivFun] at hD
    have hy := pBasis_ne_zero h
    have hS : ∑ i : Fin p, ((i : ℕ) : F) * PBasisCoeff h x i ^ p * y ^ (i : ℕ) = 0 := by
      rcases mul_eq_zero.1 hD with h1 | h1
      · exact h1
      · exact absurd (inv_eq_zero.1 h1) hy
    have hfr : ∀ n : ℕ, ((n : F)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
    have r1 : (0 : F) = ∑ i : Fin p, (((i : ℕ) : F) * PBasisCoeff h x i) ^ p * y ^ (i : ℕ) := by
      rw [← hS]; refine Finset.sum_congr rfl fun i _ => ?_; rw [mul_pow, hfr]
    have r0 : (0 : F) = ∑ i : Fin p, (0 : Fin p → F) i ^ p * y ^ (i : ℕ) := by
      simp [zero_pow hp0.ne']
    have hu := (existsUnique_pBasis_expansion h 0).unique r1 r0
    have hc : ∀ i : Fin p, (i : ℕ) ≠ 0 → PBasisCoeff h x i = 0 := by
      intro i hi
      have := congrFun hu i
      simp only [Pi.zero_apply] at this
      rcases mul_eq_zero.1 this with h2 | h2
      · exfalso; rw [CharP.cast_eq_zero_iff F p] at h2
        exact hi (Nat.eq_zero_of_dvd_of_lt h2 i.2)
      · exact h2
    refine ⟨PBasisCoeff h x ⟨0, hp0⟩, ?_⟩
    conv_rhs => rw [pBasisCoeff_spec h x]
    rw [Finset.sum_eq_single ⟨0, hp0⟩]
    · simp
    · intro b _ hb
      rw [hc b (fun h0 => hb (Fin.ext h0)), zero_pow hp0.ne', zero_mul]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · rintro ⟨z, rfl⟩
    rw [pBasisDerivAddHom_apply]
    have : z ^ p = z ^ p * y ^ 0 := by rw [pow_zero, mul_one]
    rw [this, pBasisDerivFun_pow_mul_pow]; simp

def PBasisDerivationInt (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) : Derivation ℤ F F :=
  Derivation.mk' (PBasisDerivAddHom h).toIntLinearMap (fun a b => by
    simp only [AddMonoidHom.coe_toIntLinearMap, smul_eq_mul]; exact leibniz_pBasisDerivAddHom_mul h a b)

theorem exists_derivation_of_pBasis (h : RamifiedWittVectors.IsPBasis₂ p F (y : Ω)) :
    ∃ D : Derivation ℤ F F, D y = 1 ∧ ∀ x, D x = 0 ↔ ∃ z, z ^ p = x :=
  ⟨PBasisDerivationInt h, pBasisDerivAddHom_self h, pBasisDerivAddHom_eq_zero_iff h⟩

end

end PBasisDerivation
end G
end PadicSections

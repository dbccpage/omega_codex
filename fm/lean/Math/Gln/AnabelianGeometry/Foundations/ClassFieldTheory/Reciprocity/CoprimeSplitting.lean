import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem eq_mul_of_pow_coprime_mul_eq_one {G : Type} [CommGroup G] (a b A B : ℤ) (h1 : a * A + b * B = 1)
    (x : G) (hx : x ^ (a * b) = 1) :
    x = x ^ (a * A) * x ^ (b * B) ∧ (x ^ (a * A)) ^ b = 1 ∧ (x ^ (b * B)) ^ a = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← zpow_add, h1, zpow_one]
  · rw [← zpow_mul, show a * A * b = (a * b) * A by ring, zpow_mul, hx, one_zpow]
  · rw [← zpow_mul, show b * B * a = (a * b) * B by ring, zpow_mul, hx, one_zpow]

theorem reciprocity_of_tame_of_unramified (hT : TameCharacterReciprocity) (hP : UnramifiedCharPowerReciprocity) : GaloisCharacterReciprocity := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK M et hop hin hord a D ha hD haM
  obtain ⟨n, hn0, hcase, hn⟩ := hord
  rcases hcase with hpn | hM
  · exact hT l p hp hlp ka K hK M et hop hin ⟨n, hn0, hpn, hn⟩ a D ha hD haM
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0.ne' p hp.ne_one
  have hcop : Nat.Coprime (p ^ e) m := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  have hbz := Nat.gcd_eq_gcd_ab (p ^ e) m
  rw [hcop.gcd_eq_one] at hbz
  set A := Nat.gcdA (p ^ e) m
  set B := Nat.gcdB (p ^ e) m
  have h1 : ((p ^ e : ℕ) : ℤ) * A + (m : ℤ) * B = 1 := by rw [← hbz]; simp
  have hx : ∀ g, et g ^ (((p ^ e : ℕ) : ℤ) * (m : ℤ)) = 1 := fun g => by
    rw [← Int.natCast_mul, zpow_natCast]; exact hn g
  let e1 : HE.GK K →* (PadicAlgCl l)ˣ := (zpowGroupHom (((p ^ e : ℕ) : ℤ) * A)).comp et
  let e2 : HE.GK K →* (PadicAlgCl l)ˣ := (zpowGroupHom ((m : ℤ) * B)).comp et
  have hke1 : et.ker ≤ e1.ker := fun g hg => by
    simp only [MonoidHom.mem_ker] at hg ⊢; simp [e1, hg]
  have hke2 : et.ker ≤ e2.ker := fun g hg => by
    simp only [MonoidHom.mem_ker] at hg ⊢; simp [e2, hg]
  have hT' := hT l p hp hlp ka K hK M e1 (Subgroup.isOpen_mono hke1 hop)
    (fun w hw hwM i hi => by simp [e1, hin w hw hwM i hi])
    ⟨m, Nat.pos_of_ne_zero (by rintro rfl; simp at hn0), hm, fun g => by
      have := (eq_mul_of_pow_coprime_mul_eq_one _ _ _ _ h1 (et g) (hx g)).2.1
      rw [← zpow_natCast]; simpa [e1] using this⟩ a D ha hD haM
  have hP' := hP l p hp hlp ka K hK M e2 hM (Subgroup.isOpen_mono hke2 hop)
    (fun w hw hwM i hi => by simp [e2, hin w hw hwM i hi])
    ⟨e, fun g => by
      have := (eq_mul_of_pow_coprime_mul_eq_one _ _ _ _ h1 (et g) (hx g)).2.2
      rw [← zpow_natCast]; simpa [e2] using this⟩ a D ha hD haM
  have hsp : ∀ g, et g = e1 g * e2 g := fun g =>
    (eq_mul_of_pow_coprime_mul_eq_one _ _ _ _ h1 (et g) (hx g)).1
  calc ∏ x ∈ D.support, et (frX x) ^ D x
      = ∏ x ∈ D.support, (e1 (frX x) ^ D x * e2 (frX x) ^ D x) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [hsp, mul_zpow]
    _ = 1 := by rw [Finset.prod_mul_distrib, hT', hP', one_mul]

end FunctionFieldLFunctionRoots
end G
end PadicSections

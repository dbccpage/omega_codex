import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.ConstantCriterion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.FrobeniusPowers

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem pow_pow_mul_eq_self₄ {F : Type} [Field F] {p d : ℕ} {x : F} (h : x ^ (p ^ d) = x) :
    ∀ r : ℕ, x ^ (p ^ (d * r)) = x
  | 0 => by simp
  | r + 1 => by
    rw [mul_add, mul_one, pow_add, pow_mul, pow_pow_mul_eq_self₄ h r, h]

theorem option_map_pow_pow_mul_eq_self {F : Type} [Field F] {n p d : ℕ} {a : Fin n → Option F}
    (h : ∀ i, Option.map (fun x => x ^ (p ^ d)) (a i) = a i) (r : ℕ) :
    ∀ i, Option.map (fun x => x ^ (p ^ (d * r))) (a i) = a i := by
  intro i
  have hi := h i
  cases hai : a i with
  | none => rfl
  | some y =>
    rw [hai] at hi
    simp only [Option.map_some, Option.some.injEq] at hi ⊢
    exact pow_pow_mul_eq_self₄ hi r

theorem cuspsAreConstants_of_frobeniusPowersConjugate (h5 : FrobeniusPowersConjugateInOut) (hI : ConjugationKeepsInertiaClasses) (h6 : NormedTuplesMatch) : CuspsAreConstants := by
  intro p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL hy D aU t i0 al hDP hR hLB hK hDeg
  have hp : p.Prime := hy.1
  have hl : l.Prime := hy.2.1
  have hpl : p ≠ l := hy.2.2.1
  have hn : 3 ≤ n := hy.2.2.2.1
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  obtain ⟨u, hu, d, hdu, hS'⟩ := h5 p l n ka K E π c S PL hy D aU t i0 al hDP hR hLB hK hDeg
  obtain ⟨d1, hd1, hN1, hrat1, alu, hMu, ph, hTu, hPu, e, hFu, hRu⟩ := hLB.1 u hu
  have hdd : d1 = d := Nat.pow_right_injective hp.two_le (hd1.symm.trans hdu)
  subst hdd
  have hd1 : 1 ≤ d1 := hFu.1
  intro i x hx
  obtain ⟨hxR, hAA⟩ := hLB.2.2.2.1 i
  apply mem_algebraicConstants_of_eval_pow_eq D hR.2.2.1 (hxR x hx) hd1
  intro S0 hS0
  obtain ⟨S1, hS1, hA1⟩ := hAA
  obtain ⟨u', hu', hbu', d', r, r', hdu', hr, hr', hdr, hconj⟩ := hS' (S0 ∪ S1) (hS0.union hS1)
  obtain ⟨d2, hd2, hN2, hrat2, alu', hMu', ps, hTu', hPu', e', hFu', hRu'⟩ := hLB.1 u' hu'
  have hdd' : d2 = d' := Nat.pow_right_injective hp.two_le (hd2.symm.trans hdu')
  subst hdd'
  obtain ⟨w, f, hf, hwe⟩ := hconj e e' hFu hFu'
  have hu'D : u' ∈ D.PL := by rw [hDP]; exact hu'
  refine ⟨u', hu'D, fun hh => hbu' (Or.inl hh), ?_⟩
  have hev := hA1 u' hu'D (fun hh => hbu' (Or.inr hh))
  rw [Option.mem_def.mp hx] at hev
  have hQ : p ^ (d2 * r') = p ^ (d1 * r) := by rw [hdr]
  have hPph : ActsAsPowOnConstants l (aU u) (p ^ (d1 * r)) (ph ^ r) := by
    rw [pow_mul]; exact aut_pow_on_constants_pow ph hPu r
  have hPps : ActsAsPowOnConstants l (aU u') (p ^ (d1 * r)) (ps ^ r') := by
    rw [← hQ, pow_mul]; exact aut_pow_on_constants_pow ps hPu' r'
  have hrat2' : ∀ j, Option.map (fun y => y ^ (p ^ (d1 * r))) (aU u' j) = aU u' j := by
    rw [← hQ]; exact option_map_pow_pow_mul_eq_self hrat2 r'
  obtain ⟨si, hsi⟩ := h6 p l n K hp hl hpl hn inferInstance E π.ker π.normal_ker c (aU u) (aU u')
    (d1 * r) (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hN1 hN2
    (option_map_pow_pow_mul_eq_self hrat1 r) hrat2' alu alu' hMu hMu' (ph ^ r) (ps ^ r')
    (aut_pow_fixes_coordinate ph hTu r) hPph (aut_pow_fixes_coordinate ps hTu' r') hPps (e ^ r) (e' ^ r') w f hf
    (markedLine_rel_pow π.ker ph hTu hPu alu e hRu r) (markedLine_rel_pow π.ker ps hTu' hPu' alu' e' hRu' r')
    (hI p l n ka K E π c S PL hy D aU t i0 al hDP hR hLB hK w) hwe
  have hi := hsi i
  have hri := hrat1 i
  cases hai : aU u i with
  | none =>
    rw [hi, hai] at hev
    simp at hev
  | some y =>
    rw [hi, hai] at hev
    rw [hai] at hri
    simp only [Option.map_some, Option.some.injEq] at hev hri
    rw [hev, ← SubmonoidClass.coe_pow, ← map_pow, hri]

end HR
end G
end PadicSections

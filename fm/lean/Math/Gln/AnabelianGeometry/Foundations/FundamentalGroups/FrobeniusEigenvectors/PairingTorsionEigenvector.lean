import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PairingOrthogonality

namespace PadicSections
namespace G

section
variable {X k : Type} [AddCommGroup X] [Field k]

theorem card_ker_smul_mem_range_subIdOnTorsion (P : X →+ X) (N : ℕ) (hfin : {x : X | N • x = 0}.Finite)
    (y : nsmulTorsionSubgroup X N) :
    Nat.card (subIdOnTorsion P N).ker • y ∈ (subIdOnTorsion P N).range := by
  have : Finite (nsmulTorsionSubgroup X N) := hfin.to_subtype
  set φ := subIdOnTorsion P N
  have e1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  have e2 : Nat.card (nsmulTorsionSubgroup X N ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have e3 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
  have hR : 0 < Nat.card φ.range := Nat.card_pos
  have hc : Nat.card (nsmulTorsionSubgroup X N ⧸ φ.range) = Nat.card φ.ker := by
    rw [e2] at e1
    rw [e1, mul_comm (Nat.card φ.range)] at e3
    exact (Nat.eq_of_mul_eq_mul_right hR e3).symm
  have h0 := card_nsmul_eq_zero' (G := nsmulTorsionSubgroup X N ⧸ φ.range)
    (x := (y : nsmulTorsionSubgroup X N ⧸ φ.range))
  rw [hc, ← QuotientAddGroup.mk_nsmul] at h0
  exact (QuotientAddGroup.eq_zero_iff _).1 h0

theorem card_fixed_smul_eigenvector_eq_zero {P : X →+ X} {N q : ℕ} {e : X → X → k} (hN : 1 ≤ N)
    (hc : Nat.Coprime q N) (hfin : {x : X | N • x = 0}.Finite)
    (h1 : ∀ x y : X, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (h2 : ∀ x x' y : X, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    (h3 : ∀ x y : X, N • x = 0 → N • y = 0 → e y x = (e x y)⁻¹)
    (h4 : ∀ x y : X, N • x = 0 → N • y = 0 → e (P x) (P y) = e x y ^ q)
    (hperf : ∀ x : X, N • x = 0 → x ≠ 0 → ∃ y : X, N • y = 0 ∧ e x y ≠ 1)
    (Fx : AddSubgroup X) (hFx : ∀ y, P y = y → y ∈ Fx)
    {x : X} (hx : N • x = 0) (hPx : P x = q • x) : Nat.card Fx • x = 0 := by
  set φ := subIdOnTorsion P N
  set c := Nat.card φ.ker
  have hcx : c • x = 0 := by
    by_contra hne
    have hcxN : N • (c • x) = 0 := by rw [smul_comm, hx, smul_zero]
    obtain ⟨y, hy, hey⟩ := hperf (c • x) hcxN hne
    obtain ⟨w, hw⟩ := card_ker_smul_mem_range_subIdOnTorsion P N hfin ⟨y, hy⟩
    have hw' : P w - w = c • y := congrArg Subtype.val hw
    have hwN : N • (w : X) = 0 := w.2
    have hcy : N • (c • y) = 0 := by rw [smul_comm, hy, smul_zero]
    have k1 : e (c • x) y = e x y ^ c := pairing_nsmul_left₂ hN h1 h2 hx hy c
    have k2 : e x (c • y) = e x y ^ c := by
      rw [h3 _ _ hcy hx, pairing_nsmul_left₂ hN h1 h2 hy hx c, h3 _ _ hx hy, inv_pow, inv_inv]
    have k3 : e x (c • y) = 1 := by
      rw [← hw']; exact pairing_eigenvector_sub_eq_one hN hc h1 h2 h3 h4 hx hwN hPx
    exact hey (k1.trans (k2.symm.trans k3))
  have hle : φ.ker.map (nsmulTorsionSubgroup X N).subtype ≤ Fx := by
    rintro _ ⟨y, hy, rfl⟩
    apply hFx
    have : P y - y = 0 := congrArg Subtype.val hy
    exact sub_eq_zero.1 this
  have hdvd := AddSubgroup.card_dvd_of_le hle
  rw [AddSubgroup.card_map_of_injective Subtype.val_injective] at hdvd
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, mul_nsmul, hcx, smul_zero]

end

end G
end PadicSections

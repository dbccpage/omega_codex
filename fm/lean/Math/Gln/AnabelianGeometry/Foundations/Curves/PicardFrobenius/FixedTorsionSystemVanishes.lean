import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

namespace PadicSections
namespace G

def FixedTorsionSystemVanishes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (kb F : Type) [Field kb] [Field F] [Algebra kb F],
    IsAlgClosed kb → B.IsFunField kb F →
    ∀ (q : ℕ) (s : B.ConstantPreservingAut₃ kb F), (∃ d : ℕ, 1 ≤ d ∧ q = ringChar kb ^ d) →
      (∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ q) →
      (∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
      ∀ x : ℕ → B.PicardZero kb F, (∀ c, (l ^ c) • x c = 0) → (∀ c, l • x (c + 1) = x c) →
        (∀ c, B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} s (x c) = x c) → ∀ c, x c = 0

private theorem eq_pow_smul_of_smul_succ_eq {A : Type} [AddCommGroup A] (l : ℕ) (x : ℕ → A)
    (h : ∀ c, l • x (c + 1) = x c) (c : ℕ) : ∀ a, x c = (l ^ a) • x (c + a) := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [ih, ← h (c + a), ← mul_nsmul', ← pow_succ]
    rfl

theorem fixedTorsionSystemVanishes_holds : FixedTorsionSystemVanishes := by
  intro l hl kb F _ _ _ hkb hF q s hq hs ho x h1 h2 h3 c
  have hfin := (picZero_frobenius_eigenvector_bound kb F hkb hF B.placeDegreeAutInvariant_holds.{0} q s hq hs ho).1
  set S : AddSubgroup (B.PicardZero kb F) :=
    AddMonoidHom.eqLocus (B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} s) (AddMonoidHom.id _) with hS
  have hSf : Finite S := by
    have : (S : Set (B.PicardZero kb F)) = {y | B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} s y = y} := by
      ext y; exact Iff.rfl
    exact Set.Finite.to_subtype (this ▸ hfin)
  set n := Nat.card S with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
  set y := x (c + n) with hy
  have hyS : y ∈ S := h3 (c + n)
  have hny : n • y = 0 := by
    have := card_nsmul_eq_zero' (G := S) (x := ⟨y, hyS⟩)
    have h' := congrArg Subtype.val this
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h'
    exact h'
  have hd1 : addOrderOf y ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hny
  have hd2 : addOrderOf y ∣ l ^ (c + n) := addOrderOf_dvd_of_nsmul_eq_zero (h1 _)
  obtain ⟨j, hj, hjo⟩ := (Nat.dvd_prime_pow hl).1 hd2
  have hjn : j ≤ n := by
    have hle : l ^ j ≤ n := Nat.le_of_dvd hn1 (hjo ▸ hd1)
    have hlt : n < l ^ n := Nat.lt_pow_self hl.one_lt
    by_contra hc
    rw [not_le] at hc
    have : l ^ n ≤ l ^ j := Nat.pow_le_pow_right hl.pos hc.le
    omega
  have hdn : addOrderOf y ∣ l ^ n := hjo ▸ Nat.pow_dvd_pow l hjn
  rw [eq_pow_smul_of_smul_succ_eq l x h2 c n]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 hdn

end G
end PadicSections

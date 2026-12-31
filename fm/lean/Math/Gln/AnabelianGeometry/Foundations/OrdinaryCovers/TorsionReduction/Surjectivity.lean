import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.TorsionReductionStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace Z

open B V

theorem surjOn_of_injOn_of_card_eq {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    (SA : AddSubgroup A) (SB : AddSubgroup B) (hmap : ∀ x ∈ SA, φ x ∈ SB)
    (hinj : ∀ x ∈ SA, φ x = 0 → x = 0) [Finite SA] [Finite SB]
    (hc : Nat.card SA = Nat.card SB) : ∀ y ∈ SB, ∃ x ∈ SA, φ x = y := by
  let f : SA → SB := fun x => ⟨φ x, hmap x x.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h1 : φ ((a : A) - b) = 0 := by
      rw [map_sub]
      have := congrArg Subtype.val hab
      simpa [f, sub_eq_zero] using this
    have h2 := hinj _ (SA.sub_mem a.2 b.2) h1
    exact Subtype.ext (sub_eq_zero.1 h2)
  have hb := hf.bijective_of_nat_card_le hc.ge
  intro y hy
  obtain ⟨x, hx⟩ := hb.2 ⟨y, hy⟩
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

theorem genus_eq_of_isGenus₂ {K L : Type} [Field K] [Field L] [Algebra K L] {a b : ℤ}
    (ha : IsGenus K L a) (hb : IsGenus K L b) : a = b := by
  obtain ⟨D1, e1⟩ := ha.2
  obtain ⟨D2, e2⟩ := hb.2
  have h1 := (hb.1 D1).2
  have h2 := (ha.1 D2).2
  omega

theorem isAlgebraicOverFiniteField_of_pow_pow_eq {k : Type} [Field k] (p : ℕ) (hp : p.Prime)
    (h : ∀ y : k, ∃ n : ℕ, 0 < n ∧ y ^ p ^ n = y) : IsAlgebraicOverFiniteField k := by
  intro y
  obtain ⟨n, hn, hy⟩ := h y
  have hd : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.one_lt
  refine ⟨Polynomial.X ^ p ^ n - Polynomial.X, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast hd)
  · simp [hy]

def PicZeroTorsionCountCharZero : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F]
  [Algebra k F], IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    Finite (Pic0Tors k F N) ∧ Nat.card (Pic0Tors k F N) = N ^ (2 * g)

end Z
end PadicSections

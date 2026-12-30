import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.AlgebraicNumbersStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TorsionClasses.PrimeTorsionFinite

noncomputable section

namespace PadicSections
namespace K

section
variable {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
  [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]

private theorem card_le_pow_of_independent_le (p : ℕ) [Fact p.Prime] (G : Type) [AddCommGroup G] [Module (ZMod p) G]
    [Finite G] (n : ℕ)
    (h : ∀ (r : ℕ) (z : Fin r → G), (∀ a : Fin r → ℕ, ∑ i, a i • z i = 0 → ∀ i, p ∣ a i) → r ≤ n) :
    Nat.card G ≤ p ^ n := by
  let b := Module.finBasis (ZMod p) G
  have hr : Module.finrank (ZMod p) G ≤ n := by
    apply h _ (fun j => b j)
    intro a ha j
    have h1 := (Fintype.linearIndependent_iff.1 b.linearIndependent) (fun j => (a j : ZMod p))
      (by simp only [Nat.cast_smul_eq_nsmul]; exact ha) j
    exact (ZMod.natCast_eq_zero_iff _ _).1 h1
  have hc : Nat.card G = p ^ Module.finrank (ZMod p) G := by
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [hc]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hr

private theorem card_picTorsionBy_le (p : ℕ) [Fact p.Prime] :
    Nat.card (PicTorsionBy k F p) ≤ p ^ (2 * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F) := by
  letI : Module (ZMod p) (PicTorsionBy k F p) := AddCommGroup.zmodModule fun x =>
    Subtype.ext (by rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact x.2)
  have : Finite (PicTorsionBy k F p) := Set.finite_coe_iff.2 (picTorsionBy_prime_finite p)
  exact card_le_pow_of_independent_le p _ _ fun r z hz => picTorsionBy_rank_le_two_mul_genus p z hz

end

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

private def PicZeroToPic₂ : B.PicardZero k F →+ B.Pic k F :=
  QuotientAddGroup.map _ _ (B.DegreeZeroDivisors k F).subtype (fun _ hx => hx)

private theorem picZeroToPic_injective : Function.Injective (PicZeroToPic₂ (k := k) (F := F)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    have h : ((D : B.HDiv k F)) ∈ B.Prin k F := (QuotientAddGroup.eq_zero_iff _).1 hx
    exact (QuotientAddGroup.eq_zero_iff _).2 h

private def PicZeroTorsionToPicTorsion (p : ℕ) : B.Pic0Tors k F p → PicTorsionBy k F p := fun x =>
  ⟨PicZeroToPic₂ x.1, by
    show p • PicZeroToPic₂ x.1 = 0
    rw [← map_nsmul]
    have : p • x.1 = 0 := x.2
    rw [this, map_zero]⟩

private theorem picZeroTorsionToPicTorsion_injective (p : ℕ) : Function.Injective (PicZeroTorsionToPicTorsion (k := k) (F := F) p) :=
  fun _ _ h => Subtype.ext (picZeroToPic_injective (congrArg Subtype.val h))

end

theorem picZeroPrimeTorsionUpperBound_holds : PicZeroPrimeTorsionUpperBound := by
  intro k F _ _ _ _ _ _ _ _ _ p hp
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (PicTorsionBy k F p) := Set.finite_coe_iff.2 (picTorsionBy_prime_finite p)
  exact (Nat.card_le_card_of_injective _ (picZeroTorsionToPicTorsion_injective p)).trans (card_picTorsionBy_le p)

end K
end PadicSections

end

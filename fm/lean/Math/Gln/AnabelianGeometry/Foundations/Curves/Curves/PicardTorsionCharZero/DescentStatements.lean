import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.AlgebraicNumbersStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace K

def CurveDescentSameGenus : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F]
  [Algebra k F], B.IsFunField k F → ∀ g : ℕ, B.IsGenus k F g →
    ∃ (k0 F0 : Type) (_ : Field k0) (_ : IsAlgClosed k0) (_ : CharZero k0) (_ : Field F0)
      (_ : Algebra k0 F0) (_ : Algebra k0 k) (_ : Algebra F0 F) (_ : Algebra k0 F),
      IsScalarTower k0 k F ∧ IsScalarTower k0 F0 F ∧ B.IsFunField k0 F0 ∧ V.IsConstantFieldExtension k0 F0 k F ∧
        B.IsGenus k0 F0 g ∧ Cardinal.mk k0 ≤ Cardinal.continuum

def PicZeroTorsionCardCharZero : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F]
  [Algebra k F], B.IsFunField k F → ∀ g : ℕ, B.IsGenus k F g → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    Finite (B.Pic0Tors k F N) ∧ Nat.card (B.Pic0Tors k F N) = N ^ (2 * g)

theorem eq_gen_of_isGenus {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    (h : B.IsFunField k F) {g : ℕ} (hg : B.IsGenus k F g) : g = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F := by
  have hgen : (g : ℤ) = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F :=
    AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.eq_genus_of_isRiemannGenus (riemannRoch_genus_of_isGenus (placesDiscreteOfDegreeOne_of_isFunField V.CBaseT_base h) hg)
  exact_mod_cast hgen

theorem picZeroTorsionCardCharZero_of_curveDescent (hG : DivisibleGroupTorsionCard) (hU : PicZeroPrimeTorsionUpperBound) (hL : PicZeroPrimeTorsionLowerBound)
    (hI : V.PicTorsionConstExtInjective.{0}) (hD : CurveDescentSameGenus) : PicZeroTorsionCardCharZero := by
  intro k F _ _ _ _ _ h g hg N hN _
  obtain ⟨k0, F0, _, _, _, _, _, _, _, _, _, _, h0, hE, hg0, hc⟩ := hD k F h g hg
  obtain ⟨_, _, _⟩ := ClTorA_setup h
  obtain ⟨_, _, _⟩ := ClTorA_setup h0
  have e1 := eq_gen_of_isGenus h hg
  have e0 := eq_gen_of_isGenus h0 hg0
  refine hG _ (B.Pic0Tors k F) (2 * g) (fun _ _ => Iff.rfl) (fun n hn x => picZero_divisible_of_charZero h n hn x)
    (fun p hp => ⟨ClTorA_fin0 h p hp.one_lt.le, le_antisymm ?_ ?_⟩) N hN
  · rw [e1]; exact hU k F h p hp
  · have := ClTorA_fin0 h p hp.one_lt.le
    obtain ⟨φ, hφ⟩ := hI k0 F0 k F h0 h hE p
    calc p ^ (2 * g) ≤ Nat.card (B.Pic0Tors k0 F0 p) := by rw [e0]; exact hL k0 F0 h0 hc p hp
      _ ≤ Nat.card (B.Pic0Tors k F p) := Nat.card_le_card_of_injective φ hφ

end K
end PadicSections

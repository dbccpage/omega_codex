import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem rc_hom {k : Type} [Field k] {ρ : Qb p → k} (h : IsConstantResidueMap ρ) : ∃ π : unitBallValuationSubring₂ p →+* k, Function.Surjective π ∧ ∀ a, π a = ρ a ∧ (π a = 0 ↔ ‖a.1‖ < 1) := by
  have o := h.1 1 1 norm_one.le norm_one.le
  refine ⟨⟨⟨⟨fun a => ρ a, mul_left_cancel₀ (fun q => by simpa using o.2.2.1 q) (show ρ 1 * ρ 1 = ρ 1 * 1 by rw [← o.2.1, mul_one, mul_one])⟩, fun a b => (h.1 _ _ a.2 b.2).2.1⟩,
    (h.1 0 0 (by simp) (by simp)).2.2.2 (by simp), fun a b => (h.1 _ _ a.2 b.2).1⟩, fun z => ?_, fun a => ⟨rfl, (h.1 _ _ a.2 a.2).2.2⟩⟩
  obtain ⟨a, l, e⟩ := h.2 z
  exact ⟨⟨a, l⟩, e⟩
theorem rc_holds : ReductionBasicStatement := fun p hp => ⟨by
  classical
  obtain ⟨A, E, _, _, r, m, s, z⟩ := s0_res (p := p) (v := NormedField.toAbsoluteValue (Qb p)) (PadicAlgCl.isNonarchimedean p) M.norm_prime_lt_one_algClosure ⊤
  have e : ∀ a : A, Function.extend Subtype.val r 0 a.1 = r a := Subtype.val_injective.extend_apply _ _
  refine ⟨E, ‹_›, Function.extend Subtype.val r 0, fun a b ha hb => ?_, fun y => ?_⟩
  · lift a to A using (m _).2 ⟨trivial, ha⟩
    lift b to A using (m _).2 ⟨trivial, hb⟩
    rw [← Subring.coe_add, ← Subring.coe_mul, e, e, e, e]
    exact ⟨map_add _ _ _, map_mul _ _ _, z a⟩
  · obtain ⟨a, rfl⟩ := s y
    exact ⟨a, ((m _).1 a.2).2, e a⟩, fun k _ ρ h => by
  obtain ⟨π, s, e⟩ := rc_hom h
  have c : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast π]; exact (e _).2.2 M.norm_prime_lt_one_algClosure)
  refine ⟨.of_exists_root _ fun q m i => ?_, c, s.forall.2 fun a => ?_⟩
  · obtain ⟨Q, rfl, -, mo⟩ := lifts_and_natDegree_eq_and_monic (map_surjective π s q) m
    obtain ⟨_ | ⟨a, l⟩, rfl⟩ := exists_monic_eq_prod_X_sub_C_unitBall Q mo
    · exact absurd (by simp) i.not_isUnit
    · exact ⟨π a, by simp⟩
  · obtain ⟨S, _, m, -, o⟩ := M.cm_fin {a.1}
    obtain ⟨i, j, l, o⟩ := (o a (m (by simp))).2 a.2
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt l
    have := (e (a ^ p ^ i - a ^ p ^ (i + n + 1))).2.2 o
    rw [map_sub, map_pow, map_pow, add_assoc, pow_add, pow_mul', ← sub_pow_char_pow, pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero), sub_eq_zero] at this
    exact ⟨n + 1, n.succ_ne_zero, this.symm⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar

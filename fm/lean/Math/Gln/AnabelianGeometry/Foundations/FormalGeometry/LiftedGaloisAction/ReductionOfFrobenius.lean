import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.UnitsFromReduction

noncomputable section

namespace PadicSections
namespace G
namespace ActExB2

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K]
  {om : TeichmullerMapData k p} {q κ : ℕ} {Fs : Finset k} {Fb : Polynomial (Polynomial k)}
  {rd : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K}

theorem const_fix [Finite k] (hq : q = Nat.card k)
    (hker : ∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)})
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a) (c : WittLevelRing om q (κ + 1)) :
    rd (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb) c) ∈ (algebraMap k K).range := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ActExA.const_range om q hq
    ((rd.comp (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb))).comp (Ideal.Quotient.mk _))
    ?_ (fun a => ht a) w
  have h0 := (hker _).2 (Ideal.mem_span_singleton_self (p : LevelAdjoinRootRing om q (κ + 1) Fs Fb))
  rw [← map_natCast (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb)),
    ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ (κ + 1)}))] at h0
  exact h0

theorem reduction_frobeniusLift_eq_pow [Finite k] [CharP k p] (hq : q = Nat.card k)
    (hker : ∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)})
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a)
    (si : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q (κ + 1) Fs Fb) (hs : IsFrobeniusLift om q (κ + 1) Fs Fb si)
    (a : LevelAdjoinRootRing om q (κ + 1) Fs Fb) : rd (si a) = rd a ^ q := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let _ := Fintype.ofFinite k
  obtain ⟨n, -, hn⟩ := FiniteField.card k p
  have hqf : q = p ^ (n : ℕ) := by rw [hq, Nat.card_eq_fintype_card, hn]
  subst hqf
  have hp0 : rd (p : LevelAdjoinRootRing om _ (κ + 1) Fs Fb) = 0 := (hker _).2 (Ideal.mem_span_singleton_self _)
  have key : rd.comp si = (iterateFrobenius K p n).comp rd := by
    apply AdjoinRoot.ringHom_ext
    · apply IsLocalization.ringHom_ext (Submonoid.powers
        (X * ∏ a ∈ TeichmullerLiftedPoints om (p ^ (n : ℕ)) (κ + 1) Fs, (X - C a) : (WittLevelRing om (p ^ (n : ℕ)) (κ + 1))[X]))
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, iterateFrobenius_def]
        change rd (si (algebraMap (WittLevelRing om (p ^ (n : ℕ)) (κ + 1)) _ c)) =
          rd (algebraMap (WittLevelRing om (p ^ (n : ℕ)) (κ + 1)) (LevelAdjoinRootRing om (p ^ (n : ℕ)) (κ + 1) Fs Fb) c) ^ p ^ (n : ℕ)
        rw [hs.1 c]
        obtain ⟨b, hb⟩ := const_fix hq hker ht c
        have hb' : b ^ (p ^ (n : ℕ)) = b := by rw [hq]; exact TeichmullerLiftPowers.pow_natCard_eq_self b
        rw [← hb, ← map_pow, hb']
      · simp only [RingHom.comp_apply, iterateFrobenius_def]
        change rd (si (yk om (p ^ (n : ℕ)) (κ + 1) Fs Fb)) = rd (yk om (p ^ (n : ℕ)) (κ + 1) Fs Fb) ^ p ^ (n : ℕ)
        rw [hs.2.1, map_pow]
    · simp only [RingHom.comp_apply, iterateFrobenius_def]
      change rd (si (levelAdjoinedRoot om (p ^ (n : ℕ)) (κ + 1) Fs Fb)) = rd (levelAdjoinedRoot om (p ^ (n : ℕ)) (κ + 1) Fs Fb) ^ p ^ (n : ℕ)
      obtain ⟨b, hb⟩ := hs.2.2
      rw [sub_eq_iff_eq_add'.mp hb, map_add, map_mul, map_pow, hp0, zero_mul, add_zero]
  have := RingHom.congr_fun key a
  simp only [RingHom.comp_apply, iterateFrobenius_def] at this
  exact this

end ActExB2
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusCongruence.Abstract
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusCongruence.Extensionality

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusLiftPowerCongruence

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem main_pow {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (n κ : ℕ)
    (Fs : Finset k) (Fb : Polynomial (Polynomial k))
    (si : LevelAdjoinRootRing om (p ^ n) κ Fs Fb →+* LevelAdjoinRootRing om (p ^ n) κ Fs Fb) (hs : IsFrobeniusLift om (p ^ n) κ Fs Fb si)
    (a : LevelAdjoinRootRing om (p ^ n) κ Fs Fb) : ∃ c, si a - a ^ (p ^ n) = (p : LevelAdjoinRootRing om (p ^ n) κ Fs Fb) * c := by
  refine PadicSections.G.FrobeniusCongruenceAbstract.abs_cong p n si
    (Set.range (algebraMap (WittLevelRing om (p ^ n) κ) (LevelAdjoinRootRing om (p ^ n) κ Fs Fb)) ∪
      {yk om (p ^ n) κ Fs Fb, levelAdjoinedRoot om (p ^ n) κ Fs Fb}) ?_ ?_ a
  · intro f g h
    exact PadicSections.G.FrobeniusCongruenceGenerators.t_ext om (p ^ n) κ Fs Fb f g
      (fun r => h _ (Or.inl ⟨r, rfl⟩)) (h _ (Or.inr (Or.inl rfl))) (h _ (Or.inr (Or.inr rfl)))
  · rintro s (⟨r, rfl⟩ | rfl | rfl)
    · obtain ⟨b, hb⟩ := PadicSections.G.FrobeniusCongruenceAbstract.rk_cong om n κ r
      refine ⟨-(algebraMap (WittLevelRing om (p ^ n) κ) (LevelAdjoinRootRing om (p ^ n) κ Fs Fb) b), ?_⟩
      have h2 := congrArg (algebraMap (WittLevelRing om (p ^ n) κ) (LevelAdjoinRootRing om (p ^ n) κ Fs Fb)) hb
      rw [map_sub, map_pow, map_mul, map_natCast] at h2
      rw [hs.1, mul_neg, ← h2, neg_sub]
    · exact ⟨0, by rw [hs.2.1, sub_self, mul_zero]⟩
    · exact hs.2.2

theorem sicong_holds : PadicSections.G.GeoOfGalS.FrobeniusLiftCongruence := by
  intro p _ k _ _ _ om q κ hq Fs Fb si hs a
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨n, -, hn⟩ := FiniteField.card k p
  rw [Nat.card_eq_fintype_card, hn] at hq
  subst hq
  exact main_pow om n κ Fs Fb si hs a

end FrobeniusLiftPowerCongruence
end G
end PadicSections

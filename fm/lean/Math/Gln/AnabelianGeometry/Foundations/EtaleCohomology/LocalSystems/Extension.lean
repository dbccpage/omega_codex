import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Descent.Main
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.BoundedDegreeNumbers
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE GeometricEquivalenceCharacter SystemDescentIntertwiner SystemDescent
theorem xExt_holds : FrobeniusStableSystemExtends := by
  intro l _ ka K _ _ _ C _ S _ _ h hl _ T T' b hT e G H
  obtain ⟨F, hF⟩ := exF h
  have h1 : F ^ b ∈ FunctionStabilizerSubgroup (chi h T) := fun w => by rw [conj h T T' e (by simpa using hF.pow b) H, (geoEq_iff_character_eq h _ _).1 G]
  have h2 : F ^ Nat.gcd b T.c ∈ FunctionStabilizerSubgroup (chi h T) := by
    rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact mul_mem (zpow_mem h1 _) (zpow_mem (st_c h T hF) _)
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right b T.c
  obtain ⟨U, a, u, -, c, -⟩ := down h hl T hT (by simpa using hF.pow (Nat.gcd b T.c)) hk h2
  exact ⟨U, u, (geoEq_iff_character_eq h _ _).2 c, a⟩
end PadicSections.G.FunctionFieldLanglands

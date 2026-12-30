import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

namespace ProPGrothendieck
theorem surfaceGroup_singleton_iff_isProPSurfaceGroup {p g : ℕ} [h : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {a b : Fin g → Q} : SfS {p} a b ↔ IsProPSurfaceGroup p a b :=
  and_congr_right' (and_congr_right' (forall₃_congr fun _ _ _ => imp_congr_left ⟨fun o => .of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (o _)),
    fun o _ u v => let ⟨_, e⟩ := IsPGroup.iff_card.1 o; (Nat.prime_dvd_prime_iff_eq u h.1).1 (u.dvd_of_dvd_pow (e ▸ v))⟩))
theorem secP_co {p : ℕ} [Fact p.Prime] {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} {C} [Group Q] (c : Cv L C) (h : Ge L →* Q) :
    CoS L {p} h ↔ IsGroupOfUniqueCompleteCurve L p h := existsUnique_congr fun M => and_congr_right fun l => and_congr_right fun d => by
  have := (Cv_of_le_of_trdeg_eq_one c l d).2.2.2.1
  rw [klE, klP]
theorem secP : (ProSigmaSurfacePadicSubfieldCase → LocalSurfaceQuotientCriterion) ∧ (PS → SurfaceQuotientSubPadicCase) := by
  constructor <;> intro t p _ K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h o c s ⟨u, v, w, x⟩ <;> have := c.2.2.2.1 <;> rw [klP, ← klE] at w <;>
    simpa only [secP_co c] using t p {p} K Ω Q L C g a b h o rfl c (surfaceGroup_singleton_iff_isProPSurfaceGroup.2 s) u v w x
end ProPGrothendieck

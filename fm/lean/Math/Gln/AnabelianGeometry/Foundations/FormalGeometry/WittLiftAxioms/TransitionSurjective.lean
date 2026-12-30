import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.TransitionOnLifts
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfAxRedC

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfAxPl GeoOfAxRedA GeoOfAxRedB Classical

section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k)) (κ : ℕ) (r : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb)

theorem r_surj (hr : RedSpec om q κ Fs Fb r)
    (hinj : Set.InjOn (TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) (TeichmullerLiftedPoints om q (κ + 1) Fs : Set _)) :
    Function.Surjective r := by
  have polarization_condition : ∀ P : (WittLevelRing om q κ)[X],
      AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap _ (A0k om q κ Fs) P) ∈ r.range := by
    intro P
    have hs : Function.Surjective (TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) := by
      unfold TruncatedWittModel.red
      exact Ideal.Quotient.factor_surjective _
    obtain ⟨P', rfl⟩ := Polynomial.map_surjective _ hs P
    exact ⟨_, r_poly om q Fs Fb κ r hr P'⟩
  have hEi : Eik om q κ Fs Fb ∈ r.range := ⟨_, r_Eik om q Fs Fb κ r hr hinj⟩
  have hA0 : ∀ c : A0k om q κ Fs, AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) c ∈ r.range := by
    intro c
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj
      (Submonoid.powers (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X])) c
    have hc : c = algebraMap _ (A0k om q κ Fs) a *
        IsLocalization.Away.invSelf (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X]) ^ n := by
      simp only at h
      rw [← h, map_pow, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    rw [hc, map_mul, map_pow]
    exact r.range.mul_mem (polarization_condition a) (r.range.pow_mem hEi n)
  have hth : levelAdjoinedRoot om q κ Fs Fb ∈ r.range := ⟨_, hr.2.2⟩
  intro x
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_eq_sum_range]
  exact r.range.sum_mem (fun i _ => by
    rw [Algebra.smul_def]
    exact r.range.mul_mem (hA0 _) (r.range.pow_mem hth _))

theorem r_hk2 [CharP k p] (π : ConstructionWittRing om q →+* k) (hπ : ∀ a, π (tk om q a) = a)
    (hr : RedSpec om q κ Fs Fb r) (P : MvPolynomial (Fin 3) k) :
    r (hk om q (κ + 1) Fs Fb P) = hk om q κ Fs Fb P := by
  rcases Nat.eq_zero_or_pos κ with h0 | hpos
  · subst h0
    have := GeoOfAxGl.sub_zero_ring om q Fs Fb
    exact Subsingleton.elim _ _
  · exact transition_liftedMvPolynomial om q Fs Fb κ r hr (inj om q Fs κ π hπ hpos) P

theorem transition_surjective_of_redSpec [CharP k p] (π : ConstructionWittRing om q →+* k) (hπ : ∀ a, π (tk om q a) = a)
    (hr : RedSpec om q κ Fs Fb r) : Function.Surjective r := by
  rcases Nat.eq_zero_or_pos κ with h0 | hpos
  · subst h0
    have := GeoOfAxGl.sub_zero_ring om q Fs Fb
    exact fun b => ⟨0, Subsingleton.elim _ _⟩
  · exact r_surj om q Fs Fb κ r hr (inj om q Fs κ π hπ hpos)

end

end GeoOfAxRedC
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.RatioRationality
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaRatioReduction

open ThetaCubeIdentity

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem constantField_closed {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hU : IsUniversalDomain p K k Ω) : IsAlgClosedFiniteTrdeg (k0 K k Ω) := by
  have h := BaseAlgebraicClosureImage.k0_cl (K := K) (k := k) (Ω := Ω) hU.2.1.2 hU.2.1.1
  exact ⟨h.1, by unfold k0; rw [h.2]; exact Cardinal.aleph0_pos⟩

theorem thetaRatio_specializes {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (s : Sp Ω)
    (hsL : s.IsSpecializationOver L) (hs0 : s.IsSpecializationOver (k0 K k Ω)) {x x' b β : T.M} (hx : T.IsFixedOverSubfield L x) (hx' : T.IsFixedOverSubfield L x')
    (hb : T.IsFixedOverSubfield L b) (hβ : T.IsFixedOverSubfield L β) (a : T.M) (hn : nm T a b β x x' ≠ 0)
    (hn' : nm T (T.red s a) b β x x' ≠ 0) (y y' : T.M) (hy : dn T a b β y y' ≠ 0)
    (hry : dn T (T.red s a) b β (T.red s y) (T.red s y') ≠ 0) :
    s.SpecializesTo₂ (nm T a b β y y' / dn T a b β y y' * (dn T a b β x x' / nm T a b β x x'))
      (nm T (T.red s a) b β (T.red s y) (T.red s y') / dn T (T.red s a) b β (T.red s y) (T.red s y') *
        (dn T (T.red s a) b β x x' / nm T (T.red s a) b β x x')) := by
  obtain ⟨Q, Q', hQ, hQ', h7⟩ := (hT.o7 7 (sevenPointVector T y y' x x' a b β)).2 s hs0
  have fr : ∀ z, T.IsFixedOverSubfield L z → T.red s z = z := fun z hz => (hT.o6a L hL z hz).2 s hsL
  have hX' : (fun j => T.red s (sevenPointVector T y y' x x' a b β j)) =
      sevenPointVector T (T.red s y) (T.red s y') x x' (T.red s a) b β := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · exact fr x hx
    · exact fr x' hx'
    · rfl
    · exact fr b hb
    · exact fr β hβ
  have tg : ∀ v, s.SpecializesTo₂ (gv T Q (sevenPointVector T y y' x x' a b β) v)
      (gv T Q' (sevenPointVector T (T.red s y) (T.red s y') x x' (T.red s a) b β) v) := by
    intro v; have := h7 v; rw [hX'] at this; exact this
  have tGn : s.SpecializesTo₂ (ThetaCubeIdentity.ThetaRatioNumerator T Q (sevenPointVector T y y' x x' a b β))
      (ThetaCubeIdentity.ThetaRatioNumerator T Q' (sevenPointVector T (T.red s y) (T.red s y') x x' (T.red s a) b β)) := by
    unfold ThetaCubeIdentity.ThetaRatioNumerator
    exact ThetaZeroSpecialisation.to_mul s (ThetaZeroSpecialisation.to_mul s (ThetaZeroSpecialisation.to_mul s (ThetaZeroSpecialisation.to_mul s
      (ThetaZeroSpecialisation.to_mul s (tg _) (tg _)) (tg _)) (tg _)) (tg _)) (tg _)
  have tGd : s.SpecializesTo₂ (ThetaCubeIdentity.Gd T Q (sevenPointVector T y y' x x' a b β))
      (ThetaCubeIdentity.Gd T Q' (sevenPointVector T (T.red s y) (T.red s y') x x' (T.red s a) b β)) := by
    unfold ThetaCubeIdentity.Gd
    exact ThetaZeroSpecialisation.to_mul s (ThetaZeroSpecialisation.to_mul s (ThetaZeroSpecialisation.to_mul s (ThetaZeroSpecialisation.to_mul s
      (ThetaZeroSpecialisation.to_mul s (tg _) (tg _)) (tg _)) (tg _)) (tg _)) (tg _)
  have g0 := ThetaCubeValues.thetaCube_denominator_ne_zero T Q y y' x x' a b β hn hy
  have g1 := ThetaCubeValues.thetaCube_denominator_ne_zero T Q' (T.red s y) (T.red s y') x x' (T.red s a) b β hn' hry
  have hI := ident T Q hQ y y' x x' a b β
  have hI' := ident T Q' hQ' (T.red s y) (T.red s y') x x' (T.red s a) b β
  have e0 : nm T a b β y y' / dn T a b β y y' * (dn T a b β x x' / nm T a b β x x') =
      ThetaCubeIdentity.ThetaRatioNumerator T Q (sevenPointVector T y y' x x' a b β) / ThetaCubeIdentity.Gd T Q (sevenPointVector T y y' x x' a b β) := by
    field_simp
    linear_combination hI
  have e1 : nm T (T.red s a) b β (T.red s y) (T.red s y') / dn T (T.red s a) b β (T.red s y) (T.red s y') *
      (dn T (T.red s a) b β x x' / nm T (T.red s a) b β x x') =
      ThetaCubeIdentity.ThetaRatioNumerator T Q' (sevenPointVector T (T.red s y) (T.red s y') x x' (T.red s a) b β) /
        ThetaCubeIdentity.Gd T Q' (sevenPointVector T (T.red s y) (T.red s y') x x' (T.red s a) b β) := by
    field_simp
    linear_combination hI'
  rw [e0, e1]
  exact ThetaZeroSpecialisation.to_div s tGn tGd g1

end ThetaRatioReduction

end PadicSections.G.Mv

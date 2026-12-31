import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChangeOfModel.LiftTransport
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.TranslateLifts
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.NearbyPoints
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)
section CHLf
variable {l f f' r r' : ℕ} [Fact l.Prime] {k k' : FinitePadicSubfield l} {ρ ρ' : ℝ} {R R' Ω κ F : Type} [NormedCommRing R] [NormedCommRing R']
  [Field Ω] [Field κ] [Field F] [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {P' : HeightTwoPeriodRing k' ρ' f' R'} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
  {M M' : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {S' : Sv P' r'}

theorem exists_common_lift_of_models (hE1 : E1) (hM1 : M1) (hM3 : M3) (hL1 : L1) (E : El P b a ε) (E' : El P' b a ε)
    (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ S'.C)
    (hm : ∀ s, ∃ s', M.V (X.w s).1 = M'.V (X'.w s').1 ∧ ∀ Q, M.PlaceReducesTo₂ Q (X.w s) ↔ M'.PlaceReducesTo₂ Q (X'.w s'))
    (i : Fin M.n) (i' : Fin M'.n) (hV : M.V i = M'.V i') (u : PtL a (M.Fb i)) (u' : PtL a (M'.Fb i'))
    {x₀ y₀ : F} (h0 : M.LiftsAffineCoordinates a i u x₀ y₀) (h0' : M'.LiftsAffineCoordinates a i' u' x₀ y₀) :
    ∃ (c : Pt a) (p : Fin (r + 1) → ℂ_[l] → Pt E.la.1) (δ : ℝ) (p' : Fin (r' + 1) → ℂ_[l] → Pt E'.la.1) (δ' : ℝ) (x y : F),
      LiftsPointOnDiscs X E i (u + ct a c) p δ ∧ LiftsPointOnDiscs X' E' i' (u' + ct a c) p' δ' ∧
      (∀ j, (X.w j).1 = i → (∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0) ∧ ∀ z, ‖z‖ < 1 →
        ∃ x' y', HasAffineCoordinates₂ (p j z) x' y' ∧ ‖x' - S.C.ev (X.ex x) j z‖ ≤ δ ∧ ‖y' - S.C.ev (X.ex y) j z‖ ≤ δ) ∧
      (∀ j, (X'.w j).1 = i' → (∀ n < (0 : ℤ), S'.C.co (X'.ex x) j n = 0 ∧ S'.C.co (X'.ex y) j n = 0) ∧ ∀ z, ‖z‖ < 1 →
        ∃ x' y', HasAffineCoordinates₂ (p' j z) x' y' ∧ ‖x' - S'.C.ev (X'.ex x) j z‖ ≤ δ' ∧ ‖y' - S'.C.ev (X'.ex y) j z‖ ≤ δ') := by
  obtain ⟨c, p', δ', hN'⟩ := exists_translate_near_lift hE1 hM1 hM3 hL1 X' E' i' u'
  have hN'c := hN'
  obtain ⟨-, -, x, hx, y, hy, hco, hj'⟩ := hN'c
  have hxV : x ∈ M.V i := by rw [hV]; exact hx
  have hyV : y ∈ M.V i := by rw [hV]; exact hy
  have hco2 := co_add_ct_red_of_co i i' hV h0 h0' c hxV hyV hco
  have hL : M.LiftsAffineCoordinates a i (u + ct a c) x y := ⟨hxV, hyV, hco2⟩
  have hpx : ∀ j, (X.w j).1 = i → ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0 := by
    intro j hji
    obtain ⟨s', hVs, hO⟩ := hm j
    have hs' : (X'.w s').1 = i' := by
      apply M'.ff.2.2.1
      rw [← hVs, hji, hV]
    have hreg := ((hj' s').2 hs').1
    have hPx : ∀ Q, M'.PlaceReducesTo₂ Q (X'.w s') → x ∈ Q.1 :=
      ((X'.xp.2.2 x).2.2.2 s').2.1.2 (fun n hn => (hreg n hn).1)
    have hPy : ∀ Q, M'.PlaceReducesTo₂ Q (X'.w s') → y ∈ Q.1 :=
      ((X'.xp.2.2 y).2.2.2 s').2.1.2 (fun n hn => (hreg n hn).2)
    intro n hn
    exact ⟨((X.xp.2.2 x).2.2.2 j).2.1.1 (fun Q hQ => hPx Q ((hO Q).1 hQ)) n hn,
      ((X.xp.2.2 y).2.2.2 j).2.1.1 (fun Q hQ => hPy Q ((hO Q).1 hQ)) n hn⟩
  obtain ⟨c₀, hc₀1, hc₀2⟩ := E.ok.2.2.2.2.1
  obtain ⟨p, δ, hN, hcl⟩ := exists_points_near_values_of_lifts hL1 X hc₀1.symm hc₀2 hL hpx
  refine ⟨c, p, δ, p', δ', x, y, hN, hN', fun j hj => ⟨hpx j hj, hcl j hj⟩, fun j hj => (hj' j).2 hj⟩
end CHLf
end PadicSections.G.LocalCurveModels

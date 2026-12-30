import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.RegularTranslate
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.NearbyPoints
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section U0Nr
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {a : κ} {ε : ℤˣ}

theorem exists_translate_near_lift (hE1 : E1) (hM1 : M1) (hM3 : M3) (hL1 : L1) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n)
    (u : PtL a (M.Fb i)) : ∃ c p δ, LiftsPointOnDiscs X E i (u + ct a c) p δ := by
  have ha : IsLegendreParameter a := E.ok.2.1.1
  obtain ⟨c, xb, yb, h, hu, hreg⟩ := exists_translate_regular_at_discs hE1 X i ha u
  obtain ⟨x, hxV, hxr, hxP⟩ := exists_lift_regular_over_discs hM1 hM3 X i xb (fun j W hW => (hreg j W hW).1)
  obtain ⟨y, hyV, hyr, hyP⟩ := exists_lift_regular_over_discs hM1 hM3 X i yb (fun j W hW => (hreg j W hW).2)
  have hL : M.LiftsAffineCoordinates a i (u + ct a c) x y := ⟨hxV, hyV, by rw [hu, hxr, hyr]; exact ⟨h, rfl⟩⟩
  have hpx : ∀ j, (X.w j).1 = i → ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0 :=
    fun j hj n hn => ⟨(((X.xp.2.2 x).2.2.2 j).2.1.1 (hxP j hj)) n hn, (((X.xp.2.2 y).2.2.2 j).2.1.1 (hyP j hj)) n hn⟩
  obtain ⟨c₀, hc₀1, hc₀2⟩ := E.ok.2.2.2.2.1
  obtain ⟨p, δ, hNr, -⟩ := exists_points_near_values_of_lifts hL1 X hc₀1.symm hc₀2 hL hpx
  exact ⟨c, p, δ, hNr⟩
end U0Nr
end PadicSections.G.LocalCurveModels

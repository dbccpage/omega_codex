import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.FunctionValuesLemmas
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels.Q.DeL
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem SyP_5_holds (hPA : ModelPatchingStatement) (hL1 : L1) : GluedEntriesValues := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X x0 x1 x2 x3 h0 h0ne h1 h2 h3 hu2 heq
  have hcoef : ∀ (s : Fin 4) j n, S.C.co ((![x0, x1, x2, x3] : Fin 4 → S.K) s) j n ∈ k.1 := by
    intro s j n
    fin_cases s
    exacts [h0.2 j n, h1.2 j n, h2.2 j n, h3.2 j n]
  obtain ⟨hunit, -, hpa3⟩ := hPA l Ω κ F b M k r S.D S.K τ S.C X k ![x0, x1, x2, x3] hcoef h0.1 h0ne
  obtain ⟨a, ha⟩ := hpa3 h1.1 h2.1 h3.1 hu2 heq
  have hunit0 : IsUnit x0 := hunit
  have ha0 : x1 = X.ex a * x0 := ha
  have hc : X.ex a * x2 = x3 := by
    refine hunit0.mul_left_cancel ?_
    rw [← heq, ha0]; ring
  by_cases hc0 : a = 0
  · refine ⟨a, ∅, hc, Set.finite_empty, fun j z hz _ => ⟨0, ?_, ?_⟩⟩
    · show (X.Q j z).1.valuation (a - algebraMap Ω F 0) < 1
      rw [hc0, map_zero, sub_zero, map_zero]; exact zero_lt_one
    · rw [← hc, hc0, map_zero, zero_mul, map_zero, zero_mul]
      unfold Lr.ev; simp
  · have : IsAlgClosed Ω := b.ok.1.1
    obtain ⟨E, hE⟩ := (PadicSections.V.CBaseT_base Ω F M.ff.1).2.2.1 a hc0
    refine ⟨a, ⋃ j, {z : Ω | ‖b.j z‖ < 1 ∧ E (X.Q j z) ≠ 0}, hc, Set.finite_iUnion fun j => finite_discPoints_divisor_ne_zero X E j, ?_⟩
    intro j z hz hzb
    have hE0 : E (X.Q j z) = 0 := by
      by_contra h; exact hz (Set.mem_iUnion.2 ⟨j, hzb, h⟩)
    exact exists_val_mul_ev_eq_ev hL1 X a E ⟨hc0, hE⟩ x2 x3 h2.1 h3.1 hc j hzb hE0

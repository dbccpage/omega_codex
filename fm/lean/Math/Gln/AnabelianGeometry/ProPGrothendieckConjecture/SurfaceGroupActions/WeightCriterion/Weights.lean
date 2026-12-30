import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
theorem exists_mem_pp_compl_and_mem_pp_compl (ev : PlaceValuesAndConjugacy) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (X : ClosedCurveField p) {t t' : X.Ω} {B B' : Set (Qb p)} (ht : Transcendental (Qb p) t) (ht' : Transcendental (Qb p) t')
    (hB : B.Finite) (hB' : B'.Finite) : ∃ V, V ∈ X.PP t Bᶜ ∧ V ∈ X.PP t' B'ᶜ := by
  obtain ⟨-, h1, h2⟩ := (ev p X hp).2 t ht
  have n : ∀ b, t' - X.c b ≠ 0 := fun b h => ht' (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap b)
  have e1 := (Filter.eventually_all_finite (hB'.insert 0)).2 fun b _ => h2 _ (n b)
  have e2 : ∀ᶠ z in Filter.cofinite, z ∉ B := hB.compl_mem_cofinite
  obtain ⟨z, z1, z2⟩ := (e1.and e2).exists
  obtain ⟨V, hV⟩ := (h1 z).1
  have m : t' ∈ V := by
    have := z1 0 (Set.mem_insert _ _) V hV
    rw [map_zero, sub_zero] at this
    exact (bas_inv_mem this).1
  refine ⟨V, ⟨hV.1, hV.2.1, by rw [show X.ev V t = z from hV.2.2]; exact z2⟩, hV.1, m, fun hb => ?_⟩
  exact (z1 _ (Set.mem_insert_of_mem _ hb) V hV).not_lt (bas_ev_spec ev hp hV.1 m)
theorem weightsSpreadOverPlaces_of_senOperatorWeightCriterion : PlaceValuesAndConjugacy → UnramifiedCoordinateExists → ShiftInvarianceOverLine → SystemsCocyclesSecondHomology → HomActionMatrixExists → SenOperatorWeightCriterion → WeightsSpreadOverPlaces := by
  intro ev pt wi sy ro se p _ Y Z W V hV V' hV' we O
  obtain ⟨h, x, hx⟩ := (sy p Y O).1 O.isOpen
  obtain ⟨U, T, ρ, r⟩ := ro p Y Z W O h x hx
  obtain ⟨w, w1, w2⟩ := (se p Y Z W O h x U T ρ hx r V hV).1.1 (we O)
  refine (se p Y Z W O h x U T ρ hx r V' hV').1.2 ⟨w, w1, ?_⟩
  have k : ∀ V ∈ W.P, ∃ t B, Transcendental (Qb p) t ∧ B.Finite ∧ V ∈ W.X.PP t Bᶜ ∧ ∀ A ∈ W.X.PP t Bᶜ, ∀ A' ∈ W.X.PP t Bᶜ, W.X.IsHodgeTateAtValuation ρ A w → W.X.IsHodgeTateAtValuation ρ A' w := by
    intro V hV
    obtain ⟨a, b⟩ := (W.plc V).1.1 hV
    obtain ⟨t, -, B, ht, hB, m, u⟩ := pt p W.X Y.odd _ W.D V (fg_adjoin_of_finite W.fin.1) W.fin.2.2 W.fin.2.1 a b
    refine ⟨t, B, ht, hB, m, fun A hA A' hA' => ((wi p W.X Y.odd _ T ρ t B r.1 ht hB ?_ A hA).2 A' hA').2 w⟩
    intro C hC s hs e
    exact r.2.2.2.2.1 C ((W.plc C).1.2 ⟨hC.1, (u C hC).1⟩) s (Fx_adjoin_Qb_eq_Fx_union_Cs W.S ▸ (u C hC).2 s hs e) e
  obtain ⟨t, B, ht, hB, m, u⟩ := k V hV
  obtain ⟨t', B', ht', hB', m', u'⟩ := k V' hV'
  obtain ⟨A, a, a'⟩ := exists_mem_pp_compl_and_mem_pp_compl ev Y.odd W.X ht ht' hB hB'
  exact u' A a' V' m' (u V m A a w2)
end ProPGrothendieck.SurfaceActionWeightCriterion

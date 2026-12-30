import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FunctionWithOnePole
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacyCriterion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.PoleCount
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.SeparatingElement

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {L : IntermediateField (Qb p) X.Ω} {V : X.ValuationRings}
theorem exists_gn_of_fg_of_ne_bot (fg : L.FG) (nb : L ≠ ⊥) : ∃ n, IsFunctionFieldOfGenus (Qb p) L n := by
  obtain ⟨x, x1, x2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 nb)
  have xt : Transcendental (Qb p) x := fun a => x2 (mem_bot.2 (isAlgebraic_Qb_iff_mem_Cs.1 a))
  have t : Transcendental (Qb p) (⟨x, x1⟩ : L) := fun h => xt (IntermediateField.isAlgebraic_iff.1 h)
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem X.dim L x1 xt).1 _ (mem_adjoin_simple_self _ _) t).2
  have := essFiniteType_iff.2 fg
  have : Algebra.EssFiniteType (Qb p)⟮(⟨x, x1⟩ : L)⟯ L := .of_comp (Qb p) _ _
  have : Module.Finite (Qb p)⟮(⟨x, x1⟩ : L)⟯ L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact SurfaceActionLimitTower.C.exists_gn_of_finrank_ne_zero t Module.finrank_pos.ne'
theorem exists_pole_iff_mem_orbit (fg : L.FG) (nb : L ≠ ⊥) (v : IsPlaceTrivialOnConstants ℚ_[p] V) : ∃ h ∈ L, ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → (h ∉ W ↔ ∃ s ∈ X.PointwiseFixingSubgroup L, s • V = W) := by
  obtain ⟨n, g⟩ := exists_gn_of_fg_of_ne_bot fg nb
  have := isAlgebraic_of_gn g
  obtain ⟨_, _, _, -⟩ := g
  obtain ⟨P, e⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) V).1 v
  obtain ⟨h, h1, -, h3⟩ := exists_single_pole_order_le_genus_add_one P
  refine ⟨h, h.2, fun W w => ?_⟩
  obtain ⟨Q, e'⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) W).1 w
  have k : (h : X.Ω) ∈ W ↔ h ∈ Q.1 := e' ▸ Iff.rfl
  rw [← comap_eq_comap_iff_exists_smul_eq, e, e', k, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord]
  refine ⟨fun o => by_contra fun q => o (h3 Q fun z => q (z ▸ rfl)), fun o => ?_⟩
  obtain rfl : Q = P := Subtype.ext o
  exact h1.not_ge
end
theorem pl_of_w0_kt : W0 → CurveGroupComparison → LargeValuesNearSinglePole := by
  intro _ _ p _ X _ L V fg nb v
  obtain ⟨h, m, H⟩ := exists_pole_iff_mem_orbit fg nb v
  refine ⟨h, m, H, fun u uL uV δ d0 => ?_⟩
  have hV : h ∉ V := (H V v).2 ⟨1, one_mem _, one_smul _ _⟩
  have ht : Transcendental (Qb p) h⁻¹ := fun a => by
    obtain ⟨z, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 a
    exact hV (by rw [← inv_inv h, ← e, ← map_inv₀]; exact c_mem_valuationSubring v _)
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt (Qb p) d0
  have E := eventually_norm_lt_one_of_vanishing_on_fibre ht v (inv_mem_and_ev_inv_eq_zero_of_notMem v hV).1 (f := X.c c⁻¹ * (u - X.c (X.ev V u))) fun s hs => by
    obtain ⟨s1, s2⟩ := mem_Fx_insert_Cs_iff.1 hs
    rw [map_inv₀, inv_inj] at s1
    obtain ⟨g, a, e⟩ := (H _ (Pl_smul_valuationSubring v s⁻¹)).1 (by rwa [mem_smul_valuationSubring_iff_inv_apply_mem, inv_inv, s1])
    have l := (valuation_smul_apply_lt_one_iff (s := g)).2 (valuation_sub_placeValue_lt_one v uV)
    rw [mem_Fx_iff_forall_apply_eq.1 a (u - X.c _) (sub_mem uL (L.algebraMap_mem _)), e, ← valuation_smul_apply_lt_one_iff (s := s), smul_inv_smul] at l
    have k := (V.valuation_le_one_iff _).1 l.le
    rw [map_mul, s2]
    exact ⟨mul_mem (c_mem_valuationSubring v _) k, (place_ev_c_mul v _ k).trans (by rw [(ev_eq_zero_iff_valuation_lt_one v k).2 l, mul_zero])⟩
  rw [(inv_mem_and_ev_inv_eq_zero_of_notMem v hV).2] at E
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 E
  refine ⟨ε⁻¹ + 1, fun W w b => ?_⟩
  have A : h⁻¹ ∈ W ∧ ‖X.ev W h⁻¹‖ < ε := by
    by_cases o : h ∈ W
    · have l : ε⁻¹ < ‖X.ev W h‖ := (lt_add_one _).trans_le (b o)
      have k := inv_mem_and_ev_inv w o (norm_pos_iff.1 ((inv_pos.2 e0).trans l))
      exact ⟨k.1, by rw [k.2, norm_inv]; exact inv_lt_of_inv_lt₀ e0 l⟩
    · exact ⟨(inv_mem_and_ev_inv_eq_zero_of_notMem w o).1, by rwa [(inv_mem_and_ev_inv_eq_zero_of_notMem w o).2, norm_zero]⟩
  obtain ⟨k, l⟩ := hε (y := X.ev W h⁻¹) (by rw [dist_zero_right]; exact A.2) W ⟨w, A.1, rfl⟩
  have k' := mul_mem (c_mem_valuationSubring w c) k
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (norm_pos_iff.1 c0), map_one, one_mul] at k'
  have uW : u ∈ W := by simpa using add_mem k' (c_mem_valuationSubring w (X.ev V u))
  rw [place_ev_c_mul w _ k', place_ev_sub w uW (c_mem_valuationSubring w _), placeValue_const w, norm_mul, norm_inv, inv_mul_lt_one₀ c0] at l
  exact ⟨uW, (l.trans c1).le⟩
end ProPGrothendieck.SurfaceActionWeightCriterion

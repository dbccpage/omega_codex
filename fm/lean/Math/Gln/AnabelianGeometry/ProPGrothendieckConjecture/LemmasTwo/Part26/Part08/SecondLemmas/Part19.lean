import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {u : F}
theorem exists_place_minpoly_coeff_mem (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) {a : F} (r : HasNoPoleOverDisc p u a) (i : ℕ) (z : Qb p) (hz : ‖z‖ ≤ 1) :
    ∃ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V ∧ V.valuation (u - algebraMap _ F z) < 1 ∧ ((minpoly (Qb p)⟮u⟯ a).coeff i : F) ∈ V := by
  let Ω := AlgebraicClosure F
  let j : F →ₐ[(Qb p)⟮u⟯] Ω := IsScalarTower.toAlgHom _ _ _
  have k : ∀ (ψ : F →ₐ[(Qb p)⟮u⟯] Ω) (c : Qb p), ψ (algebraMap _ F c) = algebraMap _ Ω c := fun ψ c => (ψ.restrictScalars (Qb p)).commutes c
  have k' : ∀ (ψ : F →ₐ[(Qb p)⟮u⟯] Ω) (c : Qb p), ψ (u - algebraMap _ F c) = j u - algebraMap _ Ω c := fun ψ c => by
    rw [map_sub, k]
    exact congrArg (· - _) (ψ.commutes (AdjoinSimple.gen _ u))
  have t' : Transcendental (Qb p) (j u) := (transcendental_algebraMap_iff (algebraMap F Ω).injective).2 t
  obtain ⟨V, v, lv⟩ := exists_place_valuation_sub_lt_one t' z
  have pl : ∀ ψ : F →ₐ[(Qb p)⟮u⟯] Ω, IsPlaceTrivialOnConstants (Qb p) (V.comap (ψ : F →+* Ω)) ∧ (V.comap (ψ : F →+* Ω)).valuation (u - algebraMap _ F z) < 1 := fun ψ => by
    have : (V.comap (ψ : F →+* Ω)).valuation (u - algebraMap _ F z) < 1 := (valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).2 (.inr fun o => ((valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).1 lv).elim (sub_algebraMap_ne_zero_of_transcendental t' z) fun q => q (by
      rw [← k' ψ, ← map_inv₀]; exact o))
    exact ⟨pl_of_valuation_lt_one (fun c => show ψ _ ∈ V from k ψ c ▸ v.2 _ (isAlgebraic_algebraMap c)) (sub_algebraMap_ne_zero_of_transcendental t z) this, this⟩
  exact ⟨_, (pl j).1, (pl j).2, minpoly_coeff_mem_of_forall_algHom_mem a V.toSubring (fun ψ => r _ z (pl ψ).1 hz (pl ψ).2) i⟩
theorem exists_value_norm_le_one_of_bounded (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) {G : AbsoluteValue F ℝ} (g : LiesOverDiscBoundary p G u) {f : F} (m : f ∈ (Qb p)⟮u⟯)
    (r : ∀ z : Qb p, ‖z‖ ≤ 1 → ∃ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V ∧ V.valuation (u - algebraMap _ F z) < 1 ∧ f ∈ V) (b : G f ≤ 1)
    {V : ValuationSubring F} {c : Qb p} (v : IsPlaceTrivialOnConstants (Qb p) V) (hc : ‖c‖ ≤ 1) (lc : V.valuation (u - algebraMap _ F c) < 1) : ∃ e : Qb p, ‖e‖ ≤ 1 ∧ V.valuation (f - algebraMap _ F e) < 1 := by
  obtain ⟨P, Q, q, e, z⟩ := exists_fraction_roots_outside_disc t m r
  have li : ∀ y : Qb p, V.valuation (u - algebraMap _ F y - algebraMap _ F (c - y)) < 1 := fun y => by rwa [(algebraMap (Qb p) F).map_sub, sub_sub_sub_cancel_right]
  have nc : ∀ y : Qb p, ‖c - y‖ = G (algebraMap _ F c - algebraMap _ F y) := fun y => by rw [← map_sub, g.1.2]
  obtain ⟨s, s1, s2⟩ := aeval_induction_on_roots (u := u) P (fun x => ∃ e : Qb p, V.valuation (x - algebraMap _ F e) < 1 ∧ ‖e‖ ≤ G x)
    (fun x y ⟨d, d1, d2⟩ ⟨e, e1, e2⟩ => ⟨d * e, SurfaceActionLimitTower.A.place_valuation_mul_sub_lt_one v d1 e1, by rw [norm_mul, map_mul]; exact mul_le_mul d2 e2 (norm_nonneg _) (G.nonneg _)⟩)
    (fun d => ⟨d, by simp, (g.1.2 d).ge⟩) fun y _ => ⟨c - y, li y, by
      rw [nc, g.2]
      exact (abs_sub_le_max_norm (u := algebraMap _ F c) g.1 y).trans (max_le_max (by rw [g.1.2]; exact hc) le_rfl)⟩
  obtain ⟨o, o1, o2⟩ := aeval_induction_on_roots (u := u) Q (fun x => ∃ e : Qb p, V.valuation (x - algebraMap _ F e) < 1 ∧ ‖e‖ = G x)
    (fun x y ⟨d, d1, d2⟩ ⟨e, e1, e2⟩ => ⟨d * e, SurfaceActionLimitTower.A.place_valuation_mul_sub_lt_one v d1 e1, by rw [norm_mul, map_mul, d2, e2]⟩)
    (fun d => ⟨d, by simp, (g.1.2 d).symm⟩) fun y hy => ⟨c - y, li y, by
      rw [nc, g.2, abs_sub_eq_norm_of_lt (u := algebraMap _ F c) g.1 (by rw [g.1.2]; exact hc.trans_lt (z y hy)), max_eq_right (z y hy).le]⟩
  have Q0 : aeval u Q ≠ 0 := fun h => q (transcendental_iff.1 t Q h)
  have o0 : o ≠ 0 := fun h => by rw [h, norm_zero] at o2; exact Q0 (G.eq_zero.1 o2.symm)
  have nq : ¬ V.valuation (aeval u Q) < 1 := fun h => o0 (SurfaceActionLimitTower.A.place_residue_unique v o1 (by simpa using h))
  have iq : (aeval u Q)⁻¹ ∈ V := not_not.1 (not_or.1 ((valuation_lt_one_iff_eq_zero_or_inv_notMem V _).not.1 nq)).2
  have fV : f ∈ V := by rw [(eq_mul_inv_iff_mul_eq₀ Q0).2 e]; exact mul_mem (SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ v s1) iq
  obtain ⟨d, hd⟩ := SurfaceActionLimitTower.A.place_exists_residue u v fV
  have ds : d * o = s := SurfaceActionLimitTower.A.place_residue_unique v (e ▸ SurfaceActionLimitTower.A.place_valuation_mul_sub_lt_one v hd o1) s1
  refine ⟨d, ?_, hd⟩
  rw [eq_div_of_mul_eq o0 ds, norm_div, o2, div_le_one (G.pos Q0)]
  calc ‖s‖ ≤ G (aeval u P) := s2
    _ = G f * G (aeval u Q) := by rw [← e, map_mul]
    _ ≤ G (aeval u Q) := mul_le_of_le_one_left (G.nonneg _) b
theorem discPointValues_holds : DiscPointValues := by
  intro p _ F _ _ u L t al _ _ a ⟨_, r, b⟩ V c v hc lc
  obtain ⟨G, g⟩ := exists_gs_of_transcendental t al
  obtain ⟨φ, hφ⟩ := SurfaceActionLimitTower.A.place_exists_residue_hom u v
  have co : ∀ i, ∃ e : Qb p, ‖e‖ ≤ 1 ∧ V.valuation (((minpoly (Qb p)⟮u⟯ a).coeff i : F) - algebraMap _ F e) < 1 := fun i =>
    exists_value_norm_le_one_of_bounded t al g ((minpoly (Qb p)⟮u⟯ a).coeff i).2 (exists_place_minpoly_coeff_mem t al r i) (abs_minpoly_coeff_le_one t al g.1 (valuation_gaussParameter_eq_one g).le r b i) v hc lc
  have mo := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := (Qb p)⟮u⟯) a)).map (algebraMap (Qb p)⟮u⟯ F)
  obtain ⟨q, e, -, mq⟩ := lifts_and_natDegree_eq_and_monic (f := V.subtype) (p := (minpoly (Qb p)⟮u⟯ a).map (algebraMap _ F))
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ v (co i).choose_spec.2⟩, by rw [coeff_map]; rfl⟩) mo
  have aV : a ∈ V := r V c v hc lc
  have rt : q.eval (⟨a, aV⟩ : V) = 0 := V.subtype_injective (by
    rw [← eval₂_at_apply, ← eval_map, e, map_zero]
    exact (eval_map_algebraMap _ _).trans (minpoly.aeval _ a))
  have rφ : (q.map φ).eval (φ ⟨a, aV⟩) = 0 := by rw [eval_map, eval₂_at_apply, rt, map_zero]
  obtain ⟨q', e', -, mq'⟩ := lifts_and_natDegree_eq_and_monic (f := (unitBallValuationSubring₂ p).subtype) (p := q.map φ)
    ((lifts_iff_coeff_lifts _).2 fun i => by
      obtain ⟨d, d1, d2⟩ := co i
      have := hφ (q.coeff i)
      rw [show ((q.coeff i : V) : F) = ((minpoly (Qb p)⟮u⟯ a).coeff i : F) from (coeff_map V.subtype i).symm.trans (by rw [e, coeff_map]; rfl)] at this
      exact ⟨⟨d, mem_unitBallValuationSubring_iff.2 d1⟩, by rw [coeff_map]; exact SurfaceActionLimitTower.A.place_residue_unique v d2 this⟩) (mq.map φ)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral (unitBallValuationSubring₂ p) (φ ⟨a, aV⟩) from ⟨q', mq', by
    rw [← eval_map]
    exact (congrArg (eval _) e').trans rφ⟩)
  exact ⟨φ ⟨a, aV⟩, hy ▸ mem_unitBallValuationSubring_iff.1 y.2, hφ ⟨a, aV⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.H

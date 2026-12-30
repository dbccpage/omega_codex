import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part09

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections.B PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {L : IntermediateField K F}
theorem finrank_adjoin_eq_relfinrank (t : L) : Module.finrank K⟮t⟯ L = relfinrank K⟮t.1⟯ L := by
  rw [← relfinrank_top_right, ← relfinrank_map_map _ _ L.val, adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val]; rfl
theorem curve_adjoin_restrictScalars [IsAlgClosed K] (cv : ProPGrothendieck.Cv L ∅) (y : F) : ProPGrothendieck.Cv (L⟮y⟯.restrictScalars K) ∅ := by
  have := cv.2.2.2.1
  refine ⟨?_, ?_, eq_bot_of_isAlgClosed_of_isAlgebraic _, (show Algebra.IsAlgebraic L⟮y⟯ F from .tower_top (K := L) _), Set.finite_empty⟩
  · rw [restrictScalars_adjoin_eq_sup]; exact fg_sup cv.1 (fg_adjoin_of_finite (Set.finite_singleton y))
  exact (trdeg_add_eq K L (A := L⟮y⟯)).symm.trans (by rw [cv.2.1, trdeg_eq_zero, add_zero])
theorem comap_valuationSubring_ne_top_of_isAlgebraic (al : Algebra.IsAlgebraic L F) {V : ValuationSubring F} (n : V ≠ ⊤) : V.comap (algebraMap L F) ≠ ⊤ := fun e => n (top_unique fun y _ => by
  obtain ⟨q, q1, q2⟩ := Algebra.IsIntegral.isIntegral (R := L) y
  exact (IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral V y from ⟨q.map ((algebraMap L F).codRestrict V fun a => e.ge (trivial : a ∈ ⊤)), q1.map _, by rw [Polynomial.eval₂_map]; exact q2⟩)).elim fun v u => u ▸ v.2)
theorem finrank_adjoin_root_and_relfinrank_eq_mul {q : ℕ} (hq : q.Prime) {f : L} (n : ∀ h, h ^ q ≠ f) {y : F} (e : y ^ q = f) : Module.finrank L L⟮y⟯ = q ∧ ∀ t ∈ L, relfinrank K⟮t⟯ (L⟮y⟯.restrictScalars K) = q * relfinrank K⟮t⟯ L := by
  have z : Polynomial.aeval y (Polynomial.X ^ q - Polynomial.C f) = 0 := by simp [e]
  have m := Polynomial.monic_X_pow_sub_C f hq.ne_zero
  have d : Module.finrank L L⟮y⟯ = q := by rw [adjoin.finrank ⟨_, m, z⟩, ← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hq n) z m, Polynomial.natDegree_X_pow_sub_C]
  have le : L ≤ L⟮y⟯.restrictScalars K := fun a o => L⟮y⟯.algebraMap_mem ⟨a, o⟩
  exact ⟨d, fun t o => by rw [← relfinrank_mul_relfinrank (adjoin_simple_le_iff.2 o) le, relfinrank_eq_finrank_of_le le, mul_comm]; exact congrArg (· * _) d⟩
end
theorem placeModelReduction_aux_of_sublemmas (a2 : A2) (b1 : B1) (c2 : C2) (d1 : D1) (d3 : D3) : ProPGrothendieck.MotivicMarkedExtensions.T1.K.FixedClassesGiveGoodModel := by
  intro p _ F _ _ _ L l l' t m cv tr hl hl' n n' b b' fx fy
  obtain ⟨κ, _, β, bj⟩ := exists_bs_j_eq_algebraMap p
  have nj : ∀ c, ‖β.j c‖ = ‖c‖ := fun c => by rw [bj]; exact PadicComplex.norm_extends p c
  have T : ∀ (Y : IntermediateField (Qb p) F) q, t ∈ Y → ProPGrothendieck.Cv Y ∅ → q.Prime → q ≠ p → relfinrank (Qb p)⟮t⟯ Y < q → ProPGrothendieck.MotivicMarkedExtensions.T1.K.DeepMembersAreFixed Y q → Tr β Y := fun Y q o c hq u d x => by
    obtain ⟨M, e, -⟩ := ((hM0 p (Qb p) Y).2 κ β).2.2 ⟨t, o⟩ (isFunField_of_cv_empty c) fun a => tr (isAlgebraic_iff.1 a)
    exact b1 p _ κ Y β M q hq u (by rw [e, finrank_adjoin_eq_relfinrank]; exact d) (a2 p κ F β Y nj c q x)
  have T0 := T L l m cv hl n b fx
  obtain ⟨M, i, g⟩ := c2 p _ κ L β T0.choose l hl n (a2 p κ F β L nj cv l fx) T0 fun f ⟨D, f0, dv⟩ u => by
    obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (f : F) hl.pos
    obtain ⟨d, r⟩ := finrank_adjoin_root_and_relfinrank_eq_mul hl u e
    have := cv.2.2.2.1
    refine ⟨L⟮y⟯, _, _, _, inferInstance, ⟨AdjoinSimple.gen L y, f, D, Subtype.ext e, dv, (adjoin.powerBasis (Algebra.IsIntegral.isIntegral y)).adjoin_gen_eq_top, d⟩, rfl,
      T _ l' (L⟮y⟯.algebraMap_mem ⟨t, m⟩) (curve_adjoin_restrictScalars cv y) hl' n' (r t m ▸ b') ?_⟩
    rw [restrictScalars_adjoin_eq_sup]
    refine fy y (e ▸ ⟨f.2, fun o => f0 (Subtype.ext o), fun V v => ?_⟩)
    let W : HPlace (Qb p) L := ⟨V.comap (algebraMap L F), fun c => v.2 _ (isAlgebraic_algebraMap c), comap_valuationSubring_ne_top_of_isAlgebraic this v.1⟩
    obtain ⟨s, us⟩ := (curveLemma_CI1_Base _ L (isFunField_of_cv_empty cv)).2.1 W
    refine ⟨(s ^ D W : L), Subtype.prop _, ?_⟩
    have q := dv W s us
    rw [Finsupp.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast, ← map_zpow₀, ← map_pow] at q
    rw [← map_pow]
    exact (valuation_isEquiv_comap_of_mem_iff (e := algebraMap L F) (U := W.1) (V := V) fun _ => Iff.rfl).val_eq.1 q
  obtain ⟨M', i', g', o, s⟩ := d1 p _ κ L β M i g
  exact ⟨_, d3 p κ F β L nj cv M' i' g' o s⟩
end ProPGrothendieck.PlaceModelReduction.L.K

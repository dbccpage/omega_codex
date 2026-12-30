import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y)
theorem continuous_action_kappa (e : Z.E) : Continuous (Z.κ e) := by
  rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff]
  simp only [Function.comp_def, (Z.inn e _).1]
  have := Z.con.1
  fun_prop
theorem kappa_j_eq_inner_aut (q : Y.Q) : Z.κ (Z.j q) = MulAut.conj q := MulEquiv.ext fun x => Z.con.2.1 (by simp [(Z.inn _ _).1])
variable {Z}
theorem h2_mul_of_h2_of_h2 {e e' : Z.E} (h : Z.H2 e) (h' : Z.H2 e') : Z.H2 (e * e') := fun l m hl hm => by
  have k : ∀ l : Y.Q → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ fun z => l (Z.κ e z) := fun l hl =>
    ⟨hl.1.comp (continuous_action_kappa Z e).continuousOn fun _ _ => trivial, fun x _ y _ => by simp only [map_mul]; exact hl.2 _ trivial _ trivial⟩
  have := h' _ _ (k l hl) (k m hm)
  rw [h l m hl hm] at this
  simp only [map_mul, MulAut.mul_apply, Units.val_mul]
  rw [this]; ring
def signSubgroup (ε : Z.E →* ℤˣ) (r : Qb p) : Subgroup Z.E where
  carrier := {e | Z.pr e r = ((ε e : ℤ) : Qb p) * r}
  one_mem' := by simp
  mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
    show _ = _
    simp only [map_mul, AlgEquiv.mul_apply, hb, ha, map_intCast, Units.val_mul, Int.cast_mul]; ring
  inv_mem' := fun {a} (ha : _ = _) => by
    show _ = _
    apply (Z.pr a).injective
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, map_mul, map_intCast, ha, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, ← map_mul]
    simp
theorem units_eq_one_of_eq_mul_self {u : ℤˣ} {r : Qb p} (hr : r ≠ 0) (h : r = ((u : ℤ) : Qb p) * r) : u = 1 := by
  have : ((u : ℤ) : Qb p) = 1 := mul_right_cancel₀ hr (by rw [one_mul]; exact h.symm)
  exact Units.ext (Int.cast_eq_one.1 this)
theorem galois_apply_eq_or_eq_neg_of_sq {r : Qb p} {c : ℚ_[p]} (h : r ^ 2 = algebraMap _ _ c) (σ : padicAbsGaloisGroup p) : σ r = r ∨ σ r = -r :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, h, AlgEquiv.commutes])
theorem h2_of_mem_signSubgroup (cb : CurveChangeOfConstants) (cu : CurveFibreComparison) (cw : CurveFibreWeights) {ε : Z.E →* ℤˣ} (T : IsQuadraticTwist Z ε) {r : Qb p} {c : ℚ_[p]} (hr : r ≠ 0) (h : r ^ 2 = algebraMap _ _ c) :
    ∀ e ∈ signSubgroup ε r, Z.H2 e := by
  obtain ⟨t1, t2, t3, t4, -⟩ := T
  have lo : Z.Lo (signSubgroup ε r) := by
    refine ⟨Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      (IsOpen.mem_nhds (((isOpen_discrete {1}).preimage t1).inter
        ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) r).preimage Z.con.2.2)) ⟨by simp, by simp⟩) ?_)), ?_, ?_, ?_⟩
    · rintro e ⟨h1 : ε e = 1, h2 : Z.pr e r = r⟩
      show _ = _
      simp [h1, h2]
    · rw [← t3]
      intro e he
      obtain ⟨h1 : Z.pr e = 1, h2 : ε e = 1⟩ := Prod.ext_iff.1 he
      show _ = _
      simp [h1, h2]
    · convert isOpen_univ
      refine Set.eq_univ_of_forall fun σ => ?_
      obtain ⟨u, hu⟩ : ∃ u : ℤˣ, σ r = ((u : ℤ) : Qb p) * r := (galois_apply_eq_or_eq_neg_of_sq h σ).elim (fun k => ⟨1, by simpa using k⟩) fun k => ⟨-1, by simpa using k⟩
      obtain ⟨e, he⟩ := t2 (σ, u)
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact ⟨e, hu, rfl⟩
    · intro e (he : _ = _) h1
      rw [h1] at he
      obtain ⟨q, rfl⟩ : e ∈ Z.j.range := t3 ▸ Prod.ext h1 (units_eq_one_of_eq_mul_self hr he)
      exact ⟨q, kappa_j_eq_inner_aut Z q⟩
  refine (cw p Y Z _ lo (cu p Y Z _ lo ℚ_[p]⟮r⟯ (adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral r))
    (cb p Y.Q ℚ_[p] (Qb p) _ (Qb p) (algebraMap _ _) (RingEquiv.refl _) _ _ (fun _ => rfl) ?_ t4))).2.2
  rintro σ σ' c k ⟨e, he : _ = _, h1, h2⟩
  refine ⟨e, units_eq_one_of_eq_mul_self hr ?_, AlgEquiv.ext fun y => (k y).trans (congrFun h1 y), h2⟩
  rw [← he, ← h1]
  exact (σ'.commutes ⟨r, mem_adjoin_simple_self _ r⟩).symm
end

theorem exists_sqrt_prime_and_galois_neg (p : ℕ) [hp : Fact p.Prime] : ∃ (r : Qb p) (σ : padicAbsGaloisGroup p), r ≠ 0 ∧ r ^ 2 = algebraMap _ _ (p : ℚ_[p]) ∧ σ r = -r := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ_[p] (Qb p) p) two_pos
  have h0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have : IsGalois ℚ_[p] (Qb p) := {}
  have : ¬ ∀ σ : padicAbsGaloisGroup p, σ r = r := fun h => by
    obtain ⟨x, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r).2 h
    rw [← map_pow] at hr
    have := congrArg Padic.valuation ((algebraMap ℚ_[p] (Qb p)).injective hr)
    rw [Padic.valuation_pow, Padic.valuation_p] at this
    omega
  obtain ⟨σ, hσ⟩ := not_forall.1 this
  exact ⟨r, σ, fun h => hσ (by simp [h]), hr, (galois_apply_eq_or_eq_neg_of_sq hr σ).resolve_left hσ⟩

theorem lb_TH : CurveChangeOfConstants → CurveFibreComparison → CurveFibreWeights → TwistCyclotomicOnHomology := by
  intro cb cu cw p _ Y Z ε T e
  obtain ⟨r, σ, h0, hr, hσ⟩ := exists_sqrt_prime_and_galois_neg p
  have H1 : ∀ e, ε e = 1 → Z.H2 e := fun e he => h2_of_mem_signSubgroup cb cu cw T (c := 1) one_ne_zero (by simp) e (show _ = _ by simp [he])
  have H2 := h2_of_mem_signSubgroup cb cu cw T h0 hr
  rcases Int.units_eq_one_or (ε e) with h | h
  · exact H1 e h
  obtain ⟨d, hd⟩ := T.2.1 (σ, -1)
  obtain ⟨d1 : Z.pr d = σ, d2 : ε d = -1⟩ := Prod.ext_iff.1 hd
  have := h2_mul_of_h2_of_h2 (H2 d (show _ = _ by simp [d1, d2, hσ])) (H1 (d⁻¹ * e) (by simp [h, d2]))
  rwa [mul_inv_cancel_left] at this
end ProPGrothendieck.SurfaceActionWeightCriterion

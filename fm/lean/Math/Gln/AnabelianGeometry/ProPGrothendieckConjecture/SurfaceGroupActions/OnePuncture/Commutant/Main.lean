import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Commutant.GrowthBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Commutant.ScalarCriterion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.ScalarCommutant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.IdentityTheorem

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.B (ConvergesOnOpenPolydisc₄ openPolydiscSubalgebra polydiscEvalAlgHom polydiscEval₂ hasSum_polydiscEval gw_of_norm_coeff_le_one continuous_polydiscEval_family eq_zero_of_polydiscEval_eq_zero_near polydiscEval_mul polydiscEval_add polydiscEval_C polydiscEval_zero polydiscEval_one monomialValue₂)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ : Type}
variable [Finite σ] {V : Subgroup X.Q} {y : σ → V} {ch ch' : V →* PS p σ} {c c' : σ → V → PS p σ}
theorem Gw_mt_and_eval_mt_eq (u : IsUniversalCharacterData y ch c) {T} (o : EvOp T) (l k) : ConvergesOnOpenPolydisc₄ (mt y c T l k) ∧ ∀ t : σ → ℂ_[p], (∀ i, ‖t i‖ < 1) → polydiscEval₂ (mt y c T l k) t = T (ex V fun v => polydiscEval₂ (c k v) t) (y l) := by
  have g : hasAnalyticCoeffBounds fun q I => ex V (fun v => c k v I) q := fun r a b => let ⟨M, δ, d, e⟩ := u.exists_An_cocycle_coeff_growth r a b; ⟨M, δ, d, e k⟩
  refine ⟨(g.op o).gw _, fun t h => ((continuous_and_hasSum_operator_key g h fun q => ?_).2 T o _).tsum_eq⟩
  by_cases z : q ∈ V
  · simp only [ex, dif_pos z]; exact hasSum_polydiscEval (gw_of_norm_coeff_le_one fun I => (u.norm_character_cocycle_coeff_le_one _ I).2 k) h
  · simpa only [ex, dif_neg z, zero_mul] using hasSum_zero
theorem eval_universal_character_generator (u : IsUniversalCharacterData y ch c) {t : σ → ℂ_[p]} (h : ∀ i, ‖t i‖ < 1) (i) : polydiscEval₂ (ch (y i)) t = ch (y i) 0 + t i := by
  classical
  have e : ∀ I, (MvPowerSeries.X i : PS p σ) I = _ := fun I => MvPowerSeries.coeff_X I i
  conv_lhs => rw [u.2.2.1, polydiscEval_add (B.gw_C _) (gw_of_norm_coeff_le_one fun I => by rw [e]; split_ifs <;> simp) h, polydiscEval_C, polydiscEval₂, tsum_eq_single (.single i 1) fun I z => by rw [e, if_neg z, zero_mul]]
  simp [e, monomialValue₂]
theorem eval_character_cocycle_eq_of_shift (u : IsUniversalCharacterData y ch c) (u' : IsUniversalCharacterData y ch' c') {t t' : σ → ℂ_[p]} (h : ∀ i, ‖t i‖ < 1) (h' : ∀ i, ‖t' i‖ < 1) (e : ∀ i, ch (y i) 0 + t i = ch' (y i) 0 + t' i) (k v) :
    polydiscEval₂ (ch v) t = polydiscEval₂ (ch' v) t' ∧ polydiscEval₂ (c k v) t = polydiscEval₂ (c' k v) t' := by
  have a := fun v => gw_of_norm_coeff_le_one fun I => (u.norm_character_cocycle_coeff_le_one v I).1
  have a' := fun v => gw_of_norm_coeff_le_one fun I => (u'.norm_character_cocycle_coeff_le_one v I).1
  have b := fun v => gw_of_norm_coeff_le_one fun I => (u.norm_character_cocycle_coeff_le_one v I).2 k
  have b' := fun v => gw_of_norm_coeff_le_one fun I => (u'.norm_character_cocycle_coeff_le_one v I).2 k
  refine u.mem_closed_submonoid_of_generators ⟨⟨{v | polydiscEval₂ (ch v) t = polydiscEval₂ (ch' v) t' ∧ polydiscEval₂ (c k v) t = polydiscEval₂ (c' k v) t'}, fun {v w} r s => ⟨?_, ?_⟩⟩, by simp [polydiscEval_one, polydiscEval_zero, u.universal_cocycle_apply_one, u'.universal_cocycle_apply_one]⟩
    ((isClosed_eq (continuous_polydiscEval_family (fun v I => (u.norm_character_cocycle_coeff_le_one v I).1) (fun I => (u.2.2.2.1 I).1) h) (continuous_polydiscEval_family (fun v I => (u'.norm_character_cocycle_coeff_le_one v I).1) (fun I => (u'.2.2.2.1 I).1) h')).inter
      (isClosed_eq (continuous_polydiscEval_family (fun v I => (u.norm_character_cocycle_coeff_le_one v I).2 k) (fun I => (u.2.2.2.1 I).2 k) h) (continuous_polydiscEval_family (fun v I => (u'.norm_character_cocycle_coeff_le_one v I).2 k) (fun I => (u'.2.2.2.1 I).2 k) h'))) (fun i => ⟨?_, ?_⟩) v
  · rw [map_mul, map_mul, polydiscEval_mul (a _) (a _) h, polydiscEval_mul (a' _) (a' _) h', r.1, s.1]
  · rw [(u.2.2.2.2.2 k).1, (u'.2.2.2.2.2 k).1, polydiscEval_add (b _) (B.gw_mul₂ (a _) (b _)) h, polydiscEval_add (b' _) (B.gw_mul₂ (a' _) (b' _)) h',
      polydiscEval_mul (a _) (b _) h, polydiscEval_mul (a' _) (b' _) h', r.1, r.2, s.2]
  · rw [eval_universal_character_generator u h, eval_universal_character_generator u' h', e]
  · rw [(u.2.2.2.2.2 k).2, (u'.2.2.2.2.2 k).2]
    split_ifs <;> simp only [polydiscEval_one, polydiscEval_zero]
theorem norm_add_sub_lt_one_of_near_one {a a' s : ℂ_[p]} (h : ‖a - 1‖ < 1) (h' : ‖a' - 1‖ < 1) (k : ‖s‖ < 1) : ‖a' + s - a‖ < 1 :=
  (congrArg norm (by ring)).trans_lt ((A.padicComplex_norm_sub_le_of_le₂ (IsUltrametricDist.norm_add_le_max (a' - 1) s |>.trans (le_max_left _ _)) (le_max_right _ ‖a - 1‖)).trans_lt (max_lt (max_lt h' k) h))
theorem onePunctureCommutant_RC_of_AN_K0 : LogarithmConvergenceBounds₂ → K0 → CommutantIndependentOfCentre := fun an _ p _ X σ _ V y ch ch' c c' u u' h => by
  classical
  let R : Subring (openPolydiscSubalgebra p σ × openPolydiscSubalgebra p σ) := ⨅ (t) (t') (h) (h') (_ : ∀ i, ch (y i) 0 + t i = ch' (y i) 0 + t' i),
    ((polydiscEvalAlgHom t h).toRingHom.comp (.fst _ _)).eqLocus ((polydiscEvalAlgHom t' h').toRingHom.comp (.snd _ _))
  have m : ∀ x, x ∈ R ↔ ∀ t t' : σ → ℂ_[p], (∀ i, ‖t i‖ < 1) → (∀ i, ‖t' i‖ < 1) → (∀ i, ch (y i) 0 + t i = ch' (y i) 0 + t' i) → polydiscEval₂ x.1.1 t = polydiscEval₂ x.2.1 t' := fun x => by
    simp only [R, Subring.mem_iInf]; rfl
  let φ : R →+* PS p σ := (openPolydiscSubalgebra p σ).val.toRingHom.comp ((RingHom.fst _ _).comp R.subtype)
  let ψ : R →+* PS p σ := (openPolydiscSubalgebra p σ).val.toRingHom.comp ((RingHom.snd _ _).comp R.subtype)
  have i : Function.Injective φ := (injective_iff_map_eq_zero _).2 fun x (z : x.1.1.1 = 0) => Subtype.ext (Prod.ext (Subtype.ext z) (Subtype.ext (eq_zero_of_polydiscEval_eq_zero_near x.1.2.2 (t := 0) (by simp) zero_lt_one fun s k => by
    rw [← (m _).1 x.2 _ s (fun i => norm_add_sub_lt_one_of_near_one (u.norm_character_constantCoeff_sub_one_lt (y i)) (u'.norm_character_constantCoeff_sub_one_lt (y i)) (k i).2) (fun i => (k i).2) fun i => by ring, z, polydiscEval_zero])))
  have j : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun x (z : x.1.2.1 = 0) => Subtype.ext (Prod.ext (Subtype.ext (eq_zero_of_polydiscEval_eq_zero_near x.1.1.2 (t := 0) (by simp) zero_lt_one fun s k => by
    rw [(m _).1 x.2 s _ (fun i => (k i).2) (fun i => norm_add_sub_lt_one_of_near_one (u'.norm_character_constantCoeff_sub_one_lt (y i)) (u.norm_character_constantCoeff_sub_one_lt (y i)) (k i).2) fun i => by ring, z, polydiscEval_zero])) (Subtype.ext z))
  let b : σ → R := fun l => ⟨(⟨ch (y l), gw_of_norm_coeff_le_one fun I => (u.norm_character_cocycle_coeff_le_one _ I).1⟩, ⟨ch' (y l), gw_of_norm_coeff_le_one fun I => (u'.norm_character_cocycle_coeff_le_one _ I).1⟩), (m _).2 fun t t' h h' e => (eval_character_cocycle_eq_of_shift u u' h h' e l _).1⟩ - 1
  let M : {w : WordCombination X // ∀ f, C.IsZeroExtendedHom V f → ev w f = 0} → Matrix σ σ R := fun w => of fun l k => ⟨(⟨_, (Gw_mt_and_eval_mt_eq u (ev_ev an w.1) l k).1⟩, ⟨_, (Gw_mt_and_eval_mt_eq u' (ev_ev an w.1) l k).1⟩), (m _).2 fun t t' h h' e =>
    ((Gw_mt_and_eval_mt_eq u (ev_ev an w.1) l k).2 t h).trans (.trans (by rw [funext fun v => (eval_character_cocycle_eq_of_shift u u' h h' e k v).2]) ((Gw_mt_and_eval_mt_eq u' (ev_ev an w.1) l k).2 t' h').symm)⟩
  intro Z r s
  have : IsDomain (PS p σ) := NoZeroDivisors.to_isDomain _
  obtain ⟨s, t, s0, a⟩ := (@exists_smul_sub_scalar_of_commutators _ _ _ _ b _ _ M _ _ ψ.toAlgebra _ (ColumnsAreCoboundaryMultiples y ch') (fun _ => rfl) fun _ => .rfl).1 (@wedgeSolutionsProportional_transfer _ _ _ _ b _ _ M _ _ _ φ.toAlgebra _ ψ.toAlgebra _ _
    ((@faithfulSMul_iff_algebraMap_injective _ _ _ _ φ.toAlgebra).2 i) ((@faithfulSMul_iff_algebraMap_injective _ _ _ _ ψ.toAlgebra).2 j)
    ((@exists_smul_sub_scalar_of_commutators _ _ _ _ b _ _ M _ _ φ.toAlgebra _ (ColumnsAreCoboundaryMultiples y ch) (fun _ => rfl) fun _ => .rfl).2 fun Z r s => let ⟨n, t, a, e⟩ := h Z r fun w a => s ⟨w, a⟩
      ⟨n, t, fun z => a (by simpa using congrArg MvPowerSeries.constantCoeff z), by rwa [Nat.cast_smul_eq_nsmul]⟩)) Z r fun w => s w.1 w.2
  exact (u'.exists_Bo_sub_scalar_of_smul s0 a).elim fun t a => ⟨1, t, one_ne_zero, by rwa [one_smul]⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K

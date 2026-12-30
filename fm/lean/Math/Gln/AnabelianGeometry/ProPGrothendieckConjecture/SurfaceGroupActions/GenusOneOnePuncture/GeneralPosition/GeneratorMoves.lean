import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Rank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Part04

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.B hiding CupProductAlgebra HasTwoMinors GoodnessMinorCriterion LevelCommutatorInner StableLevelsAndProductFunctions ForAllSurfaceMatrixTuples
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)} (M : OnePunctureMarking X)
attribute [local instance] gc_dom
variable (ρ) in
def derivationGeneratorValues : repDerivations ρ →ₗ[PS p σ] M.C.I → Matrix n n (PS p σ) := LinearMap.funLeft _ _ M.z ∘ₗ (repDerivations ρ).subtype
theorem derivation_relation_eq_zero_iff_mem_ker (D : repDerivations ρ) : D.1 M.x = 0 ↔ derivationGeneratorValues ρ M D ∈ (relationLinearisationMap lk (ρ.toHomUnits ∘ M.z ∘ .inl) (ρ.toHomUnits ∘ M.z ∘ .inr)).ker := by
  have := onePunctureFamilies_DX_holds _ n _ _ (M.z ∘ .inl) (M.z ∘ .inr) ρ D D.2.2
  rw [Sum.elim_comp_inl_inr] at this
  rw [OnePunctureMarking.x, M.lop.1]
  exact (Eq.congr_left this).trans (ρ.toHomUnits _).mul_left_eq_zero
variable [Nonempty n] [Finite σ]
theorem derivationGeneratorValues_bijective (f : IsIntegralFamily₂ ρ) : Function.Bijective (derivationGeneratorValues ρ M) := (Function.bijective_iff_existsUnique _).2 fun ξ =>
  let ⟨D, a, b⟩ := derivation_with_given_values p X σ n ρ f (ξ ∘ M.e.symm)
  ⟨⟨D, a.1⟩, (M.e.eq_comp_symm _ _).1 a.2, fun E c => Subtype.ext (b _ ⟨E.2, (M.e.eq_comp_symm _ _).2 c⟩)⟩
omit [Nonempty n] in
theorem exists_scalar_derivation_generator_eq (f : IsIntegralFamily₂ ρ) (r : M.C.I → PS p σ) : ∃ t : X.Q → PS p σ, (IsFamilyDerivation ρ fun y => t y • ρ y) ∧ ∀ m, t (M.z m) = r m := by
  obtain ⟨⟨D, a, b⟩, c⟩ := (derivationGeneratorValues_bijective (ρ := (1 : X.Q →* Matrix Unit Unit (PS p σ))) M fun k l I => ⟨continuous_const, fun q => ⟨by
    show ‖MvPowerSeries.coeff I (1 : PS p σ)‖ ≤ 1
    classical rw [MvPowerSeries.coeff_one]; split_ifs <;> simp, by rw [MonoidHom.one_apply, sub_self]; exact norm_zero.trans_lt one_pos⟩⟩).2 fun m _ _ => r m
  exact ⟨fun y => D y () (), ⟨continuous_seriesMatrix_iff_coeff.2 (((continuous_seriesMatrix_iff_coeff.1 a).matrix_elem _ _).smul (continuous_seriesMatrix_iff_coeff.1 fun k l I => (f k l I).1)), fun x y => by simp [b, add_smul]⟩, fun m => congrFun₃ c m () ()⟩
theorem exists_linear_differential_vanishing_on_inner (f : IsIntegralFamily₂ ρ) : ∃ Φ : repDerivations ρ →ₗ[PS p σ] WordCombination X × WordCombination X → PS p σ, (∀ D w, Φ D w = M.dF ρ w.1 w.2 D) ∧ (innerRepDerivation f).range ≤ Φ.ker := by
  have rp := integralFamily_mem_evM (unipotentFunctions_RP_of_AN an_holds₄) f
  choose L e using fun w : WordCombination X => (ev_ev an_holds₄ w).exists_linearMap_cw_eq_evL (σ := σ) (n := n)
  have c := fun w : WordCombination X × WordCombination X => ((onePunctureFamilies_CK_holds _ n M.C.g).2 (ρ ∘ M.z) (cw (ev w.1) ρ ∘ M.z) (cw (ev w.2) ρ ∘ M.z) fun i => (ρ.toHomUnits _).isUnit).2.2.2.2.2
  let R w : repDerivations ρ →ₗ[PS p σ] M.C.I → Matrix n n (PS p σ) := LinearMap.funLeft _ _ M.z ∘ₗ evL (L w) ∘ₗ (repDerivations ρ).subtype
  refine ⟨.pi fun w => IsLinearMap.mk' _ (c w).1 ∘ₗ .pi ![derivationGeneratorValues ρ M, R w.1, R w.2], fun D w => ?_, ?_⟩
  · rw [OnePunctureMarking.dF, (e _ _ (rp.2 _ D.2)).1, (e _ _ (rp.2 _ D.2)).1]
    rfl
  rintro _ ⟨Z, rfl⟩
  have : ∀ w, R w (innerRepDerivation f Z) = fun i => Z * (cw (ev w) ρ ∘ M.z) i - (cw (ev w) ρ ∘ M.z) i * Z := fun w => funext fun i => by
    show evL (L w) ((fun q => Z * ρ q) - fun q => ρ q * Z) _ = _
    have a := ev_l_mul (L w) ρ Z 1 (M.z i)
    have b := ev_l_mul (L w) ρ 1 Z (M.z i)
    simp only [mul_one, one_mul] at a b
    rw [map_sub, (e _ _ rp.1).1]
    exact congrArg₂ (· - ·) a b
  funext w
  have h := (c w).2.2 Z
  rw [← this, ← this] at h
  exact h
omit [Nonempty n] [Finite σ] in
theorem exists_eq_smul_add_sum_word_moves (i) (ξ) : ξ ∈ span (PS p σ) {v : M.C.I → Matrix n n (PS p σ) | (∃ k, v = Pi.single k (ρ (M.z k))) ∨ ∃ w, HasOrderWithLeadingTerm w i 0 ∧ v = cw (ev w) ρ ∘ M.z} ↔
    ∃ (t : M.C.I → PS p σ) (c : WordCombination X →₀ PS p σ), (∀ w ∈ c.support, HasOrderWithLeadingTerm w i 0) ∧ ∀ m, ξ m = t m • ρ (M.z m) + c.sum fun w a => a • cw (ev w) ρ (M.z m) := by
  rw [show Set.ofPred _ = Set.range (fun k => Pi.single k (ρ (M.z k))) ∪ (fun w => cw (ev w) ρ ∘ M.z) '' {w | HasOrderWithLeadingTerm w i 0} from Set.ext fun v => by simp [eq_comm], span_union, mem_sup]
  simp only [mem_span_range_iff_exists_fun, Finsupp.mem_span_image_iff_linearCombination]
  refine ⟨?_, fun ⟨t, c, a, b⟩ => ⟨_, ⟨t, rfl⟩, _, ⟨c, a, rfl⟩, funext fun m => ?_⟩⟩
  · rintro ⟨_, ⟨t, rfl⟩, _, ⟨c, a, rfl⟩, rfl⟩
    exact ⟨t, c, a, fun m => by simp [Finsupp.linearCombination_apply, Finsupp.sum, Pi.single_apply, -Fintype.sum_sum_type]⟩
  simp [b, Finsupp.linearCombination_apply, Finsupp.sum, Pi.single_apply, -Fintype.sum_sum_type]
theorem twoMinorsCriterion_of_leadingTermCalculus : LeadingTermCalculus → TwoMinorsCriterion := by
  intro sk p _ X σ n _ _ _ _ ρ f M i
  obtain ⟨Φ, a, b⟩ := exists_linear_differential_vanishing_on_inner M f
  obtain ⟨R, hR⟩ : ∃ R : repDerivations ρ ≃ₗ[PS p σ] _, ∀ D, R D = D.1 ∘ M.z := ⟨.ofBijective _ (derivationGeneratorValues_bijective M f), fun _ => rfl⟩
  have k := fun s : HasScalarCommutant₃ ρ => gc_fun (N := (2 * M.C.g - 1) * Fintype.card n ^ 2 + 1) Φ b (by
    rw [R.rank_eq, ← Nat.cast_add, add_assoc, Nat.add_sub_cancel' (Nat.pow_pos Fintype.card_pos)]
    simp
    ring) (gc_cm (innerRepDerivation f) fun Z => ⟨fun h => s Z fun q => sub_eq_zero.1 (congrFun (congrArg (·.1) h) q), by
      rintro ⟨t, rfl⟩
      exact Subtype.ext (funext fun q => sub_eq_zero.2 (scalar_commute t (fun _ => .all _ _) _).eq)⟩)
  simp only [a] at k
  have V : vl (ρ.toHomUnits ∘ M.z ∘ .inl) (ρ.toHomUnits ∘ M.z ∘ .inr) = ρ ∘ M.z := funext (by rintro (_ | _) <;> rfl)
  have l := fun s : HasScalarCommutant₃ ρ => gc_span _ gc_e (rank_ker_gcL_of_scalar_commutant (g := M.C.g) le_rfl (α := ρ.toHomUnits ∘ M.z ∘ .inl) (β := ρ.toHomUnits ∘ M.z ∘ .inr) fun Z z => s Z fun q => by
    rw [V] at z
    exact sub_eq_zero.1 (congrFun (congrArg (·.1) ((injective_iff_map_eq_zero _).1 (derivationGeneratorValues_bijective M f).1 (innerRepDerivation f Z) (funext fun m => sub_eq_zero.2 (z m)))) q))
  refine ⟨fun ⟨s, h⟩ => ⟨s, ?_, ?_⟩, fun ⟨s, ⟨D, w, w', c, d⟩, v, t, e, h⟩ => ⟨s, fun E u => ⟨fun z => ?_, fun z => ?_⟩⟩⟩
  · obtain ⟨D, w, c, d⟩ := (k s).1 {D | ∃ m k l, R D = Pi.single (M := fun _ => Matrix n n (PS p σ)) m (single k l 1)} (fun D _ => ⟨1, one_ne_zero, smul_mem _ _ (by
      rw [show D = ∑ m, ∑ k, ∑ l, R D m k l • R.symm (Pi.single m (single k l 1)) from R.injective (funext fun m => by
        simp [Finset.sum_apply, Pi.single_apply, -Fintype.sum_sum_type, ← matrix_eq_sum_single])]
      exact sum_mem fun m _ => sum_mem fun k _ => sum_mem fun l _ => smul_mem _ _ (subset_span ⟨m, k, l, R.apply_symm_apply _⟩))⟩) fun D m =>
      let ⟨s, Z, a, b⟩ := (h D D.2).1 fun w w' => (a D (w, w')).symm.trans (congrFun m _); ⟨s, a, Z, Subtype.ext (funext b).symm⟩
    exact ⟨fun j => D j, _, _, fun j => ⟨(D j).2, fun _ => hR _ ▸ c j⟩, d⟩
  · obtain ⟨v, t, c, d⟩ := (l s _).1 fun ξ m => by
      obtain ⟨D, rfl⟩ := (derivationGeneratorValues_bijective M f).2 ξ
      obtain ⟨x, t, c, x0, y, e⟩ := (h D D.2).2 ((derivation_relation_eq_zero_iff_mem_ker M D).2 m)
      exact ⟨x, x0, (exists_eq_smul_add_sum_word_moves (ρ := ρ) M i _).2 ⟨t ∘ M.z, c, y, fun m => e _⟩⟩
    exact ⟨v, t, d, c⟩
  · obtain ⟨s, a, Z, b⟩ := (k s).2 (fun j => ⟨D j, (c j).1⟩) (fun j => (w j, w' j)) d (x := ⟨E, u⟩) (funext fun w => (a _ w).trans (z _ _))
    exact ⟨s, Z, a, congrFun (congrArg (·.1) b).symm⟩
  have de := isFamilyDerivation_word_eval an_holds₄ f
  obtain ⟨x, x0, y⟩ := (l s ∅).2 v t (fun j => by
    rcases h j with ⟨k, h⟩ | ⟨w, -, h⟩ <;> rw [h]
    · rw [show ρ (M.z k) = _ from (congrFun V k).symm]
      exact relationDerivative_single_vl_eq_zero _ _ k
    exact (derivation_relation_eq_zero_iff_mem_ker M ⟨_, de w⟩).1 (Matrix.ext fun k l => funext fun I => (sk p X M).2.2.2.2.2 w _ ((integralFamily_mem_evM (unipotentFunctions_RP_of_AN an_holds₄) f).1 k l I))) e ((derivation_relation_eq_zero_iff_mem_ker M ⟨E, u⟩).1 z)
  obtain ⟨r, o, o1, o2⟩ := (exists_eq_smul_add_sum_word_moves M i _).1 (span_mono (Set.range_subset_iff.2 h) y)
  obtain ⟨T, T1, T2⟩ := exists_scalar_derivation_generator_eq M f r
  have := (derivationGeneratorValues_bijective M f).1 (a₁ := x • ⟨E, u⟩) (a₂ := ⟨_, T1⟩ + o.sum fun w a => a • ⟨_, de w⟩) (funext fun m => (o2 m).trans (by simp [derivationGeneratorValues, Finsupp.sum, ← T2]))
  exact ⟨x, T, o, x0, o1, fun q => by simpa [Finsupp.sum] using congrFun (congrArg (·.1) this) q⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.E

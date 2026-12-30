import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Analyticity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Arcs.GoodChart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.Linearisation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.B hiding CupProductAlgebra HasTwoMinors GoodnessMinorCriterion LevelCommutatorInner StableLevelsAndProductFunctions ForAllSurfaceMatrixTuples
open scoped MvPowerSeries.WithPiTopology
theorem rank_ker_gcL_of_scalar_commutant {A n : Type} [CommRing A] [IsDomain A] [Fintype n] [DecidableEq n] [Nonempty n] {g : ℕ} {α β : Fin g → GL n A} (h : 1 ≤ g)
    (c : ∀ Z, (∀ i, Z * vl α β i = vl α β i * Z) → ∃ s, Z = scalar n s) : Module.rank A (relationLinearisationMap lk α β).ker = ((2 * g - 1) * Fintype.card n ^ 2 + 1 : ℕ) := by
  have o : (traceLinearMap n A A).ker ≤ gcSat (relationLinearisationMap lk α β).range := fun W (w : W.trace = 0) => by
    let f := algebraMap A (FractionRing A)
    have j : Function.Injective f.mapMatrix := (map_injective (m := n) (n := n) (IsFractionRing.injective A (FractionRing A)) :)
    let u := GeneralLinearGroup.map (n := n) f
    have e : ∀ i, vl (u ∘ α) (u ∘ β) i = f.mapMatrix (vl α β i) := by rintro (_ | _) <;> rfl
    obtain ⟨ξ, x⟩ := exists_lr_eq_of_trace_eq_zero (u ∘ α) (u ∘ β) (Field.toIsField _) (fun Z z => by
      obtain ⟨s, Y, a, b⟩ := gc_den fun _ : Unit => Z
      have b : f.mapMatrix (Y ()) = f s • Z := congrFun b ()
      obtain ⟨t, d⟩ := c (Y ()) fun i => j (by rw [map_mul, map_mul, b, ← e, smul_mul_assoc, mul_smul_comm, z])
      have : f s ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective _ _)).2 a
      refine ⟨(f s)⁻¹ * f t, ?_⟩
      rw [← inv_smul_smul₀ this Z, ← b, d]
      ext k l
      by_cases k = l <;> simp [*]) (W.map f) (by rw [← AddMonoidHom.map_trace, w, map_zero])
    obtain ⟨s, η, a, b⟩ := gc_den ξ
    refine ⟨s, a, η, j ((relationDerivative_map α β f _ _ e η).symm.trans ?_)⟩
    rw [b, (isLinearMap_relationDerivative _ _).map_smul, x]
    ext k l
    simp [f]
  have := (relationLinearisationMap lk α β).rank_range_add_rank_ker
  rw [le_antisymm (Submodule.rank_mono (s := (relationLinearisationMap lk α β).range) (t := (traceLinearMap n A A).ker) (by rintro _ ⟨ξ, rfl⟩; exact trace_relationDerivative α β ξ)) (gc_rank_le o), gc_tr, add_comm] at this
  refine (Cardinal.add_nat_inj _).1 (this.trans ?_)
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [← Nat.cast_add, add_assoc, Nat.add_sub_cancel' (Nat.pow_pos Fintype.card_pos), show 2 * (g + 1) - 1 = 2 * g + 1 from rfl]
  simp
  ring
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)} (M : OnePunctureFrame X)
attribute [local instance] gc_dom
omit [Fintype n] [DecidableEq n] in
theorem continuous_seriesMatrix_iff_coeff {D : X.Q → Matrix n n (PS p σ)} : (∀ k l I, Continuous fun q => D q k l I) ↔ Continuous D :=
  ⟨fun h => continuous_matrix fun k l => continuous_pi (h k l), fun h k l I => (continuous_apply I).comp (h.matrix_elem k l)⟩
variable (ρ) in
def repDerivations : Submodule (PS p σ) (X.Q → Matrix n n (PS p σ)) where
  carrier := {D | IsFamilyDerivation ρ D}
  zero_mem' := ⟨continuous_seriesMatrix_iff_coeff.2 continuous_const, by simp⟩
  add_mem' a b := ⟨continuous_seriesMatrix_iff_coeff.2 ((continuous_seriesMatrix_iff_coeff.1 a.1).add (continuous_seriesMatrix_iff_coeff.1 b.1)), fun x y => by simp only [Pi.add_apply, a.2 x y, b.2 x y, add_mul, mul_add]; abel⟩
  smul_mem' c _ a := ⟨continuous_seriesMatrix_iff_coeff.2 ((continuous_seriesMatrix_iff_coeff.1 a.1).const_smul c), fun x y => by simp [a.2 x y]⟩
def innerRepDerivation (f : IsIntegralFamily₂ ρ) : Matrix n n (PS p σ) →ₗ[PS p σ] repDerivations ρ where
  toFun Z := ⟨fun q => Z * ρ q - ρ q * Z, have := continuous_seriesMatrix_iff_coeff.1 fun k l I => (f k l I).1; continuous_seriesMatrix_iff_coeff.2 ((continuous_const.mul this).sub (this.mul continuous_const)), fun x y => by simp only [map_mul]; noncomm_ring⟩
  map_add' _ _ := Subtype.ext (funext fun q => by simp only [coe_add, Pi.add_apply]; noncomm_ring)
  map_smul' _ _ := Subtype.ext (funext fun q => by simp [smul_sub])
variable (ρ) in
def derivationValuesOnGenerators : repDerivations ρ →ₗ[PS p σ] M.C.I → Matrix n n (PS p σ) := LinearMap.funLeft _ _ M.z ∘ₗ (repDerivations ρ).subtype
theorem derivation_loop_eq_zero_iff_mem_ker (dx : ExistsDerivationAtLoop) (D : repDerivations ρ) : D.1 M.x = 0 ↔ derivationValuesOnGenerators ρ M D ∈ (relationLinearisationMap lk (ρ.toHomUnits ∘ M.z ∘ .inl) (ρ.toHomUnits ∘ M.z ∘ .inr)).ker := by
  have := dx _ n _ _ (M.z ∘ .inl) (M.z ∘ .inr) ρ D D.2.2
  rw [Sum.elim_comp_inl_inr] at this
  rw [OnePunctureFrame.x, M.lop.1]
  exact (Eq.congr_left this).trans (ρ.toHomUnits _).mul_left_eq_zero
variable [Nonempty n] [Finite σ]
theorem bijective_derivationValuesOnGenerators (f : IsIntegralFamily₂ ρ) : Function.Bijective (derivationValuesOnGenerators ρ M) := (Function.bijective_iff_existsUnique _).2 fun ξ =>
  let ⟨D, a, b⟩ := derivation_with_given_values p X σ n ρ f (ξ ∘ M.e.symm)
  ⟨⟨D, a.1⟩, (M.e.eq_comp_symm _ _).1 a.2, fun E c => Subtype.ext (b _ ⟨E.2, (M.e.eq_comp_symm _ _).2 c⟩)⟩
omit [Nonempty n] in
theorem exists_scalar_derivation_with_values (f : IsIntegralFamily₂ ρ) (r : M.C.I → PS p σ) : ∃ t : X.Q → PS p σ, (IsFamilyDerivation ρ fun y => t y • ρ y) ∧ ∀ m, t (M.z m) = r m := by
  obtain ⟨⟨D, a, b⟩, c⟩ := (bijective_derivationValuesOnGenerators (ρ := (1 : X.Q →* Matrix Unit Unit (PS p σ))) M fun k l I => ⟨continuous_const, fun q => ⟨by
    show ‖MvPowerSeries.coeff I (1 : PS p σ)‖ ≤ 1
    classical rw [MvPowerSeries.coeff_one]; split_ifs <;> simp, by rw [MonoidHom.one_apply, sub_self]; exact norm_zero.trans_lt one_pos⟩⟩).2 fun m _ _ => r m
  exact ⟨fun y => D y () (), ⟨continuous_seriesMatrix_iff_coeff.2 (((continuous_seriesMatrix_iff_coeff.1 a).matrix_elem _ _).smul (continuous_seriesMatrix_iff_coeff.1 fun k l I => (f k l I).1)), fun x y => by simp [b, add_smul]⟩, fun m => congrFun₃ c m () ()⟩
theorem exists_linear_dF_inner_le_ker (ck : CornerMatrixIdentities) (f : IsIntegralFamily₂ ρ) : ∃ Φ : repDerivations ρ →ₗ[PS p σ] WordCombination X × WordCombination X → PS p σ, (∀ D w, Φ D w = M.dF ρ w.1 w.2 D) ∧ (innerRepDerivation f).range ≤ Φ.ker := by
  have rp := integralFamily_mem_evM (unipotentFunctions_RP_of_AN an_holds₄) f
  choose L e using fun w : WordCombination X => (ev_ev an_holds₄ w).exists_linearMap_cw_eq_evL (σ := σ) (n := n)
  have c := fun w : WordCombination X × WordCombination X => ((ck _ n M.C.g).2 (ρ ∘ M.z) (cw (ev w.1) ρ ∘ M.z) (cw (ev w.2) ρ ∘ M.z) fun i => (ρ.toHomUnits _).isUnit).2.2.2.2.2
  let R w : repDerivations ρ →ₗ[PS p σ] M.C.I → Matrix n n (PS p σ) := LinearMap.funLeft _ _ M.z ∘ₗ evL (L w) ∘ₗ (repDerivations ρ).subtype
  refine ⟨.pi fun w => IsLinearMap.mk' _ (c w).1 ∘ₗ .pi ![derivationValuesOnGenerators ρ M, R w.1, R w.2], fun D w => ?_, ?_⟩
  · rw [OnePunctureFrame.dF, (e _ _ (rp.2 _ D.2)).1, (e _ _ (rp.2 _ D.2)).1]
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
theorem exists_eq_smul_add_sum_words (i) (ξ) : ξ ∈ span (PS p σ) {v : M.C.I → Matrix n n (PS p σ) | (∃ k, v = Pi.single k (ρ (M.z k))) ∨ ∃ w, HasOrderWithLeadingTerm w i 0 ∧ v = cw (ev w) ρ ∘ M.z} ↔
    ∃ (t : M.C.I → PS p σ) (c : WordCombination X →₀ PS p σ), (∀ w ∈ c.support, HasOrderWithLeadingTerm w i 0) ∧ ∀ m, ξ m = t m • ρ (M.z m) + c.sum fun w a => a • cw (ev w) ρ (M.z m) := by
  rw [show Set.ofPred _ = Set.range (fun k => Pi.single k (ρ (M.z k))) ∪ (fun w => cw (ev w) ρ ∘ M.z) '' {w | HasOrderWithLeadingTerm w i 0} from Set.ext fun v => by simp [eq_comm], span_union, mem_sup]
  simp only [mem_span_range_iff_exists_fun, Finsupp.mem_span_image_iff_linearCombination]
  refine ⟨?_, fun ⟨t, c, a, b⟩ => ⟨_, ⟨t, rfl⟩, _, ⟨c, a, rfl⟩, funext fun m => ?_⟩⟩
  · rintro ⟨_, ⟨t, rfl⟩, _, ⟨c, a, rfl⟩, rfl⟩
    exact ⟨t, c, a, fun m => by simp [Finsupp.linearCombination_apply, Finsupp.sum, Pi.single_apply, -Fintype.sum_sum_type]⟩
  simp [b, Finsupp.linearCombination_apply, Finsupp.sum, Pi.single_apply, -Fintype.sum_sum_type]
theorem goodIffTwoMinors_of_existsDerivationAtLoop : CornerMatrixIdentities → ExistsDerivationAtLoop → LeadingTermCalculusVariant → GoodIffTwoMinors := by
  intro ck dx sk p _ X σ n _ _ _ _ ρ f M i
  obtain ⟨Φ, a, b⟩ := exists_linear_dF_inner_le_ker M ck f
  obtain ⟨R, hR⟩ : ∃ R : repDerivations ρ ≃ₗ[PS p σ] _, ∀ D, R D = D.1 ∘ M.z := ⟨.ofBijective _ (bijective_derivationValuesOnGenerators M f), fun _ => rfl⟩
  have g := M.C.sf.1
  have k := fun s : HasScalarCommutant₃ ρ => gc_fun (N := (2 * M.C.g - 1) * Fintype.card n ^ 2 + 1) Φ b (by
    obtain ⟨h, e⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans g)
    rw [R.rank_eq, ← Nat.cast_add, add_assoc, Nat.add_sub_cancel' (Nat.pow_pos Fintype.card_pos), show 2 * M.C.g - 1 = 2 * h + 1 by omega]
    simp [e]
    ring) (gc_cm (innerRepDerivation f) fun Z => ⟨fun h => s Z fun q => sub_eq_zero.1 (congrFun (congrArg (·.1) h) q), by
      rintro ⟨t, rfl⟩
      exact Subtype.ext (funext fun q => sub_eq_zero.2 (scalar_commute t (fun _ => .all _ _) _).eq)⟩)
  simp only [a] at k
  have V : vl (ρ.toHomUnits ∘ M.z ∘ .inl) (ρ.toHomUnits ∘ M.z ∘ .inr) = ρ ∘ M.z := funext (by rintro (_ | _) <;> rfl)
  have l := fun s : HasScalarCommutant₃ ρ => gc_span _ gc_e (rank_ker_gcL_of_scalar_commutant (one_le_two.trans g) (α := ρ.toHomUnits ∘ M.z ∘ .inl) (β := ρ.toHomUnits ∘ M.z ∘ .inr) fun Z z => s Z fun q => by
    rw [V] at z
    exact sub_eq_zero.1 (congrFun (congrArg (·.1) ((injective_iff_map_eq_zero _).1 (bijective_derivationValuesOnGenerators M f).1 (innerRepDerivation f Z) (funext fun m => sub_eq_zero.2 (z m)))) q))
  refine ⟨fun ⟨s, h⟩ => ⟨s, ?_, ?_⟩, fun ⟨s, ⟨D, w, w', c, d⟩, v, t, e, h⟩ => ⟨s, fun E u => ⟨fun z => ?_, fun z => ?_⟩⟩⟩
  · obtain ⟨D, w, c, d⟩ := (k s).1 {D | ∃ m k l, R D = Pi.single (M := fun _ => Matrix n n (PS p σ)) m (single k l 1)} (fun D _ => ⟨1, one_ne_zero, smul_mem _ _ (by
      rw [show D = ∑ m, ∑ k, ∑ l, R D m k l • R.symm (Pi.single m (single k l 1)) from R.injective (funext fun m => by
        simp [Finset.sum_apply, Pi.single_apply, -Fintype.sum_sum_type, ← matrix_eq_sum_single])]
      exact sum_mem fun m _ => sum_mem fun k _ => sum_mem fun l _ => smul_mem _ _ (subset_span ⟨m, k, l, R.apply_symm_apply _⟩))⟩) fun D m =>
      let ⟨s, Z, a, b⟩ := (h D D.2).1 fun w w' => (a D (w, w')).symm.trans (congrFun m _); ⟨s, a, Z, Subtype.ext (funext b).symm⟩
    exact ⟨fun j => D j, _, _, fun j => ⟨(D j).2, fun _ => hR _ ▸ c j⟩, d⟩
  · obtain ⟨v, t, c, d⟩ := (l s _).1 fun ξ m => by
      obtain ⟨D, rfl⟩ := (bijective_derivationValuesOnGenerators M f).2 ξ
      obtain ⟨x, t, c, x0, y, e⟩ := (h D D.2).2 ((derivation_loop_eq_zero_iff_mem_ker M dx D).2 m)
      exact ⟨x, x0, (exists_eq_smul_add_sum_words (ρ := ρ) M i _).2 ⟨t ∘ M.z, c, y, fun m => e _⟩⟩
    exact ⟨v, t, d, c⟩
  · obtain ⟨s, a, Z, b⟩ := (k s).2 (fun j => ⟨D j, (c j).1⟩) (fun j => (w j, w' j)) d (x := ⟨E, u⟩) (funext fun w => (a _ w).trans (z _ _))
    exact ⟨s, Z, a, congrFun (congrArg (·.1) b).symm⟩
  have de := isFamilyDerivation_word_eval an_holds₄ f
  obtain ⟨x, x0, y⟩ := (l s ∅).2 v t (fun j => by
    rcases h j with ⟨k, h⟩ | ⟨w, -, h⟩ <;> rw [h]
    · rw [show ρ (M.z k) = _ from (congrFun V k).symm]
      exact relationDerivative_single_vl_eq_zero _ _ k
    exact (derivation_loop_eq_zero_iff_mem_ker M dx ⟨_, de w⟩).1 (Matrix.ext fun k l => funext fun I => (sk p X M).2.2.2.2.2 w _ ((integralFamily_mem_evM (unipotentFunctions_RP_of_AN an_holds₄) f).1 k l I))) e ((derivation_loop_eq_zero_iff_mem_ker M dx ⟨E, u⟩).1 z)
  obtain ⟨r, o, o1, o2⟩ := (exists_eq_smul_add_sum_words M i _).1 (span_mono (Set.range_subset_iff.2 h) y)
  obtain ⟨T, T1, T2⟩ := exists_scalar_derivation_with_values M f r
  have := (bijective_derivationValuesOnGenerators M f).1 (a₁ := x • ⟨E, u⟩) (a₂ := ⟨_, T1⟩ + o.sum fun w a => a • ⟨_, de w⟩) (funext fun m => (o2 m).trans (by simp [derivationValuesOnGenerators, Finsupp.sum, ← T2]))
  exact ⟨x, T, o, x0, o1, fun q => by simpa [Finsupp.sum] using congrFun (congrArg (·.1) this) q⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K

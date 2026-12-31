import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology TensorProduct Multiplicative
open scoped MvPowerSeries.WithPiTopology Classical
theorem isClosed_span_and_continuousOn_of_compact {A B P J : Type} [CommRing A] [TopologicalSpace A] [CompactSpace A] [CommRing B] [Algebra A B] [TopologicalSpace B] [IsTopologicalSemiring B] [T2Space B] [CommRing P] [TopologicalSpace P]
    [IsTopologicalSemiring P] [Fintype J] (c : Continuous (algebraMap A B)) (κ : B →+* P) (c' : Continuous fun a => κ (algebraMap A B a)) (f : J → B) :
    IsClosed (Submodule.span A (Set.range f) : Set B) ∧ ContinuousOn κ (Submodule.span A (Set.range f)) := by
  have a : Continuous fun h : J → A => ∑ j, h j • f j := by simp only [Algebra.smul_def]; fun_prop
  have b : Continuous fun h : J → A => κ (∑ j, h j • f j) := by
    simp only [Algebra.smul_def, map_sum, map_mul]
    exact continuous_finsetSum _ fun j _ => (c'.comp (continuous_apply j)).mul continuous_const
  rw [show (Submodule.span A (Set.range f) : Set B) = Set.range fun h : J → A => ∑ j, h j • f j from Set.ext fun _ => Submodule.mem_span_range_iff_exists_fun A]
  refine ⟨(isCompact_range a).isClosed, continuousOn_iff_isClosed.2 fun t o => ⟨_, a.isClosedMap _ (o.preimage b), Set.ext fun y => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨m, h, rfl⟩
    exact ⟨⟨h, m, rfl⟩, h, rfl⟩
  · rintro ⟨⟨h, m, rfl⟩, -⟩
    exact ⟨m, h, rfl⟩
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]
theorem exists_ringHom_tensor_padicAlgCl (e : krL p n →+* R) (ι : PadicAlgCl p →+* R) (h : ∀ a, e (C a) = ι (algebraMap _ _ a)) : ∃ φ : krB p n →+* R, ∀ f a, φ (f ⊗ₜ a) = e f * ι a := by
  let _ := (ι.comp (algebraMap ℤ_[p] _)).toAlgebra
  exact ⟨(Algebra.TensorProduct.lift (S := ℤ_[p]) ⟨e, h⟩ ⟨ι, fun _ => rfl⟩ fun _ _ => .all _ _).toRingHom, fun _ _ => rfl⟩
theorem injective_of_tmul_one_eq_zero (φ : krB p n →+* R) (h : ∀ f, φ (f ⊗ₜ 1) = 0 → f = 0) : Function.Injective φ := (RingHom.injective_iff_ker_eq_bot _).2 (by_contra fun o => by
  obtain ⟨f, a, m⟩ := exists_tmul_mem_ideal_residue_ne_zero o
  exact a (by rw [h f m, map_zero]))
theorem padicInt_cast_eq_algebraMap_algebraMap (a : ℤ_[p]) : zC p a = algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap _ _ a) := IsScalarTower.algebraMap_apply ℚ_[p] _ _ a.1
theorem norm_prime_pow_div_factorial_le_one (k : ℕ) : ‖(p : ℂ_[p]) ^ k / k.factorial‖ ≤ 1 := by
  have h : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_pow, ← map_div₀, norm_algebraMap', norm_div, Padic.norm_p_pow,
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 k.factorial_ne_zero), Padic.valuation_natCast]
  exact div_le_one_of_le₀ (zpow_le_zpow_right₀ h (by simpa using padicValNat_factorial_le p k)) (by positivity)
abbrev rescaledExpSeries (a : ℂ_[p]) : PowerSeries ℂ_[p] := PowerSeries.rescale a (PowerSeries.exp _)
theorem coeff_rescaledExpSeries (a : ℂ_[p]) (k : ℕ) : PowerSeries.coeff k (rescaledExpSeries a) = a ^ k / k.factorial := by simp [PowerSeries.coeff_rescale, div_eq_mul_inv]
theorem constantCoeff_rescaledExpSeries₂ (a : ℂ_[p]) : PowerSeries.constantCoeff (rescaledExpSeries a) = 1 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rescaledExpSeries]; simp
theorem continuous_powerSeries_coeff (k : ℕ) : Continuous (PowerSeries.coeff (R := ℂ_[p]) k) := WithPiTopology.continuous_coeff _ _
theorem exists_algHom_one_add_X_eq_rescaledExpSeries (b : Fin n → ℂ_[p]) : ∃ s : MvPowerSeries (Fin n) ℂ_[p] →ₐ[ℂ_[p]] PowerSeries ℂ_[p], Continuous s ∧ (∀ f, PowerSeries.constantCoeff (s f) = constantCoeff f) ∧ ∀ i, s (1 + X i) = rescaledExpSeries (b i) := by
  have z : ∀ i, constantCoeff (rescaledExpSeries (b i) - 1) = 0 := fun i => by
    rw [map_sub, map_one, sub_eq_zero]; exact constantCoeff_rescaledExpSeries₂ _
  have h := hasSubst_of_constantCoeff_zero z
  refine ⟨substAlgHom h, continuous_pi fun e => ?_, fun f => ?_, fun i => by rw [map_add, map_one, substAlgHom_X, add_sub_cancel]⟩
  · refine (continuous_finsetSum (Set.Finite.toFinset (coeff_subst_finite h (fun _ => (1 : ℂ_[p])) e)) fun d _ =>
      (WithPiTopology.continuous_coeff ℂ_[p] d).smul (continuous_const (y := coeff e (d.prod fun s k => (rescaledExpSeries (b s) - 1) ^ k)))).congr fun f => ?_
    refine ((substAlgHom_apply h f ▸ coeff_subst h f e).trans (finsum_eq_sum_of_support_subset _ fun d m => ?_)).symm
    exact (Set.Finite.mem_toFinset _).2 fun o => m (smul_eq_zero_of_right _ ((one_smul _ _).symm.trans o))
  · have := constantCoeff_subst_eq_zero h z (f := f - C (constantCoeff f)) (by simp)
    rwa [← substAlgHom_apply h, map_sub, map_sub, substAlgHom_apply h (C _), subst_C, constantCoeff_C, sub_eq_zero] at this
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {x₀ : Fin n → V} {χ : V →* krL p n} (u : IsUniversalCharacterBasis x₀ χ)
include u
theorem boundedFunctions_equiv_tensorProduct {θ : V →* Br p V} (h : ∀ Ψ y, vl Ψ (θ y) = Ψ.1 y) : ∃ (L : krL p n →+* Br p V) (E : krB p n ≃+* Br p V), Continuous L ∧ (∀ y, L (χ y) = θ y) ∧ ∀ f a, E (f ⊗ₜ a) = L f * algebraMap _ _ a := by
  obtain ⟨L, c, e⟩ := exists_continuous_ringHom_comp_eq u (fv_holds₂ u) (θ := θ) (ζ := 1) continuous_id (IsLocallyConstant.const 1) fun Ψ y => (h Ψ y).trans (mul_one _).symm
  replace e : ∀ y, L (χ y) = θ y := DFunLike.congr_fun e
  have k := fun Ψ : ContinuousCharacterPoint p V => (continuous_boundedFunctionRing_value Ψ).comp c
  obtain ⟨φ, o⟩ := exists_ringHom_tensor_padicAlgCl L (algebraMap _ _) fun a => ProPGrothendieck.VirtuallySolubleAction.boundedFunctionRing_ext fun Ψ => .trans (PadicInt.denseRange_natCast.induction_on (p := fun a => vl Ψ (L (C a)) = zC p a) a
    (isClosed_eq ((k Ψ).comp WithPiTopology.continuous_C) SurfaceActionWeightCriterion.continuous_zC) (by simp)) (padicInt_cast_eq_algebraMap_algebraMap a)
  refine ⟨L, .ofBijective φ ⟨injective_of_tmul_one_eq_zero φ fun f z => ?_, fun f => ?_⟩, c, e, o⟩
  · obtain ⟨w, a, b⟩ := exists_continuous_injective_ringHom (p := p) (I := Fin n)
    rw [o, map_one, mul_one] at z
    refine b ?_
    rw [ringHom_ext_of_character u (e' := (vl ⟨w.toMonoidHom.comp χ, a.comp u.2.2.2.1⟩).comp L) a (k _) fun y => by rw [RingHom.comp_apply, e, h]; rfl, RingHom.comp_apply, z, map_zero, map_zero]
  obtain ⟨g, m, a⟩ := exists_boundedFunction_eq_value f
  obtain ⟨F, b⟩ := (mem_bf_iff_exists_finsupp u g).1 m
  refine ⟨F.sum fun g a => g ⊗ₜ a, ProPGrothendieck.VirtuallySolubleAction.boundedFunctionRing_ext fun Ψ => ?_⟩
  rw [← a, show Ψ.1 = ((vl Ψ).comp L).toMonoidHom.comp χ from MonoidHom.ext fun y => ((congrArg _ (e y)).trans (h _ y)).symm, b _ (k Ψ), map_finsuppSum, map_finsuppSum]
  exact Finsupp.sum_congr fun g _ => by rw [o, map_mul, Algebra.smul_def, mul_comm]; rfl
theorem map_character_eq_smul_rescaledExpSeries (t : ContinuousCharacterPoint p V) : ∃ ev : krL p n →+* MvPowerSeries (Fin n) ℂ_[p], Continuous ev ∧ Function.Injective ev ∧ (∀ w : krL p n →+* ℂ_[p], Continuous w → (∀ y, w (χ y) = t.1 y) → ∀ f, constantCoeff (ev f) = w f) ∧
    ∀ (x : V → ℂ_[p]) (s : _ →ₐ[ℂ_[p]] PowerSeries ℂ_[p]), Continuous x → (∀ y z, x (y * z) = x y + x z) → Continuous s → (∀ i, s (1 + X i) = rescaledExpSeries (x (x₀ i))) → ∀ y, s (ev (χ y)) = t.1 y • rescaledExpSeries (x y) := by
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter u
  obtain ⟨a, b⟩ := k _ t.2
  obtain ⟨ev, c, i, e⟩ := exists_injective_translation (fun i => t.1 (x₀ i)) fun i => by simpa [← b, u.2.2.2.2.1] using norm_map_X_lt_one a i
  refine ⟨ev, c, i, fun w d o => DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := constantCoeff.comp ev) ((WithPiTopology.continuous_constantCoeff _).comp c) d fun i => ?_), fun x s c1 h c2 o => ?_⟩
  · simpa [← o, u.2.2.2.2.1] using congrArg constantCoeff (e i)
  have x1 : x 1 = 0 := by simpa using h 1 1
  let F : V →* PowerSeries ℂ_[p] := ⟨⟨fun y => t.1 y • rescaledExpSeries (x y), by simp [x1, rescaledExpSeries]⟩, fun y z => by dsimp only; rw [h, map_mul, smul_mul_smul_comm, PowerSeries.exp_mul_exp_eq_exp_add]⟩
  refine mem_closed_subgroup_of_generators_mem₄ u (((s.toRingHom.comp ev).toMonoidHom.comp χ).eqLocus F) (isClosed_eq (c2.comp (c.comp u.2.2.2.1)) (continuous_pi fun d => ?_)) fun i => ?_
  · refine (t.2.mul ((c1.pow (d ())).div_const ((d ()).factorial : ℂ_[p]))).congr fun y => ?_
    rw [Finsupp.unique_single d, Finsupp.single_eq_same]
    exact congrArg (t.1 y * ·) (coeff_rescaledExpSeries _ _).symm
  · show s (ev (χ (x₀ i))) = t.1 (x₀ i) • rescaledExpSeries (x (x₀ i))
    rw [u.2.2.2.2.1, e, ← smul_eq_C_mul, map_smul, o]
omit [IsTopologicalGroup V] in
theorem exists_surjective_padicInt_coordinates : ∃ l : V →* Multiplicative (Fin n → ℤ_[p]), Continuous l ∧ Function.Surjective l ∧ ∀ i, l (x₀ i) = ofAdd (Pi.single i 1) := by
  have := u.1
  have c0 : ∀ y, constantCoeff (χ y) = 1 := mem_closed_subgroup_of_generators_mem₄ u ((constantCoeff.toMonoidHom.comp χ).eqLocus 1) (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp u.2.2.2.1) continuous_const)
    fun i => show constantCoeff (χ (x₀ i)) = 1 by simp [u.2.2.2.2.1]
  let l : V →* Multiplicative (Fin n → ℤ_[p]) := .mk' (fun y => ofAdd fun i => coeff (.single i 1) (χ y)) fun y z => congrArg ofAdd (funext fun i => by simp [mvPowerSeries_coeff_single_one_mul, c0, add_comm])
  have c : Continuous l := continuous_pi fun i => (WithPiTopology.continuous_coeff _ _).comp u.2.2.2.1
  have e : ∀ i, l (x₀ i) = ofAdd (Pi.single i 1) := fun i => congrArg ofAdd (funext fun j => by simp [u.2.2.2.2.1, coeff_one, coeff_X, Pi.single_apply, Finsupp.single_eq_single_iff])
  refine ⟨l, c, fun v => ?_, e⟩
  rw [← ofAdd_toAdd v, ← Finset.univ_sum_single v.toAdd, ofAdd_sum]
  refine l.range.prod_mem fun i _ => PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => ofAdd (Pi.single i a : Fin n → ℤ_[p]) ∈ l.range) (v.toAdd i) ((isCompact_range c).isClosed.preimage (continuous_ofAdd.comp (continuous_single i))) fun k => ⟨x₀ i ^ k, ?_⟩
  rw [map_pow, e, ← ofAdd_nsmul, ← Pi.single_smul, nsmul_one]
theorem sum_smul_eq_zero_independent_of_point (ku : LeafTranslationRingHom) {x : V → ℂ_[p]} (c : Continuous x) (h : ∀ y z, x (y * z) = x y + x z) {t ψ : Pt p V} (t1 : t ∈ FiniteOrderCharacters₂ p V) (s1 : ψ ∈ FiniteOrderCharacters₂ p V) (fr : ∀ y, x y = 0 → ψ y = t y)
    {σ σ' : krL p n →+* PowerSeries ℂ_[p]} (c1 : Continuous σ) (c2 : Continuous σ') (e1 : ∀ y, σ (χ y) = t y • rescaledExpSeries (x y)) (e2 : ∀ y, σ' (χ y) = ψ y • rescaledExpSeries (x y)) {J : Type} [Fintype J] {b : J → ℂ_[p]} {g : J → krL p n}
    (z : ∑ j, b j • σ (g j) = 0) : ∑ j, b j • σ' (g j) = 0 := by
  have := u.1
  have := u.2.1
  obtain ⟨l, cl, sl, el⟩ := exists_surjective_padicInt_coordinates u
  let x' : (Fin n → ℤ_[p]) →+ ℂ_[p] := .mk' (fun v => ∑ i, zC p (v i) * x (x₀ i)) fun _ _ => by simp [add_mul, Finset.sum_add_distrib]
  have cx : Continuous x' := continuous_finsetSum (f := fun i (v : Fin n → ℤ_[p]) => zC p (v i) * x (x₀ i)) Finset.univ fun i _ => (SurfaceActionWeightCriterion.continuous_zC.comp (continuous_apply i)).mul continuous_const
  have ex : ∀ y, x' (l y).toAdd = x y := mem_closed_subgroup_of_generators_mem₄ u ((x'.toMultiplicative.comp l).eqLocus (.mk' (fun y => ofAdd (x y)) h)) (show IsClosed {y | x' (l y).toAdd = x y} from isClosed_eq (cx.comp cl) c) fun i =>
    show x' (l (x₀ i)).toAdd = x (x₀ i) by simp [el, x', Pi.single_apply, apply_ite (zC p)]
  have t0 : ∀ y, t y ≠ 0 := fun y => (t.toHomUnits y).ne_zero
  obtain ⟨s, es⟩ : ∃ s : Multiplicative (Fin n → ℤ_[p]) →* ℂ_[p], ∀ y, s (l y) = ψ y / t y :=
    ⟨(Units.coeHom _).comp (l.liftOfRightInverse _ (Function.rightInverse_surjInv sl) ⟨ψ.toHomUnits / t.toHomUnits, fun y o => div_eq_one.2 (Units.ext (fr y (by
      rw [← ex, show l y = 1 from o]; exact map_zero x')))⟩), fun y => by rw [MonoidHom.comp_apply, MonoidHom.liftOfRightInverse_comp_apply]; simp⟩
  obtain ⟨r, k, r0⟩ := ((ku p _ x' s cx (fun S => (cl.isClosedMap.isQuotientMap cl sl).isOpen_preimage.1 (by
    rw [← Set.preimage_comp, show s ∘ l = ψ / t from funext es]; exact IsLocallyConstant.div s1 t1 S)) fun v o => by
      obtain ⟨y, e⟩ := sl (ofAdd v)
      rw [← e, es, fr y (by rwa [← ex, e]), div_self (t0 y)]).and (eventually_gt_atTop 0)).exists
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (((t1 {1}).inter (s1 {1})).inter (isOpen_lt (c.norm.mul (continuous_const (y := r))) (continuous_const (y := ‖(p : ℂ_[p])‖))))
    ⟨⟨map_one t, map_one ψ⟩, by simpa [show x 1 = 0 by simpa using h 1 1] using (Fact.out : p.Prime).ne_zero⟩
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have := Fintype.ofFinite (V ⧸ O.toSubgroup)
  let A : AddSubgroup (krL p n) :=
    { carrier := {g | σ' g = σ g ∧ ∀ k, ‖PowerSeries.coeff k (σ g)‖ * r ^ k ≤ 1}
      zero_mem' := by simp
      neg_mem' := by simp
      add_mem' := fun a b => ⟨by rw [map_add, map_add, a.1, b.1], fun k => by
        rw [map_add, map_add]
        exact (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)).trans ((max_mul_of_nonneg _ _ (by positivity)).trans_le (max_le (a.2 k) (b.2 k)))⟩ }
  have cA : IsClosed (A : Set (krL p n)) := (isClosed_eq c2 c1).inter (show IsClosed {a | ∀ k, ‖PowerSeries.coeff k (σ a)‖ * r ^ k ≤ 1} from Set.ofPred_forall _ ▸ isClosed_iInter fun k => isClosed_le (((continuous_powerSeries_coeff k).comp c1).norm.mul continuous_const) continuous_const)
  have := isCompact_iff_compactSpace.1 cA.isCompact
  let Φ : (V ⧸ O.toSubgroup → A) →+ krL p n := .mk' (fun f => ∑ q, χ q.out * f q) fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
  have cΦ : Continuous Φ := continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_subtype_val.comp (continuous_apply q))
  have sj : ∀ g, g ∈ Φ.range := fun g => DenseRange.induction_on (p := (· ∈ Φ.range)) (denseRange_linearCombination_character u) g (isCompact_range cΦ).isClosed fun a => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine sum_mem fun y _ => Φ.range.zsmul_mem ?_ _
    obtain ⟨⟨a1, a2⟩, a3⟩ := hO (QuotientGroup.eq.1 (y : V ⧸ O.toSubgroup).out_eq)
    refine ⟨Pi.single y ⟨χ _, by rw [e1, e2, a1, a2], fun k => ?_⟩, ?_⟩
    · rw [e1, a1, one_smul, coeff_rescaledExpSeries]
      refine .trans ?_ (norm_prime_pow_div_factorial_le_one (p := p) k)
      rw [norm_div, norm_div, norm_pow, norm_pow, div_mul_eq_mul_div, ← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_of_lt a3) k) (norm_nonneg _)
    · refine (Finset.sum_eq_single (y : V ⧸ O.toSubgroup) (fun q _ o => by simp [o]) (by simp)).trans ?_
      rw [Pi.single_eq_same, ← map_mul, mul_inv_cancel_left]
  choose f hf using fun j => sj (g j)
  replace hf : ∀ j, g j = ∑ q, χ q.out * f j q := fun j => (hf j).symm
  have := k (∑ q : J × _, .single (l q.2.out).toAdd ((b q.1 * t q.2.out) • σ (f q.1 q.2))) (∑ q : J × V ⧸ O.toSubgroup, ‖b q.1 * t q.2.out‖) (fun v k => by
    rw [Finsupp.finsetSum_apply, map_sum]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ((Finset.sum_mul ..).trans_le (Finset.sum_le_sum fun q _ => ?_))
    rw [Finsupp.single_apply]
    split_ifs
    · rw [map_smul, norm_smul, mul_assoc]
      exact mul_le_of_le_one_right (norm_nonneg _) ((f q.1 q.2).2.2 k)
    · simp only [map_zero, norm_zero, zero_mul, norm_nonneg]) (by
    rw [← Finsupp.sum_finsetSum_index (by simp) (by simp [mul_add]), ← z, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [Finsupp.sum_single_index (by simp), map_mul, e1, ex, smul_mul_assoc, mul_smul_comm, mul_smul])
  rw [← this, ← Finsupp.sum_finsetSum_index (by simp) (by simp [mul_add]), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hf, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => by
    rw [Finsupp.sum_single_index (by simp), map_mul, e2, ex, (f j q).2.1, ofAdd_toAdd, es, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, mul_left_comm, div_mul_cancel₀ _ (t0 _)]
omit u
def LD' : Prop := ForAllTopologicalGroupsAtPrime fun p _ V _ _ => ∀ (t : ContinuousCharacterPoint p V) (θ : V →* Br p V), t.1 ∈ FiniteOrderCharacters₂ p V → (∀ Ψ y, vl Ψ (θ y) = Ψ.1 y) → ∃ (n : ℕ) (e : Br p V →+* MvPowerSeries (Fin n) ℂ_[p]), Function.Injective e ∧ (∀ f, constantCoeff (e f) = vl t f) ∧
  ∀ x : V → ℂ_[p], Continuous x → (∀ y z, x (y * z) = x y + x z) → ∃ s : MvPowerSeries (Fin n) ℂ_[p] →ₐ[ℂ_[p]] PowerSeries ℂ_[p], (∀ f, PowerSeries.constantCoeff (s f) = constantCoeff f) ∧
    (∀ y, s (e (θ y)) = t.1 y • PowerSeries.rescale (x y) (PowerSeries.exp _)) ∧ ((∀ y, x y = 0 → θ y = 1) → ∀ f : Br p V →₀ ℂ_[p], (f.sum fun g a => a • s (e g)) = 0 → (f.sum fun g a => a • e g) = 0) ∧
    ∀ (U : Type) [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] (ω : U →* Br p V) (y : Finset U), Dense (Subgroup.closure (y : Set U) : Set U) → (∃ j : U → V, ∃ ζ ∈ FiniteOrderCharacters₂ p U, Continuous j ∧ ∀ Ψ u, vl Ψ (ω u) = Ψ.1 (j u) * ζ u) → ∀ c ∈ CocycleSectionsAlongFamily ω, ∀ k, Continuous fun u => PowerSeries.coeff k (s (e (c u)))
theorem expSeries_of' (ku : LeafTranslationRingHom) : LD' := by
  rintro p _ V _ _ _ ⟨a1, a2, a3, n, x₀, χ, a4⟩ t θ t1 hθ
  have u : IsUniversalCharacterBasis x₀ χ := ⟨a1, a2, a3, a4⟩
  obtain ⟨L, E, cL, eL, hE⟩ := boundedFunctions_equiv_tensorProduct u hθ
  obtain ⟨ev, c, i, e0, e1⟩ := map_character_eq_smul_rescaledExpSeries u t
  obtain ⟨φ, hφ⟩ := exists_ringHom_tensor_padicAlgCl ev (C.comp (algebraMap _ _)) fun a => (mvPowerSeries_hom_C_of_continuous c a).trans (congrArg _ (padicInt_cast_eq_algebraMap_algebraMap a))
  obtain ⟨e, he⟩ : ∃ e : Br p V →+* _, ∀ b, e (E b) = φ b := ⟨φ.comp E.symm.toRingHom, fun b => congrArg φ (E.symm_apply_apply b)⟩
  have hL : ∀ g, e (L g) = ev g := fun g => by simpa [hE, hφ] using he (g ⊗ₜ 1)
  refine ⟨n, e, .of_comp_right (g := E) ((show e ∘ E = φ from funext he) ▸ injective_of_tmul_one_eq_zero φ fun g o => i (by simpa [hφ] using o)) E.surjective, E.surjective.forall.2 fun b => ?_, fun x cx hx => ?_⟩
  · induction b using TensorProduct.induction_on with
    | zero => simp
    | add a b s t => simp only [map_add, s, t]
    | tmul a b =>
      rw [he, hφ, hE, map_mul, map_mul, e0 ((vl t).comp L) ((continuous_boundedFunctionRing_value t).comp cL) fun y => by rw [RingHom.comp_apply, eL, hθ]]
      rfl
  obtain ⟨s, cs, s0, s1⟩ := exists_algHom_one_add_X_eq_rescaledExpSeries fun i => x (x₀ i)
  refine ⟨s, s0, fun y => by rw [← eL, hL, e1 x s cx hx cs s1], fun fr f o => ?_, ?_⟩
  · obtain ⟨m, b, g', hg⟩ := Submodule.mem_span_set'.1 (show (f.sum fun g a => a • e g) ∈ Submodule.span ℂ_[p] (Set.range ev) from sum_mem fun g q => Submodule.smul_mem _ _ (by
      clear q
      obtain ⟨g, rfl⟩ := E.surjective g
      rw [he]
      induction g using TensorProduct.induction_on with
      | zero => simp
      | add a b s t => exact map_add φ a b ▸ add_mem s t
      | tmul a b => rw [hφ, mul_comm, RingHom.comp_apply, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)))
    choose g e2 using fun j => (g' j).2
    simp only [← e2] at hg
    replace o : ∑ j, b j • s (ev (g j)) = 0 := by simpa only [map_sum, map_smul, map_finsuppSum, o] using congrArg s hg
    have := seriesVanishingAtTorsionPoints_holds p _ _ g b (fun w cw ⟨N, hN⟩ => by
      let ψ : ContinuousCharacterPoint p V := ⟨w.toMonoidHom.comp χ, cw.comp a4.1⟩
      have k : ∀ y, ψ.1 y ^ p ^ N = 1 := mem_closed_subgroup_of_generators_mem₄ u ((ψ.1 ^ p ^ N).eqLocus 1) (isClosed_eq (ψ.2.pow _) continuous_const) fun i => show w (χ (x₀ i)) ^ _ = 1 by rw [a4.2.1, map_add, map_one, hN]
      obtain ⟨ev', c', -, f0, f1⟩ := map_character_eq_smul_rescaledExpSeries u ψ
      suffices ∑ j, b j • s (ev' (g j)) = 0 by simpa [s0, f0 w cw fun _ => rfl] using congrArg PowerSeries.constantCoeff this
      refine (sum_smul_eq_zero_independent_of_point u ku cx hx t1 (fun S => ?_) (fun y z => by rw [← hθ, ← hθ, fr y z, map_one, map_one]) (σ := s.toRingHom.comp ev) (σ' := s.toRingHom.comp ev') (cs.comp c) (cs.comp c')
        (e1 x s cx hx cs s1) (f1 x s cx hx cs s1) o :)
      convert (((Polynomial.nthRootsFinset (p ^ N) (1 : ℂ_[p])).finite_toSet.sdiff (t := S)).isClosed.preimage ψ.2).isOpen_compl using 1
      ext y
      simp [Polynomial.mem_nthRootsFinset (pow_pos (Fact.out : p.Prime).pos N), k])
    rw [← hg]
    refine ext fun d => (map_sum ..).trans ((hasSum_sum fun j _ => ((WithPiTopology.hasSum_of_monomials_self (g j)).map ((coeff d).toAddMonoidHom.comp ev.toAddMonoidHom)
      ((WithPiTopology.continuous_coeff _ d).comp c)).mul_left (b j)).unique (Eq.subst (motive := (HasSum · 0)) (funext fun v => ?_) hasSum_zero))
    rw [← zero_mul (coeff d (ev (monomial v 1))), ← this v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← coeff_C_mul, ← mvPowerSeries_hom_C_of_continuous c, ← map_mul, ← smul_eq_C_mul, ← map_smul, smul_eq_mul, mul_one]
    rfl
  rintro U _ _ _ _ ω y dn ⟨j, ζ, z, -, hω⟩ b m k
  refine (continuous_powerSeries_coeff k).comp ?_
  induction m using Submodule.span_induction with
  | zero => exact continuous_const (y := s (e 0))
  | add _ _ _ _ a b => simp only [Pi.add_apply, map_add]; exact a.add b
  | smul _ _ _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul]; exact continuous_const.mul a
  | mem b m =>
  have cb : Continuous b := continuous_induced_rng.2 (continuous_pi fun Ψ => (continuous_and_cocycle_of_mem_Zc₂ (m Ψ)).1)
  have hb : ∀ v w, b (v * w) = b v + ω v * b w := fun v w => ProPGrothendieck.VirtuallySolubleAction.boundedFunctionRing_ext fun Ψ => by rw [map_add, map_mul]; exact (continuous_and_cocycle_of_mem_Zc₂ (m Ψ)).2 v w
  have f := IsLocallyConstant.range_finite z
  have := f.fintype
  choose a r using fun τ : Set.range ζ => exists_padicAlgCl_eq_of_mem_finite_range f τ.2
  have r' : ∀ Ψ τ, vl Ψ (algebraMap _ (Br p V) (a τ)) = τ := fun _ => r
  let _ := L.toAlgebra
  obtain ⟨k1, k2⟩ := isClosed_span_and_continuousOn_of_compact cL (s.toRingHom.comp e) ((cs.comp c).congr fun g => (congrArg s (hL g)).symm) fun τ : Set.range ζ × y => algebraMap _ _ (a τ.1) * b τ.2
  generalize hK : Submodule.span (krL p n) (Set.range fun τ : Set.range ζ × y => algebraMap _ (Br p V) (a τ.1) * b τ.2) = K at k1 k2
  have st : ∀ v, ∀ g ∈ K, ω v * g ∈ K := fun v => hK.ge.trans ((Submodule.span_le (p := K.comap (LinearMap.mulLeft _ (ω v)))).2 (by
    rintro _ ⟨⟨⟨_, w, rfl⟩, q⟩, rfl⟩
    show ω v * _ ∈ K
    refine Set.mem_of_eq_of_mem (ProPGrothendieck.VirtuallySolubleAction.boundedFunctionRing_ext fun Ψ => ?_) (K.smul_mem (χ (j v)) (hK.le (Submodule.subset_span ⟨(⟨_, v * w, rfl⟩, q), rfl⟩)))
    change _ = vl Ψ (L _ * _)
    simp only [map_mul, hω, r', eL, hθ, mul_assoc]))
  let D : Subgroup U := ⟨⟨⟨b ⁻¹' K, fun o o' => show b _ ∈ K from hb _ _ ▸ add_mem o (st _ _ o')⟩, show b 1 ∈ K from twistedCocycle_one hb ▸ zero_mem K⟩, fun o => show b _ ∈ K from twistedCocycle_inv hb _ ▸ neg_mem (st _ _ o)⟩
  refine k2.comp_continuous cb fun v => (k1.preimage cb).closure_subset_iff.2 ((Subgroup.closure_le D).2 fun q o => hK.le (Submodule.subset_span ⟨(⟨_, 1, rfl⟩, ⟨q, o⟩), ProPGrothendieck.VirtuallySolubleAction.boundedFunctionRing_ext fun Ψ => ?_⟩)) (dn v)
  simp only [map_mul, r', map_one, one_mul]
theorem expansionsAndFreeLinesDense_of (_ : BoundedRingNoetherianFactorial) (ku : LeafTranslationRingHom) : ExpansionsAndFreeLinesDense := fun p _ V _ _ _ w t θ a b => (expSeries_of' ku p V w t θ a b).imp fun _ => Exists.imp fun e h => ⟨h.1, h.2.1, fun x c d => (h.2.2 x c d).imp fun s k =>
  ⟨k.1, k.2.1, fun o => (injective_iff_map_eq_zero (s.toRingHom.comp e)).2 fun g z => h.1 (by simpa using k.2.2.1 o (.single g 1) (by simpa using z)), k.2.2.2⟩⟩
end ProPGrothendieck.VirtuallySolubleAction

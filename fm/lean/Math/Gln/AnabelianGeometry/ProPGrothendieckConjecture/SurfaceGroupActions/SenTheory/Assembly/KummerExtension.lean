import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem continuous_of_toZModPow_locallyConstant {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra.IsIntegral F E] {f : (E ≃ₐ[F] E) → ℤ_[p]}
    (h : ∀ m, ∃ x, ∀ s t : E ≃ₐ[F] E, s x = t x → PadicInt.toZModPow m (f s) = PadicInt.toZModPow m (f t)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun g => Metric.continuousAt_iff'.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨x, hx⟩ := h k
  filter_upwards [((stabilizer_isOpen_of_isIntegral (K := F) x).preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp)] with s hs
  refine lt_of_le_of_lt ?_ hk
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact hx _ _ (by simpa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] using hs)
theorem toZModPow_eq_of_rootOfUnityPadicPow_eq {m : ℕ} {a b : ℤ_[p]} (h : rootOfUnityPadicPow X m a = rootOfUnityPadicPow X m b) : PadicInt.toZModPow m a = PadicInt.toZModPow m b := by
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
  simpa using (primitiveRoot_pow_eq_pow_iff_zmod₃ (X.ep m).1 (prime_pow_ne_zero₂ m)).1 h
theorem apply_tau_eq_rootOfUnity_kappa_mul (c : AnnulusChart X) {s : X.Au} (hs : s ∈ c.G) (m : ℕ) : s (c.τ m) = X.c (rootOfUnityPadicPow X m (c.κ s)) * c.τ m := by
  have : ∃ a, X.Km c.τ s a := by
    choose i _ hi using exists_apply_tau_eq_zeta_pow_mul c hs
    have d : ∀ m, (p : ℤ) ^ m ∣ (i (m + 1) : ℤ) - i m := fun m => by
      have e := congrArg (· ^ p) (hi (m + 1))
      simp only [← map_pow, mul_pow, c.rt, hi m, pow_right_comm _ (i (m + 1)) p, (X.ep m).2] at e
      have := (primitiveRoot_pow_eq_pow_iff_zmod₃ (X.ep m).1 (prime_pow_ne_zero₂ m)).1 (X.c.injective (mul_right_cancel₀ (tower_tau_ne_zero c m) e))
      exact_mod_cast (Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 this))
    refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun m => i m) p d), fun m => ?_⟩
    have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ d, hi, ← map_pow, ← map_pow, (primitiveRoot_pow_eq_pow_iff_zmod₃ (X.ep m).1 (prime_pow_ne_zero₂ m)).2]
    simp
  rw [rootOfUnityPadicPow, map_pow]; exact Classical.epsilon_spec this m
theorem kappa_eq_of_apply_tau_eq (c : AnnulusChart X) {s : X.Au} (hs : s ∈ c.G) {a} (h : ∀ m, s (c.τ m) = X.c (rootOfUnityPadicPow X m a) * c.τ m) : c.κ s = a :=
  rootOfUnityPadicPow_inj fun m => X.c.injective (mul_right_cancel₀ (tower_tau_ne_zero c m) ((apply_tau_eq_rootOfUnity_kappa_mul c hs m).symm.trans (h m)))
theorem kappa_mul_eq_add_chi_mul (c : AnnulusChart X) {s t : X.Au} (hs : s ∈ c.G) (ht : t ∈ c.G) : c.κ (s * t) = c.κ s + X.χ s * c.κ t :=
  kappa_eq_of_apply_tau_eq c (mul_mem hs ht) fun m => by
    rw [AlgEquiv.mul_apply, apply_tau_eq_rootOfUnity_kappa_mul c ht, map_mul, apply_tau_eq_rootOfUnity_kappa_mul c hs, ← c_res_eq_apply_c, ← mul_assoc, ← map_mul, ← rootOfUnityPadicPow_add_cyclotomicChar_mul]; rfl
theorem kummerCocycle_one (c : AnnulusChart X) : c.κ 1 = 0 := kappa_eq_of_apply_tau_eq c (one_mem _) fun m => by simp [rootOfUnityPadicPow_zero]
theorem cyclotomicCharacter_eq_chi (s : X.Au) : cyclotomicCharacter X.Ω p s.toRingEquiv = X.χ s := Units.ext (rootOfUnityPadicPow_inj (X := X) fun m => X.c.injective (by
  rw [rootOfUnityPadicPow, rootOfUnityPadicPow, map_pow, map_pow, ← apply_c_zeta_eq_pow_chi]
  exact (cyclotomicCharacter.spec p s.toRingEquiv _ (by rw [← map_pow, (X.ep m).1.pow_eq_one, map_one])).symm))
theorem kummerCocycle_eq_zero_of_value_eq (c : AnnulusChart X) {s : X.Au} (hs : s ∈ c.G) {V : X.ValuationRings} (v : V ∈ X.PP (c.τ 0) {0}ᶜ) (h : ∀ m, X.ev V (s (c.τ m)) = X.ev V (c.τ m)) : c.κ s = 0 :=
  rootOfUnityPadicPow_inj (X := X) fun m => by
    have e := h m
    have k : c.τ m ∈ V := by
      have := (V.valuation_le_one_iff _).2 v.2.1
      rwa [← tau_pow_prime_pow_eq_tau_zero c m, map_pow, pow_le_one_iff (prime_pow_ne_zero₂ m), V.valuation_le_one_iff] at this
    rw [apply_tau_eq_rootOfUnity_kappa_mul c hs, place_ev_c_mul v.1 _ k] at e
    refine (mul_eq_right₀ fun z => v.2.2 ?_).1 e |>.trans (rootOfUnityPadicPow_zero m).symm
    rw [← tau_pow_prime_pow_eq_tau_zero c m, place_ev_pow v.1 k, z, zero_pow (prime_pow_ne_zero₂ m)]; rfl
theorem exists_place_tower_value_eq_one (c : AnnulusChart X) : ∃ (c' : AnnulusChart X) (V : X.ValuationRings), IsPlaceTrivialOnConstants ℚ_[p] V ∧ ∀ m, c'.τ m ∈ V ∧ X.ev V (c'.τ m) = 1 := by
  have : IsIntegrallyClosedIn X.c.range X.Ω := isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} ⟨q, a, b⟩ => by
    obtain ⟨r, e, -, m⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective X.c.rangeRestrict_surjective q) a
    rw [← e, eval₂_map] at b
    exact ⟨⟨x, isAlgebraic_Qb_iff_mem_Cs.1 ⟨r, m.ne_zero, b⟩⟩, rfl⟩⟩
  obtain ⟨V, a, b⟩ := X.c.range.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := c.τ 0) fun h => c.tr (isAlgebraic_Qb_iff_mem_Cs.2 h)
  have v : IsPlaceTrivialOnConstants ℚ_[p] V := Pl_iff_ne_top_and_c_mem.2 ⟨fun h => b (h ▸ trivial), fun x => a ⟨x, rfl⟩⟩
  have r : ∀ y : {y // y ∈ V ∧ X.ev V y = 1}, ∃ z : {y // y ∈ V ∧ X.ev V y = 1}, z.1 ^ p = y := fun y => by
    have p0 := (Fact.out : p.Prime).ne_zero
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y.1 (Nat.pos_of_ne_zero p0)
    have k : z ∈ V := by
      have := (V.valuation_le_one_iff _).2 y.2.1
      rwa [← hz, map_pow, pow_le_one_iff p0, V.valuation_le_one_iff] at this
    have e : X.ev V z ^ p = 1 := by rw [← place_ev_pow v k, hz, y.2.2]
    refine ⟨⟨X.c (X.ev V z)⁻¹ * z, mul_mem (c_mem_valuationSubring v _) k, ?_⟩, by simp only [mul_pow, ← map_pow, inv_pow, e, hz, inv_one, map_one, one_mul]⟩
    rw [place_ev_c_mul v _ k, inv_mul_cancel₀ fun o => by simp [o, p0] at e]
  choose f hf using r
  have w := inv_mem_and_ev_inv_eq_zero_of_notMem v b
  let y : {y // y ∈ V ∧ X.ev V y = 1} := ⟨1 + (c.τ 0)⁻¹, add_mem (one_mem _) w.1, by rw [place_ev_add v (one_mem _) w.1, w.2, placeValue_one v, add_zero]⟩
  refine ⟨{ c with τ := fun m => (f^[m] y).1, tr := fun h => c.tr ?_, rt := fun m => by simp only [Function.iterate_succ_apply', hf] }, V, v, fun m => (f^[m] y).2⟩
  simpa [y] using (h.sub isAlgebraic_one).inv
theorem closedCurveField_trdeg_eq_one (X : ClosedCurveField p) : Algebra.trdeg ℚ_[p] X.Ω = 1 := by
  rw [← trdeg_add_eq ℚ_[p] (Qb p) (A := X.Ω), X.dim, trdeg_eq_zero, zero_add]
theorem isAlgebraic_padic_adjoin_transcendental {t : X.Ω} (ht : Transcendental (Qb p) t) : Algebra.IsAlgebraic ℚ_[p]⟮t⟯ X.Ω := by
  have i : AlgebraicIndependent ℚ_[p] ![t] := algebraicIndependent_unique_type_iff.2 fun h => ht (isAlgebraic_Qb_iff_mem_Cs.2 (isAlgebraic_padic_iff_mem_Cs.1 h))
  have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [closedCurveField_trdeg_eq_one X])).isAlgebraic_field
  rwa [show Set.range ![t] = {t} by simp] at b
theorem finite_comap_placesOver_zero {t u : X.Ω} (ht : Transcendental (Qb p) t) (h : u ∈ (Qb p)⟮t⟯) :
    ((fun V : X.ValuationRings => V.comap (algebraMap ℚ_[p]⟮u⟯ X.Ω)) '' X.PP t {0}).Finite := by
  refine Set.Subsingleton.finite ?_
  rintro _ ⟨V, a, rfl⟩ _ ⟨W, b, rfl⟩
  ext f
  have : f.1 ∈ (Qb p)⟮t⟯ := (adjoin_simple_le_iff (K := (Qb p)⟮t⟯.restrictScalars ℚ_[p])).2 h f.2
  exact ⟨fun m => (value_eq_of_mem_placesOver ht this a b m).1, fun m => (value_eq_of_mem_placesOver ht this b a m).1⟩
theorem restrictScalars_mem_chartGroup (c : AnnulusChart X) (s : X.Ω ≃ₐ[ℚ_[p]⟮c.τ 0⟯] X.Ω) : s.restrictScalars ℚ_[p] ∈ c.G := mem_chartGroup_iff_fixes_coord.2 (s.commutes ⟨_, mem_adjoin_simple_self _ _⟩)
def kummerExtensionRep (c : AnnulusChart X) : (X.Ω ≃ₐ[ℚ_[p]⟮c.τ 0⟯] X.Ω) →* Matrix (Fin 2) (Fin 2) ℤ_[p] where
  toFun s := !![X.χ (s.restrictScalars ℚ_[p]), c.κ (s.restrictScalars ℚ_[p]); 0, 1]
  map_one' := by
    change !![(X.χ 1 : ℤ_[p]), c.κ 1; 0, 1] = 1
    rw [map_one, kummerCocycle_one, Matrix.one_fin_two]; rfl
  map_mul' s t := by
    change !![(X.χ (s.restrictScalars ℚ_[p] * t.restrictScalars ℚ_[p]) : ℤ_[p]), c.κ (s.restrictScalars ℚ_[p] * t.restrictScalars ℚ_[p]); 0, 1] = _
    rw [map_mul, kappa_mul_eq_add_chi_mul c (restrictScalars_mem_chartGroup c s) (restrictScalars_mem_chartGroup c t)]
    simp [add_comm]
theorem kummerExtensionRep_apply (c : AnnulusChart X) (s) : kummerExtensionRep c s = !![(X.χ (s.restrictScalars ℚ_[p]) : ℤ_[p]), c.κ (s.restrictScalars ℚ_[p]); 0, 1] := rfl
theorem continuous_kummerExtensionRep (c : AnnulusChart X) : Continuous (kummerExtensionRep c) := by
  have := isAlgebraic_padic_adjoin_transcendental c.tr
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · refine continuous_of_toZModPow_locallyConstant fun m => ⟨X.c (X.ζ m), fun s t h => toZModPow_eq_of_rootOfUnityPadicPow_eq (X := X) (X.c.injective ?_)⟩
    rw [rootOfUnityPadicPow, rootOfUnityPadicPow, map_pow, map_pow]
    exact (apply_c_zeta_eq_pow_chi _ m).symm.trans (h.trans (apply_c_zeta_eq_pow_chi (t.restrictScalars ℚ_[p]) m))
  · exact continuous_of_toZModPow_locallyConstant fun m => ⟨c.τ m, fun s t h => toZModPow_eq_of_rootOfUnityPadicPow_eq (X := X) (X.c.injective (mul_right_cancel₀ (tower_tau_ne_zero c m)
      ((apply_tau_eq_rootOfUnity_kappa_mul c (restrictScalars_mem_chartGroup c s) m).symm.trans (h.trans (apply_tau_eq_rootOfUnity_kappa_mul c (restrictScalars_mem_chartGroup c t) m)))))⟩
  · exact continuous_const
  · exact continuous_const
theorem mws_holds : MWs := by
  intro p hp h2 H
  have := Fact.mk hp
  obtain ⟨X, c0, -⟩ := me_holds₃ p
  obtain ⟨c, V, v, hV⟩ := exists_place_tower_value_eq_one c0
  have al := isAlgebraic_padic_adjoin_transcendental c.tr
  have : IsAlgClosure ℚ_[p]⟮c.τ 0⟯ X.Ω := ⟨inferInstance, al⟩
  have tm := mem_adjoin_simple_self (Qb p) (c.τ 0)
  have tq := mem_adjoin_simple_self ℚ_[p] (c.τ 0)
  have t0 := tower_tau_ne_zero c 0
  obtain ⟨g, g1, g2⟩ := exists_aut_scaling_transcendental_lift (tau_transcendental_Qb c 1) 1 ((X.ep 1).1.ne_zero (prime_pow_ne_zero₂ 1))
  have g0 : g ∈ X.PointwiseFixingSubgroup ℚ_[p]⟮c.τ 0⟯ := by
    rw [Fx_adjoin_eq, mem_Fx_singleton_iff, ← tau_pow_prime_pow_eq_tau_zero c 1, map_pow, g1, mul_pow, ← map_pow, (X.ep 1).1.pow_eq_one, map_one, one_mul]
  obtain ⟨s, hs⟩ := (galEquivFixingSubgroup _).surjective ⟨g, g0⟩
  obtain rfl : s.restrictScalars ℚ_[p] = g := congrArg Subtype.val hs
  have fo := H p ℚ_[p]⟮c.τ 0⟯ X.Ω _ 2 (kummerExtensionRep c).toHomUnits h2 (fg_top_iff.2 (essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_singleton _))))
    (by have := trdeg_add_eq ℚ_[p] ℚ_[p]⟮c.τ 0⟯ (A := X.Ω); rwa [closedCurveField_trdeg_eq_one, trdeg_eq_zero (A := X.Ω), add_zero] at this)
    ((finite_comap_placesOver_zero c.tr tm).union (finite_comap_placesOver_zero (t := (c.τ 0)⁻¹) (u := c.τ 0) (fun h => c.tr (by simpa using h.inv)) (by simpa using inv_mem (mem_adjoin_simple_self (Qb p) (c.τ 0)⁻¹))))
    (Continuous.of_coeHom_comp (continuous_kummerExtensionRep c)) ?_ rfl V ⟨v, ?_⟩ ![1, 0] 0 1 ⟨1, ⊤, ?_⟩ (by simp) s g2
  · obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 fo
    have x1 : X.χ (s.restrictScalars ℚ_[p]) = 1 := chi_eq_one_of_mem_Fx_Cs (mem_Fx_Cs_iff.2 g2)
    have k : ∀ n : ℕ, kummerExtensionRep c s ^ n = !![1, n * c.κ (s.restrictScalars ℚ_[p]); 0, 1] := fun n => by
      induction n with
      | zero => simp [Matrix.one_fin_two]
      | succ n ih => rw [pow_succ, ih, kummerExtensionRep_apply, x1]; simp [add_mul, add_comm]
    have e1 : kummerExtensionRep c s ^ n = 1 := by simpa using congrArg Units.val e
    have e2 : c.κ (s.restrictScalars ℚ_[p]) = 0 := by simpa [n0.ne'] using congrFun (congrFun ((k n).symm.trans e1) 0) 1
    rw [apply_tau_eq_rootOfUnity_kappa_mul c (restrictScalars_mem_chartGroup c s), e2, rootOfUnityPadicPow_zero] at g1
    exact (X.ep 1).1.ne_one (by simpa using hp.one_lt) (X.c.injective (mul_right_cancel₀ (tower_tau_ne_zero c 1) g1)).symm
  · intro W w d u hu
    have m : c.τ 0 ∈ W := not_not.1 fun m => d (.inr ⟨W, ⟨w, inv_mem_and_ev_inv_eq_zero_of_notMem w m⟩, rfl⟩)
    have pp : W ∈ X.PP (c.τ 0) {0}ᶜ := ⟨w, m, fun z => d (.inl ⟨W, ⟨w, m, z⟩, rfl⟩)⟩
    have x1 : X.χ (u.restrictScalars ℚ_[p]) = 1 := chi_eq_one_of_mem_Fx_Cs (mem_Fx_Cs_iff.2 fun a => by
      have : W.valuation (u.restrictScalars ℚ_[p] (X.c a) - X.c a) < 1 := hu _ (c_mem_valuationSubring w a)
      rw [← c_res_eq_apply_c, ← map_sub, valuation_c_lt_one_iff w, sub_eq_zero] at this
      rw [← c_res_eq_apply_c, this])
    have x2 := kummerCocycle_eq_zero_of_value_eq c (restrictScalars_mem_chartGroup c u) pp fun j => by
      have k : c.τ j ∈ W := by
        have := (W.valuation_le_one_iff _).2 m
        rwa [← tau_pow_prime_pow_eq_tau_zero c j, map_pow, pow_le_one_iff (prime_pow_ne_zero₂ j), W.valuation_le_one_iff] at this
      exact ev_eq_of_valuation_sub_c_lt_one w (by simpa using W.valuation.map_add_lt (hu _ k) (valuation_sub_placeValue_lt_one w k))
    refine Units.ext ((kummerExtensionRep_apply c u).trans ?_)
    rw [x1, x2]; exact Matrix.one_fin_two.symm
  · have i := (inv_mem_and_ev_inv v (hV 0).1 (by simp [(hV 0).2])).1
    rintro (⟨W, w, e⟩ | ⟨W, w, e⟩)
    · exact (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one w.1 w.2.1).1 w.2.2)).elim t0 fun n => n ((SetLike.ext_iff.1 e ⟨_, inv_mem tq⟩).2 i)
    · exact (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one w.1 w.2.1).1 w.2.2)).elim (inv_ne_zero t0) fun n => n (by rw [inv_inv]; exact (SetLike.ext_iff.1 e ⟨_, tq⟩).2 (hV 0).1)
  · intro u _ hu σ _ _
    have e : u.restrictScalars ℚ_[p] • V = V := smul_valuationSubring_eq_iff₂.2 hu
    have x2 := kummerCocycle_eq_zero_of_value_eq c (restrictScalars_mem_chartGroup c u) (V := V) ⟨v, (hV 0).1, by simp [(hV 0).2]⟩ fun j => by
      have := ev_smul_apply_eq_res_ev v (u.restrictScalars ℚ_[p]) (hV j).1
      rw [e] at this
      rw [this, (hV j).2, map_one]
    have x1 : cyclotomicCharacter X.Ω p u.toRingEquiv = _ := cyclotomicCharacter_eq_chi (u.restrictScalars ℚ_[p])
    rw [x1, MonoidHom.coe_toHomUnits, kummerExtensionRep_apply, x2, Units.val_one, Matrix.map_one σ (map_zero _) (map_one _), mul_one, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
end ProPGrothendieck.SenTheoryCharts

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.ClosedSubalgebra.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.LeadingTerm

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace Filter Topology PadicInt
variable {p : ℕ} [Fact p.Prime]
attribute [local instance high] ratSMulPadicComplex ratModulePadicComplex
theorem lb_mv (L : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] L] {a : Qb p} (m : a ∈ L) (a0 : a ≠ 0) (n : ¬ IsOfFinOrder a) :
    ∃ g : Qb p ≃ₐ[L] Qb p, (∀ k x, x ^ p ^ k = 1 → g x = x) ∧ ∃ k r, r ^ p ^ k = a ∧ g r ≠ r := by
  have hp : p.Prime := Fact.out
  obtain ⟨j, ξ, hξ, τ, hτ, ne⟩ := AbsoluteGenusZero.exists_rootOfUnity_moved_by_inertia L
  obtain ⟨k, hk⟩ := AbsoluteGenusZero.rootsMovedByInertia_holds p L a (p ^ j) m a0 n (NeZero.ne _)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (pow_pos hp.pos k)
  obtain ⟨σ, hσ, mv⟩ := hk k le_rfl r rfl
  have r0 : r ≠ 0 := fun e => a0 (by rw [e, zero_pow (NeZero.ne _)])
  have q (g : Qb p ≃ₐ[L] Qb p) : ∃ e, e ^ p ^ k = 1 ∧ g r = e * r := ⟨g r / r, by rw [div_pow, ← map_pow, show g (r ^ p ^ k) = r ^ p ^ k from g.commutes ⟨_, m⟩, div_self a0], (div_mul_cancel₀ _ r0).symm⟩
  refine ⟨(σ * τ)⁻¹ * (τ * σ), fun i x h => (AbsoluteGenusZero.commutator_mem_inertia_fixing (A := {x}) hτ ?_).1 x rfl, k, r, rfl, fun e => ne ?_⟩
  · rintro x rfl
    have a : σ x = _ := padicCyclotomicChar_bar i x h (σ.restrictScalars _)
    have b : τ x = _ := padicCyclotomicChar_bar i x h (τ.restrictScalars _)
    rw [a, map_pow, b, map_pow, a, pow_right_comm]
  obtain ⟨ε, e1, e2⟩ := q σ
  obtain ⟨η, f1, f2⟩ := q τ
  have e : τ (σ r) = σ (τ r) := ((σ * τ).symm_apply_eq).1 e
  rw [e2, f2, map_mul, map_mul, hσ.1 η f1, e2, f2, mul_left_comm η] at e
  have e := mul_right_cancel₀ (f2 ▸ (map_ne_zero τ).2 r0) e
  obtain ⟨i, -, o⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one e1)
  obtain l | l := le_total i j
  · exact (mv (by rw [map_pow, e2, mul_pow, orderOf_dvd_iff_pow_eq_one.1 (o ▸ pow_dvd_pow p l), one_mul])).elim
  obtain ⟨s, -, rfl⟩ := (o ▸ IsPrimitiveRoot.orderOf ε).eq_pow_of_pow_eq_one (ξ := ξ) (orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one hξ).trans (pow_dvd_pow p l)))
  rw [map_pow, e]
theorem lb_exp (p2 : p ≠ 2) (L : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] L] {w : Qb p} (m : w ∈ L) (n : ‖(w : ℂ_[p])‖ ≤ (p : ℝ)⁻¹) : ∃ a ∈ L, (a : ℂ_[p]) = exp (w : ℂ_[p]) := by
  let f := IsScalarTower.toAlgHom ℚ_[p] (Qb p) ℂ_[p]
  have : FiniteDimensional ℚ_[p] (L.map f).toSubmodule := (L.equivMap f).toLinearEquiv.finiteDimensional
  exact (L.map f).toSubmodule.closed_of_finiteDimensional.mem_of_tendsto ((ex_holds₂ p ℂ_[p] p2 norm_one.le).1 _ _ n n).1.tendsto_sum_nat
    (.of_forall fun k => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (pow_mem (show (w : ℂ_[p]) ∈ L.map f from ⟨w, m, rfl⟩) i))
theorem lb_lin (p2 : p ≠ 2) {ζ : ℕ → Qb p} (z : IsCompatibleRootsOfUnity₃ p ζ) {σ : padicAbsGaloisGroup p} (f : ∀ m, σ (ζ m) = ζ m) {n : ℕ} {v : Fin n → Qb p} {a : Fin n → ℤ_[p]} {c : Fin n → ℚ_[p]} (fx : ∀ i, σ (v i) = v i) (b : ∀ i, ‖(v i : ℂ_[p])‖ ≤ (p : ℝ)⁻¹)
    (h : ∀ i, HasKummerExponent ζ σ (exp (v i : ℂ_[p])) (a i)) (s : ∑ i, c i * a i = 0) {w : Qb p} (e : w = ∑ i, algebraMap _ _ (c i) * v i) (b' : ‖(w : ℂ_[p])‖ ≤ (p : ℝ)⁻¹) : HasKummerExponent ζ σ (exp (w : ℂ_[p])) (0 : ℤ_[p]) := by
  obtain ⟨F, k, -, hF, kc, hk⟩ := exists_continuous_kummer_exponent_map p2 z f
  have m i (q : ℚ_[p]) : ((algebraMap _ _ q * v i : Qb p) : ℂ_[p]) ∈ F := (hF _).2 (by rw [padicAbsGalois_smul_coe, map_mul, σ.commutes, fx])
  have ks i (q : ℚ_[p]) : k ⟨_, m i q⟩ = q * a i := by
    obtain ⟨o, u, h1, h2⟩ := hk _ (b i) (smul_eq_self_of_Ka z (h i)).1
    rw [(((kummerExponentsExist_holds p p2 p).2 ζ z σ _).1 f h1.1 (smul_eq_self_of_Ka z h1).1).unique (h i) h1, ← h2]
    refine (Padic.denseRange_ratCast p).induction_on q (isClosed_eq (kc.comp (((continuous_algebraMap (Qb p) ℂ_[p]).comp ((continuous_algebraMap ℚ_[p] (Qb p)).mul continuous_const)).subtype_mk _)) (continuous_id.mul continuous_const)) fun r => ?_
    rw [← Rat.smul_def, ← k.map_smul]
    refine congrArg k (Subtype.ext ?_)
    show algebraMap (Qb p) ℂ_[p] (algebraMap _ _ (r : ℚ_[p]) * v i) = algebraMap ℚ ℂ_[p] r * algebraMap (Qb p) ℂ_[p] (v i)
    rw [map_mul, map_ratCast, map_ratCast, eq_ratCast]
  obtain ⟨o, u, h1, h2⟩ := hk _ b' ((act_exp ex_holds₂ p2 norm_one.le norm_padicAbsGalois_smul σ b').trans (congrArg exp ((padicAbsGalois_smul_coe σ w).trans (by simp only [e, map_sum, map_mul, σ.commutes, fx]))))
  rw [show (⟨_, o⟩ : F) = ∑ i, ⟨_, m i (c i)⟩ from Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    show algebraMap (Qb p) ℂ_[p] w = ∑ i, algebraMap (Qb p) ℂ_[p] (algebraMap _ _ (c i) * v i)
    rw [e, map_sum]), map_sum] at h2
  simp only [ks, s] at h2
  rwa [show u = 0 from Subtype.ext h2.symm] at h1
theorem lb_of (ka : KummerExponentsExist) : LieExtensionDivisibleUnitsBound := by
  intro p _ p2 d ζ U ρ z c
  refine ⟨d ^ 2 + 1, fun v h li => ?_⟩
  have hp : p.Prime := Fact.out
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have K := (ka p p2 p).2 ζ z
  obtain ⟨L₀, f, l⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qb p) _).1 U.mem_nhds_one
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := Set.range v) fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨L, f, l0, lv⟩ : ∃ L : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] L ∧ L₀ ≤ L ∧ ∀ i, v i ∈ L :=
    ⟨L₀ ⊔ .adjoin ℚ_[p] (Set.range v), inferInstance, le_sup_left, fun i => le_sup_right (a := L₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  let E := fixingSubgroup (padicAbsGaloisGroup p) (L ∪ Set.range ζ : Set (Qb p))
  have me σ : σ ∈ E ↔ ∀ x ∈ (L ∪ Set.range ζ : Set (Qb p)), σ x = x := mem_fixingSubgroup_iff _
  have : CompactSpace E := compactSpace_padicAbsGalois_subgroup_of_isClosed _ (by
    convert isClosed_biInter fun x (_ : x ∈ (L ∪ Set.range ζ : Set (Qb p))) => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x) using 1
    exact Set.ext fun σ => (me σ).trans (by rw [Set.mem_iInter₂]; rfl))
  have le : E ≤ U.toSubgroup := fun σ o => l ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x k => (me σ).1 o x (.inl (l0 k)))
  have b i : ‖(v i : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := (norm_algebraMap' ℂ_[p] (v i)).trans_le (((le_div_iff₀ p0).2 (h i).1).trans_eq (one_div _))
  have fz (σ : E) m : σ.1 (ζ m) = ζ m := (me _).1 σ.2 _ (.inr ⟨m, rfl⟩)
  have fv (σ : E) i : σ.1 (v i) = v i := (me _).1 σ.2 _ (.inl (lv i))
  have ex i (σ : E) := (K σ.1 (exp (v i : ℂ_[p]))).1 (fz σ) (exp_unit ex_holds₂ p2 norm_one.le (b i)).ne_zero ((act_exp ex_holds₂ p2 norm_one.le norm_padicAbsGalois_smul σ.1 (b i)).trans (congrArg exp ((padicAbsGalois_smul_coe _ _).trans (congrArg _ (fv σ i)))))
  choose a ha using fun i σ => (ex i σ).exists
  have ad i σ τ : a i (σ * τ) = a i σ + a i τ := (ex i _).unique (ha i _) (((K _ _).2 _ _ (ha i σ)).2.1 _ (ha i τ))
  obtain ⟨t, t1, i, t2⟩ := Fintype.not_linearIndependent_iff.1 (HyperbolicCurves.compactMatrixGroupHoms_holds p d E ((Units.coeHom _).comp (ρ.comp (Subgroup.inclusion le))) (fun i σ => a i σ) p2
    (Units.continuous_val.comp (c.comp (continuous_subtype_val.subtype_mk _))) fun i => ⟨continuous_subtype_val.comp (Metric.continuous_iff'.2 fun σ ε e => by
      obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p e
      obtain ⟨x, -, hx⟩ := lb_exp p2 L (lv i) (b i)
      obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.pos n)
      refine Filter.mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) y).preimage (continuous_subtype_val.comp (continuous_const_mul σ⁻¹))).mem_nhds (by simp)) fun τ o => ?_
      show dist (a i τ) (a i σ) < ε
      rw [← mul_inv_cancel_left σ τ, ad, dist_eq_norm, add_sub_cancel_left]
      exact ((norm_le_pow_iff_mem_span_pow _ n).2 ((ker_toZModPow n).le (toZModPow_eq_zero_of_hasKummerExponent_of_smul_eq z (ha i _) ((map_pow (algebraMap (Qb p) ℂ_[p]) _ _).symm.trans hx) ((padicAbsGalois_smul_coe _ _).trans (congrArg _ o))))).trans_lt hn),
      fun σ τ => ⟨congrArg Subtype.val (ad i σ τ), fun o => congrArg Subtype.val ((ex i σ).unique (ha i σ) ((h i).2 ⟨_, le σ.2⟩ (Units.ext o)))⟩⟩)
  obtain ⟨j, hj⟩ := (eventually_norm_prime_pow_mul_lt ((∑ i, algebraMap _ _ (t i) * v i : Qb p) : ℂ_[p])).exists
  obtain ⟨w, e⟩ : ∃ w, w = ∑ i, algebraMap _ _ ((p : ℚ_[p]) ^ j * t i) * v i := ⟨_, rfl⟩
  have bw : ‖(w : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    refine (congrArg norm ?_).trans_le hj.le
    simp only [e, map_mul, mul_assoc, ← Finset.mul_sum, PadicComplex.coe_eq, map_pow, map_natCast]
  obtain ⟨x, xm, hx⟩ := lb_exp p2 L (e ▸ sum_mem fun i _ => mul_mem (L.algebraMap_mem _) (lv i)) bw
  obtain ⟨g, g1, k, r, rfl, g2⟩ := lb_mv L xm (fun o => (exp_unit ex_holds₂ p2 norm_one.le bw).ne_zero (by rw [← hx, o]; exact map_zero (algebraMap (Qb p) ℂ_[p]))) fun o => by
    obtain ⟨N, N0, o⟩ := isOfFinOrder_iff_pow_eq_one.1 o
    have := exp_norm ex_holds₂ p2 norm_one.le ((IsUltrametricDist.norm_nsmul_le (w : ℂ_[p]) N).trans bw)
    rw [← padicComplex_exp_pow_eq_exp_nsmul p2 bw, ← hx, PadicComplex.coe_eq, ← map_pow, o, map_one, sub_self, norm_zero, eq_comm, norm_eq_zero, nsmul_eq_mul, mul_eq_zero, PadicComplex.coe_eq, map_eq_zero] at this
    exact mul_ne_zero (pow_ne_zero j (NeZero.ne (p : ℚ_[p]))) t2 (Fintype.linearIndependent_iff.1 li (fun i => p ^ j * t i) (((Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _).trans e.symm).trans (this.resolve_left (Nat.cast_ne_zero.2 N0.ne'))) i)
  let σ : E := ⟨g.restrictScalars _, (me _).2 fun x o => o.elim (fun o => g.commutes ⟨x, o⟩) fun ⟨m, o⟩ => g1 m x (o ▸ (z m).1.pow_eq_one)⟩
  have := (lb_lin p2 z (fz σ) (fv σ) b (ha · σ) (by simpa [mul_assoc, ← Finset.mul_sum] using .inr (by simpa using congrFun t1 σ)) e bw).2 k r ((map_pow (algebraMap (Qb p) ℂ_[p]) _ _).symm.trans hx)
  rw [map_zero, ZMod.val_zero, pow_zero, one_mul, padicAbsGalois_smul_coe] at this
  exact g2 ((algebraMap (Qb p) ℂ_[p]).injective this)
end ProPGrothendieck.CurvesOverTowers

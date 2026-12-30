import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.CocycleDerivative
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.KernelOfOneForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.CocycleFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.OperatorMatrix

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
def bd {R : Type} [CommRing R] {h : ℕ} (ξ : Fin h ⊕ Fin h → R) (a : Fin (h + h)) : R := (finSumFinEquiv.symm a).elim (fun i => -ξ (.inr i)) fun i => ξ (.inl i)
theorem mu_eq_bd_dotProduct {R : Type} [CommRing R] {h : ℕ} (ξ w : Fin h ⊕ Fin h → R) : SurfaceGroupOuterActions.mu ξ w = bd ξ ⬝ᵥ w ∘ finSumFinEquiv.symm := by
  rw [dotProduct, ← finSumFinEquiv.sum_comp]; simp [SurfaceGroupOuterActions.mu, bd, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, sub_eq_neg_add, Finset.sum_add_distrib]
theorem comp_bd_of_odd {R S : Type} [CommRing R] [CommRing S] {h : ℕ} (f : R → S) (n : ∀ a, f (-a) = -f a) (ξ : Fin h ⊕ Fin h → R) : f ∘ bd ξ = bd (f ∘ ξ) := funext fun a => by
  simp only [Function.comp, bd]; cases finSumFinEquiv.symm a <;> simp [n]
theorem exists_eq_units_smul_bd {R : Type} [CommRing R] {h : ℕ} (i : Fin h ⊕ Fin h) : ∃ (a : _) (s : ℤˣ), ∀ ξ : _ → R, ξ i = s • bd ξ a := by
  rcases i with i | i
  exacts [⟨finSumFinEquiv (.inr i), 1, fun ξ => by rw [bd, Equiv.symm_apply_apply]; simp⟩, ⟨finSumFinEquiv (.inl i), -1, fun ξ => by rw [bd, Equiv.symm_apply_apply]; simp⟩]
theorem gradedBasesMoments_of_nodalCurveReduction (hl : LogarithmsOnPolynomialFunctions) (ev : CocyclesFromFoxValues) (gb : ExistsEigenbasis) (sk : GradedSequenceCount) (st : ST) : GradedBasesMoments := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 pp sf i1 i2 E _ _ _ _ κ ct sm θ d U su op α β x A a0' pn
  have H := ad_k hl p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 pp sf i1 i2 U op
  refine ⟨h + h - 1, fun t ht => ?_⟩
  obtain ⟨⟨e, e1, -⟩, e3, e4, e5⟩ := ev p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x A a0' pn h z χ u t ht _ rfl
  obtain ⟨hx, x0, tx, dx, ⟨N, dN⟩, hA⟩ := pn
  replace hA := fun n => hA n _ rfl
  have dn := mem_closed_subgroup_of_generators_mem₄ (ub_of_uv pp u)
  have sθ := fun k o => su k (Finset.mem_union_left _ o)
  have sd := fun k o => su k (Finset.mem_union_right _ o)
  choose! R R1 R2 R3 using e5
  have ac {f : _ →₀ ℂ_[p]} (s : ∀ k ∈ f.support, k ∈ κ.range) (c) (m : c ∈ PlaneCocycles (PlaneCharacter x A t)) : ActsOnCoefficients (lw f) c fun y => ∑ i, (∑ k ∈ f.support, f k • R k y i) * c (z i) := fun i n j y => by
    simp only [Finset.sum_mul, smul_mul_assoc, lw, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, polynomialPowerSeries_coeff_sum]
    exact Finset.sum_congr rfl fun k o => by rw [← Finset.smul_sum, polynomialPowerSeries_coeff_smul, R3 k (s k o) y c m]
  have Z {f : _ →₀ ℂ_[p]} (s : ∀ k ∈ f.support, k ∈ κ.range) {D : PolynomialPowerSeries ℂ_[p]⟦X⟧ →ₗ[ℂ_[p]] _} (cD : Continuous D) (mD : ∀ a b, D (a * b) = D a * b + a * D b) (η : U → Polynomial ℂ_[p]) (h1 : ∀ y n, (η y).coeff n = lw f (fun y => (A y).coeff n) y)
      (h2 : ∀ y, D (PlaneCharacter x A t y) = lm (lw f x y, η y) * PlaneCharacter x A t y) {c c'} (m : c ∈ PlaneCocycles (PlaneCharacter x A t)) (a : ActsOnCoefficients (lw f) c c') : D ∘ c - c' ∈ PlaneCocycles (PlaneCharacter x A t) :=
    mem_planeCocycles_iff.2 ⟨(cD.comp (mem_planeCocycles_iff.1 m).1).sub (continuous_iff_continuous_cf.2 fun i n j => ((lo_lw_of_support_subset H op s _ ((e4 c m).2 i n j)).1.1.comp continuous_subtype_val).congr fun y => (a i n j y).symm), fun y w => by
      simp only [Pi.sub_apply, Function.comp, (mem_planeCocycles_iff.1 m).2, map_add, mD, h2, cocycle_weightedLog_mul H op ht hx (fun n => (hA n).1) (fun y z => by rw [← e1, ← e1, ← e1, map_mul, map_mul]) m (e4 c m).2 dN
        (fun k o => ⟨_, fun i n j y => (R3 k o y c m i n j).symm⟩) s a y w (h1 y)]; ring⟩
  have Zt := fun c m => Z sθ (D := a0 α β) (continuous_iff_continuous_cf.2 fun i n j => by simp only [Function.comp_def, a0_eq_D0, cf_D0_eq_weight_mul_add]; fun_prop) a0_mul₂ (fun y => β • A y + (A y).derivative) (fun y n => by simp [(hA n).2.2]) (fun y => tx ▸ (derivations_planeCharacter y).1) m (ac sθ c m)
  have Zd := fun c m => Z sd (D := aw) (continuous_const.mul (continuous_iff_continuous_cf.2 fun i n j => by simp only [Function.comp_def, cf_dw_eq_succ_mul]; fun_prop)) aw_mul (fun y => .C (x y)) (fun y n => by rw [(hA n).2.1, Polynomial.coeff_C]; split_ifs <;> rfl)
    (fun y => dx ▸ (derivations_planeCharacter (α := 0) (β := 0) y).2) m (ac sd c m)
  let σ := (finSumFinEquiv (m := h) (n := h)).symm
  let M : Matrix _ _ (PolynomialPowerSeries ℂ_[p]⟦X⟧) := of fun a b => ∑ k ∈ θ.support, θ k • R k (z a) b
  have V (w) : bd (PlaneCharacter x A t ∘ z - 1) ⬝ᵥ w = 0 ↔ ∃ c ∈ PlaneCocycles (PlaneCharacter x A t), c ∘ z ∘ σ = w := by
    obtain ⟨w, rfl⟩ := (σ.injective.surjective_comp_right w :)
    exact (mu_eq_bd_dotProduct (PlaneCharacter x A t ∘ z - 1) w ▸ e3 w).trans (exists_congr fun c => and_congr_right' (σ.surjective.injective_comp_right.eq_iff).symm)
  have W (c) : a0 α β ∘ c ∘ z ∘ σ + (-M).submatrix σ σ *ᵥ c ∘ z ∘ σ = (a0 α β ∘ c - fun y => ∑ i, (∑ k ∈ θ.support, θ k • R k y i) * c (z i)) ∘ z ∘ σ := funext fun a => by
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp, mulVec, dotProduct, submatrix_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    exact congrArg _ (σ.sum_comp fun i => M (σ a) i * c (z i))
  have J {c c'} (m : c ∈ PlaneCocycles (PlaneCharacter x A t)) (m' : c' ∈ PlaneCocycles (PlaneCharacter x A t)) (o : c ∘ z ∘ σ = c' ∘ z ∘ σ) : c = c' := sub_eq_zero.1 ((e4 _ (sub_mem m m')).1 (σ.surjective.injective_comp_right (sub_eq_zero.2 o)))
  have C (i n j) : cf i n j ∘ bd (PlaneCharacter x A t ∘ z - 1) = bd fun s => t (z s) / j.factorial * (x (z s) ^ i / i.factorial * (A (z s) ^ j).coeff n) - cf i n j 1 := (comp_bd_of_odd _ (fun _ => polynomialPowerSeries_coeff_neg) _).trans (congrArg _ (funext fun s => by simp [cf_planeCharacter]))
  have t0 (y) := ((Group.isUnit y).map t).ne_zero
  have c0 : cf 0 0 0 ∘ bd (PlaneCharacter x A t ∘ z - 1) = bd fun s => t (z s) - 1 := by simp [C, cf]
  have c1 : cf 1 0 0 ∘ bd (PlaneCharacter x A t ∘ z - 1) = bd fun s => t (z s) * x (z s) := by simp [C, cf, coeff_one]
  obtain ⟨i₀, xi⟩ := exists_form_generator_ne_zero dn hx x0
  obtain ⟨P, μ, ω, m, p1, p2', p3, p4, p5, p6, p7⟩ := trace_eq_sum_on_kernel_of_form gb sk st (β := β) a0' ((-M).submatrix σ σ) (bd (PlaneCharacter x A t ∘ z - 1)) (fun o => by
      obtain ⟨a, s, q⟩ := exists_eq_units_smul_bd (R := ℂ_[p]) i₀
      simpa [← c1, o, t0, xi] using q fun s => t (z s) * x (z s))
    (fun a b i n => by simp only [submatrix_apply, Matrix.neg_apply, polynomialPowerSeries_coeff_neg, M, of_apply, polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_smul, neg_eq_zero]; exact Finset.sum_eq_zero fun k o => by rw [R1 k (sθ k o), mul_zero])
    (fun a => (congrFun (C 0 1 0) a).trans (by unfold bd; cases finSumFinEquiv.symm a <;> simp [cf, Polynomial.coeff_one])) (fun w o => by obtain ⟨c, m, rfl⟩ := (V w).1 o; exact (V _).2 ⟨_, Zt c m, (W c).symm⟩) (t ≠ 1) (fun o => by
      obtain ⟨i, w⟩ := not_forall.1 fun q => o (MonoidHom.ext (dn t.ker (IsLocallyConstant.isClosed_fiber ht 1) q))
      obtain ⟨a, s, q⟩ := exists_eq_units_smul_bd (R := PolynomialPowerSeries ℂ_[p]⟦X⟧) i
      refine ⟨a, isUnit_of_mul_isUnit_right (show IsUnit (((s : ℤ) : PolynomialPowerSeries ℂ_[p]⟦X⟧) * bd (PlaneCharacter x A t ∘ z - 1) a) by
        rw [← zsmul_eq_mul, ← Units.smul_def, ← q, isUnit_iff_constantCoeff, show constantCoeff ((PlaneCharacter x A t ∘ z - 1) i) = Polynomial.C (t (z i) • rescale (x (z i)) (exp _) - 1) by simp [PlaneCharacter, Polynomial.smul_C], Polynomial.isUnit_C,
          isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, map_sub, map_smul, coeff_rescale]
        simpa [sub_eq_zero] using w)⟩) fun o => by
    obtain rfl := not_not.1 o
    refine ⟨c0.trans (funext fun a => by unfold bd; cases finSumFinEquiv.symm a <;> simp), fun c a b q r => ?_⟩
    rw [show cf 0 0 1 ∘ _ = bd fun s => (A (z s)).coeff 0 by simp [C, cf, coeff_one]] at r
    simp only [c1, MonoidHom.one_apply, one_mul] at q
    have k : b • x + -a • (fun y => (A y).coeff 0) = 0 := by_contra fun n => by
      obtain ⟨i, w⟩ := exists_form_generator_ne_zero dn ⟨(hx.1.const_smul b).add ((hA 0).1.1.const_smul _), fun y o => by simp [hx.2.1 y o, show (A y).coeff 0 = 0 from (hA 0).1.2.1 y o], fun y o w v => by
        simp only [Pi.add_apply, Pi.smul_apply, hx.2.2 y o w v, show (A (y * w)).coeff 0 = _ from (hA 0).1.2.2 y o w v, smul_eq_mul]; ring⟩ n
      obtain ⟨j, s, v⟩ := exists_eq_units_smul_bd (R := ℂ_[p]) i
      exact w (by simp only [Pi.add_apply, Pi.smul_apply, v fun s => x (z s), v fun s => (A (z s)).coeff 0, q, r, smul_eq_mul, Units.smul_def, zsmul_eq_mul]; ring)
    have := (add_mem (((lo_lw_of_support_subset H op sd).g (adP H).zero_mem).smul_mem b (show (x, _) ∈ _ from ⟨pq_of_ho H op hx, dx.symm⟩)) (Submodule.smul_mem _ (-a) (show (_, _) ∈ _ from ⟨pq_of_ho H op (hA 0).1, (hA 0).2.1.symm⟩))).2
    rw [show (b • (x, (0 : Q → ℂ_[p])) + _).1 = 0 from k, ← show 0 = lw d 0 from ((lo_lw_of_support_subset H op sd).g (adP H).zero_mem).zero_mem.2] at this
    obtain rfl : a = 0 := by simpa [x0] using this
    obtain ⟨j, s, v⟩ := exists_eq_units_smul_bd (R := ℂ_[p]) i₀
    exact xi (by simpa [q] using v fun s => x (z s))
  choose b b1 b2 using fun i => (V _).1 ((p2' _).2 ⟨Pi.single i 1, rfl⟩)
  have L (v : _ → PolynomialPowerSeries ℂ_[p]⟦X⟧) : (∑ i, v i • b i) ∘ z ∘ σ = P *ᵥ v := funext fun a => by
    have this (i) : b i (z (σ a)) = P a i := (congrFun (b2 i) a).trans (by simp)
    simp only [Function.comp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, mulVec, dotProduct, mul_comm]
  have S (c) (m : c ∈ PlaneCocycles (PlaneCharacter x A t)) : ∃ v : _ → PolynomialPowerSeries ℂ_[p]⟦X⟧, ∑ i, v i • b i = c := ((p2' _).1 ((V _).2 ⟨c, m, rfl⟩)).imp fun v o => J (sum_mem fun i _ => Submodule.smul_mem _ _ (b1 i)) m ((L v).trans o)
  choose B hB using fun i => S _ (Zd _ (b1 i))
  obtain ⟨F, f⟩ := exists_evaluation_universalCharacter (ub_of_uv pp u)
  have T := pow_mul_tj_eq_trace_pow_sub p2 pp u (f t (IsLocallyConstant.continuous ht)).1 (MonoidHom.ext fun y => ((f t (IsLocallyConstant.continuous ht)).2 y).symm) (θ := θ) (N := M.map (cf 0 0 0)) (s := -ω) (e := -ω) one_ne_zero ⟨fun c m => by
    have := logCombination_mem_of_finiteOrderCharacter H op ht sθ (ad_ex op m)
    refine ⟨lw θ (Function.extend Subtype.val c 0) ∘ Subtype.val, Submodule.subset_span ⟨this.1.comp continuous_subtype_val, this.2.2⟩, funext fun y => (em (y ∈ U)).elim (fun w => (ad_e1 (_ ∘ Subtype.val) ⟨y, w⟩).symm) fun w => (this.2.1 y w).trans (ad_e0 _ w).symm, funext fun i => ?_⟩
    rw [one_smul]
    change lw θ (Function.extend Subtype.val c 0) (z i) = ∑ j, cf 0 0 0 (∑ k ∈ θ.support, θ k • R k (z i) j) * c (z j)
    simp only [lw, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_smul, Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k o => by rw [R2 k (sθ k o) _ c m, Finset.mul_sum]; simp only [mul_assoc], fun w => by
    rw [mu_eq_bd_dotProduct, mu_eq_bd_dotProduct, ← c0, neg_mul, ← p5, ← dotProduct_neg]
    exact congrArg _ (funext fun a => by simpa [mulVec, dotProduct, -Fintype.sum_sum_type] using (σ.sum_comp fun i => cf 0 0 0 (M (σ a) i) * w i).symm), fun _ => (one_mul _).symm⟩
  have n : ((-M).submatrix σ σ).map (cf 0 0 0) = (-M.map (cf 0 0 0)).submatrix σ σ := ext fun _ _ => polynomialPowerSeries_coeff_neg
  have r (Y : Matrix _ _ ℂ_[p]) : (Y.submatrix σ σ).trace = Y.trace := σ.sum_comp fun i => Y i i
  rw [n, r, trace_neg] at p6
  rw [n, sq, submatrix_mul_equiv, r, neg_mul_neg, ← sq] at p7
  refine ⟨b, μ, (of B)ᵀ, -ω, m, ⟨Fintype.linearIndependent_iff.2 fun v o => congrFun (p1 ((L v).symm.trans (by rw [o]; exact (mulVec_zero P).symm))), (Submodule.span_le.2 (Set.range_subset_iff.2 b1)).antisymm fun c m =>
    (Submodule.mem_span_range_iff_exists_fun _).2 (S c m), fun i => ⟨?_, ?_⟩⟩, p4, by have := T 1; simp only [pow_one] at this; linear_combination this - p6, by linear_combination T 2 + p7⟩
  · rw [← J (Zt _ (b1 i)) (Submodule.smul_of_tower_mem _ (μ i) (b1 i)) ((W _).symm.trans (p3 i _ (b2 i)))]
    exact (sub_sub_cancel (a0 α β ∘ b i) _).symm ▸ ac sθ _ (b1 i)
  · rw [show ∑ j, (of B)ᵀ j i • b j = _ from hB i]
    exact (sub_sub_cancel (aw ∘ b i) _).symm ▸ ac sd _ (b1 i)
end ProPGrothendieck.SO.P

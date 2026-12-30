import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.TruncatedWhittaker

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.Main.Top
namespace QuadraticExpSeries
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ} (h : n + 1 < m) {v : Pl k} {a : Multiset ℂ} {p : AdicGeneralLinear v m → ℂ} {A E : G k m → ℂ}

lemma blockEmbedding_integral_subgroup (h : n ≤ m) {κ : AdicGeneralLinear v n} (hκ : κ ∈ KO v n) : up h κ ∈ KO v m := by
  have key : ∀ κ ∈ KO v n, ∀ a c, ‖(up h κ).val a c‖ ≤ 1 := fun κ hκ a c => by
    rw [((reductionTheory_matrix_holds _ m).up n h κ).2.2.2.2 a c]
    split_ifs
    · exact (((adelicAnalysis_aux_three_holds k n).ko v κ).1 hκ _ _).1
    · simp
    · simp
  refine ((adelicAnalysis_aux_three_holds k m).ko v _).2 fun a c => ⟨key κ hκ a c, ?_⟩
  have : (up h κ).inv = (up h κ⁻¹).val := by rw [map_inv]; rfl
  rw [this]; exact key _ (inv_mem hκ) a c
lemma det_integral_subgroup {κ : AdicGeneralLinear v n} (hκ : κ ∈ KO v n) : ‖κ.val.det‖ = 1 := by
  have key : ∀ κ ∈ KO v n, ‖κ.val.det‖ ≤ 1 := by
    rintro _ ⟨x, rfl⟩
    refine ((adelic_analysis_basis_statement k).nrm v _).1.2 ?_
    rw [show (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype x).val.det = (v.adicCompletionIntegers k).subtype x.val.det from
      (RingHom.map_det _ _).symm]
    exact x.val.det.2
  have e : ‖κ.val.det‖ * ‖κ⁻¹.val.det‖ = 1 := by rw [← norm_mul, ← det_mul]; simp
  have := key _ (inv_mem hκ)
  exact le_antisymm (key _ hκ) (by nlinarith [norm_nonneg κ.val.det])
lemma sph_dia_mul_up (hp : Sph v h a p) (w : (v.adicCompletion k)ˣ) (x : AdicGeneralLinear v (n + 1)) : p (blockScalarDiagonal m w * up h.le x) = p (up h.le x) * p (blockScalarDiagonal m w) := by
  have M := reductionTheory_matrix_holds (v.adicCompletion k) m
  rw [scalarMatrix_mul_comm₇]
  by_cases hw : ‖w.val‖ = 1
  · have K : (blockScalarDiagonal m w : AdicGeneralLinear v m) ∈ KO v m := ((adelicAnalysis_aux_three_holds k m).ko v _).2 fun a b => by
      rw [show (blockScalarDiagonal m w : AdicGeneralLinear v m).inv = (blockScalarDiagonal m w⁻¹ : AdicGeneralLinear v m).val from rfl, scalarMatrix_val_eq_smul_one₂, scalarMatrix_val_eq_smul_one₂]
      simp only [Matrix.smul_apply, one_apply]; split_ifs <;> simp [hw]
    have := hp.1 _ K 1
    rw [one_mul, hp.2.1] at this
    exact (hp.1 _ K _).trans (by rw [show p (blockScalarDiagonal m w) = 1 from this, mul_one])
  · have e : ‖lastRow₄ (blockScalarDiagonal m w : AdicGeneralLinear v m)‖ ≠ 1 := by
      rw [← one_mul (blockScalarDiagonal m w), M.lrow, scalarMatrix_val_eq_smul_one₂, vecMul_smul, vecMul_one, norm_smul, hp.2.2.1 1 (by simp [hp.2.1]), mul_one]; exact hw
    rw [not_not.1 (mt (hp.2.2.1 _) e), mul_zero]
    exact not_not.1 (mt (hp.2.2.1 _) (by rwa [Proofs₂.LastRowFamilies.lr M (by omega) _ _ (partialMirabolic_blockEmbedding h x)]))
def HasCentralBlockFactor (p : AdicGeneralLinear v m → ℂ) (A : G k m → ℂ) : Prop :=
  ∀ w g x, gv v g = 1 → A (blockScalarDiagonal m w * up h.le (g * finitePlaceEmbedding v x)) = p (up h.le x) * A (blockScalarDiagonal m w * up h.le g)
lemma hasCentralBlockFactor_of_spherical (hp : Sph v h a p) (hE : Fac v p E) : HasCentralBlockFactor h p E := fun w g x hg => by
  obtain ⟨u, hu⟩ : ∃ u, gv v (blockScalarDiagonal m w : G k m) = blockScalarDiagonal m u := ⟨_, map_scalarMatrix₂ _ w⟩
  have e : gv v (blockScalarDiagonal m w * up h.le g * (finitePlaceEmbedding v (blockScalarDiagonal m u))⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, hu, localComponent_blockEmbedding₂, hg, map_one, ((adelicAnalysis_aux_three_holds k m).jF v _).2.1]; simp
  have e1 := hE _ (blockScalarDiagonal m u) e
  have e2 := hE _ (blockScalarDiagonal m u * up h.le x) e
  rw [inv_mul_cancel_right] at e1
  rw [map_mul, ← mul_assoc, inv_mul_cancel_right, ← Proofs₂.RankinSelbergPairLocalFactors.up_jFin, mul_assoc, ← map_mul] at e2
  rw [e1, e2, sph_dia_mul_up h hp, mul_assoc]
lemma hasCentralBlockFactor_centralIntegral (ζ : (Ad k)ˣ → ℂ) (hE : HasCentralBlockFactor h p E) : HasCentralBlockFactor h p (cz ζ E) := fun w g x hg => by
  simp only [cz, cv, ← integral_const_mul]
  congr 1; ext z
  rw [← scalarMatrix_mul_comm₇, ← scalarMatrix_mul_comm₇, ← mul_assoc (blockScalarDiagonal m z), ← mul_assoc (blockScalarDiagonal m z), ← scalarMatrix_map_mul₃, hE _ g x hg]; ring
lemma exists_scalar_mul_partialMirabolic_decomp (hA : WhA A) {l : ℕ} (hl : l ≤ n + 1) {γ : GL (Fin m) k} (hγ : MemScalarMulPartialMirabolic l γ) :
    ∃ (c : kˣ) (b : GL (Fin (n + 1)) k), IsUnipotentFromRow l b ∧ ∀ g, A (rat γ * g) = A (rat (blockScalarDiagonal m c) * (up h.le (rat b) * g)) := by
  have M := reductionTheory_matrix_holds k m
  obtain ⟨c, hc⟩ := hγ
  obtain ⟨y, b, hy, e⟩ := (M.qz (n + 1) h.le _).1 (Proofs₂.LastRowFamilies.mirabolicChain_mono hc hl)
  refine ⟨c⁻¹, b, ((M.up _ h.le b).2.1 l hl).1 ?_, fun g => ?_⟩
  · rw [← inv_mul_cancel_left y (up h.le b), ← e]
    exact (M.qs l).2.1 _ _ ((M.qs l).2.2 _ (Proofs₂.LastRowFamilies.qs_of_unipotent hy.1)) hc
  · have : γ = y * (blockScalarDiagonal m c⁻¹ * up h.le b) := by
      rw [scalarMatrix_mul_comm₇, ← mul_assoc, ← e, ← scalarMatrix_mul_comm₇, ← mul_assoc, ← scalarMatrix_map_mul₃, inv_mul_cancel, scalarMatrix_one₃, one_mul]
    rw [this, map_mul, mul_assoc, whittaker_rational_invariant hA _ _ (Proofs₂.LastRowFamilies.qs_of_unipotent hy.1), map_mul, rat_up, mul_assoc]
lemma whittaker_rational_mul_eq_scalar_mul (hA : WhA A) {γ : GL (Fin m) k} (hγ : MemScalarMulPartialMirabolic 0 γ) : ∃ c : kˣ, ∀ g, A (rat γ * g) = A (rat (blockScalarDiagonal m c) * g) := by
  obtain ⟨c, hc⟩ := hγ
  refine ⟨c⁻¹, fun g => ?_⟩
  rw [← whittaker_rational_invariant hA _ (rat (blockScalarDiagonal m c⁻¹) * g) hc, ← mul_assoc, ← map_mul, ← scalarMatrix_mul_comm₇, ← mul_assoc, ← scalarMatrix_map_mul₃, inv_mul_cancel, scalarMatrix_one₃, one_mul]
lemma exp_jFin (s : ℝ) (x : AdicGeneralLinear v n) : Real.exp (s * lnd (finitePlaceEmbedding v x : G k n)) = ‖x.val.det‖ ^ s := by
  rw [Proofs₂.BandIdentityComparison.logDet_localEmbed_eq_log_norm_det adelicAnalysis_aux_three_holds adelic_analysis_logarithm_statement,
    Real.rpow_def_of_pos (norm_pos_iff.2 (GeneralLinearGroup.det x).ne_zero : 0 < ‖x.val.det‖), mul_comm]
def term (A : G k m → ℂ) (γ : RationalCosetSpace k m 0) (g : G k (n + 1)) : ℂ :=
  Real.exp ((n / 2 - (m + 1) : ℝ) * lnd g) * if MemScalarMulPartialMirabolic n γ.out then A (rat γ.out * up h.le g) else 0
lemma converseSeries_eq_finsum (ζ : (Ad k)ˣ → ℂ) (g : G k (n + 1)) : ConverseSeries h ζ E g = ∑ᶠ γ, term h (cz ζ E) γ g := mul_finsum ..
lemma term_fac (hA : WhA A) (hF : HasCentralBlockFactor h p A) (γ : RationalCosetSpace k m 0) (g : G k (n + 1)) :
    ∃ (b : AdicGeneralLinear v (n + 1)) (C : ℂ), lastRow₄ b = lastRow₄ (gv v g) ∧ ∀ x, term h A γ (g * finitePlaceEmbedding v x) = wv v h p (b * x) * C := by
  by_cases hγ : MemScalarMulPartialMirabolic n γ.out
  swap
  · exact ⟨gv v g, 0, rfl, fun x => by simp [term, hγ]⟩
  obtain ⟨c, b, hb, H⟩ := exists_scalar_mul_partialMirabolic_decomp h hA n.le_succ hγ
  obtain ⟨g', e, e'⟩ : ∃ g' : G k (n + 1), gv v g' = 1 ∧ rat b * g = g' * finitePlaceEmbedding v (gv v (rat b * g)) :=
    ⟨rat b * g * (finitePlaceEmbedding v (gv v (rat b * g)))⁻¹, by rw [map_mul, map_inv, ((adelicAnalysis_aux_three_holds k _).jF v _).2.1, mul_inv_cancel], (inv_mul_cancel_right _ _).symm⟩
  refine ⟨gv v (rat b * g), Real.exp ((n / 2 - (m + 1) : ℝ) * lnd g') * A (rat (blockScalarDiagonal m c) * up h.le g'), ?_, fun x => ?_⟩
  · rw [map_mul]
    exact Proofs₂.LastRowFamilies.lr (reductionTheory_matrix_holds _ _) n.succ_pos _ _
      ((((reductionTheory_matrix_holds _ _).map _ (pv v)).2.2.2 _).2.2.1 n ((((reductionTheory_matrix_holds k _).map _ (algebraMap k (Ad k))).2.2.2 b).2.2.1 n hb))
  · generalize gv v (rat b * g) = u at e'
    rw [term, ite_eq_left hγ, H, ← logNormDet_rational_mul_eq b, ← map_mul, ← mul_assoc, e', mul_assoc g', ← map_mul, rat, map_scalarMatrix₂, hF _ _ _ e, logNormDet_mul₂, mul_add,
      Real.exp_add, exp_jFin, wv]
    push_cast; ring
lemma ser_j (hA : WhA A) (hF : HasCentralBlockFactor h p A) (x : AdicGeneralLinear v (n + 1)) : ser 0 0 A (up h.le (finitePlaceEmbedding v x)) = p (up h.le x) * ser 0 0 A 1 := by
  rw [ser, ser, mul_finsum]
  refine finsum_congr fun γ => ?_
  split_ifs with hγ
  · obtain ⟨c, H⟩ := whittaker_rational_mul_eq_scalar_mul hA hγ
    have := hF (Units.map (algebraMap k (Ad k)).toMonoidHom c) 1 x (map_one _)
    rw [H, H, rat, map_scalarMatrix₂]
    simpa using this
  · simp
lemma ser_ne (hs : St_ser k) (hA : Band A) (h0 : ∀ c : kˣ, 0 ≤ (A (rat (blockScalarDiagonal m c))).re) (h1 : 0 < (A 1).re) : ser 0 0 A 1 ≠ 0 := by
  have M := reductionTheory_matrix_holds k m
  have u : IsUnipotentFromRow 0 (Quotient.out (⟦1⟧ : RationalCosetSpace k m 0)) := by
    have := QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq (⟦1⟧ : RationalCosetSpace k m 0)))
    rw [one_mul, inv_mem_iff] at this
    exact Subgroup.closure_induction (fun _ h => h) (M.qs 0).1 (fun x y _ _ => (M.qs 0).2.1 x y) (fun x _ => (M.qs 0).2.2 x) this
  have u' : MemScalarMulPartialMirabolic 0 (Quotient.out (⟦1⟧ : RationalCosetSpace k m 0)) := ⟨1, by rwa [scalarMatrix_one₃, one_mul]⟩
  have e : (if MemScalarMulPartialMirabolic 0 (Quotient.out (⟦1⟧ : RationalCosetSpace k m 0)) then A (rat (Quotient.out (⟦1⟧ : RationalCosetSpace k m 0)) * 1) else 0) = A 1 := by
    rw [ite_eq_left u', whittaker_rational_invariant hA.wh _ _ u]
  intro z
  have := congrArg re z
  rw [ser, finsum_eq_sum _ (hA.fin' hs 0 1), re_sum, zero_re] at this
  refine (Finset.sum_pos' (fun γ _ => ?_) ⟨⟦1⟧, ?_, by rwa [e]⟩).ne' this
  · split_ifs with hγ
    · obtain ⟨c, H⟩ := whittaker_rational_mul_eq_scalar_mul hA.wh hγ
      rw [H, mul_one]; exact h0 c
    · simp
  · rw [Set.Finite.mem_toFinset, Function.mem_support, e]
    exact fun c => h1.ne' (by rw [c, zero_re])
end QuadraticExpSeries
open QuadraticExpSeries

theorem s_V (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (hs : St_ser k) (hc : ConvolutionProperties k) : St_V k := by
  intro n m h S a ε ζ E hE hζ
  have hA : Band (cz ζ E) := band_cz hc ⟨hE.fn.1.1, hE.fn.2.1, hE.cpt⟩ hE.fn.1 hζ
  have hi : Integrable ζ .haar := hζ.1.integrable_of_hasCompactSupport hζ.2.1
  have fin (g) : (Function.support fun γ => term h (cz ζ E) γ g).Finite :=
    (hA.fin' hs n (up h.le g)).subset fun γ hγ => right_ne_zero_of_mul hγ
  refine ⟨⟨?_, fun γ g hγ => ?_, fun v hv x hx g => ?_, ?_⟩, fun v hv g hg ϖ hϖ i hi => ?_, ?_⟩
  · have := continuous_logNormDet₂ (k := k) (m := n + 1)
    exact Continuous.mul (by fun_prop) ((hA.ser_cont hs n).comp (Proofs₂.LastRowFamilies.cont_up h.le))
  · rw [ConverseSeries, ConverseSeries, logNormDet_rational_mul_eq, map_mul, ← rat_up, hA.ser_inv hs n
      ⟨1, by rw [scalarMatrix_one₃, one_mul]; exact (((reductionTheory_matrix_holds k m).up _ h.le γ).2.1 n n.le_succ).2 hγ⟩]
  · obtain ⟨-, p, hp, hF⟩ := hE.fac v hv
    rw [converseSeries_eq_finsum, converseSeries_eq_finsum]
    refine finsum_congr fun γ => ?_
    obtain ⟨b, C, -, H⟩ := term_fac h hA.wh (hasCentralBlockFactor_centralIntegral h ζ (hasCentralBlockFactor_of_spherical h hp hF)) γ g
    have := H 1
    rw [map_one, mul_one, mul_one] at this
    rw [H, this, wv, wv, Units.val_mul, det_mul, norm_mul, det_integral_subgroup hx, mul_one, map_mul, ← hp.1 _ (blockEmbedding_integral_subgroup h.le hx) (up h.le b)]
    rfl
  · obtain ⟨B, hB⟩ := hE.fn.2.2
    have hB' := (hc.one m _ .haar ζ (blockScalarDiagonal m) E hi continuous_adelic_scalarMatrix.measurable hE.fn.1).2.1 0 B hB
    refine ⟨((∫⁻ x, ‖ζ x‖ₑ ∂.haar) * B).toReal, -(n / 2 - (m + 1)), fun g => ?_⟩
    rw [ConverseSeries, norm_mul, mul_comm, neg_neg, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hi.2.ne ENNReal.coe_ne_top) (hA.ser_le hs n hB' _)
  · obtain ⟨-, p, hp, hF⟩ := hE.fac v hv
    have fo := Proofs₂.AsaiPeriod.orbit_finite symmetric_functions_aux_one hi hϖ
    simp only [hk, converseSeries_eq_finsum]
    rw [finsum_mem_eq_finite_toFinset_sum _ fo, sum_finsum_comm _ _ fun x _ => fin _, mul_finsum]
    refine finsum_congr fun γ => ?_
    obtain ⟨b, C, e, H⟩ := term_fac h hA.wh (hasCentralBlockFactor_centralIntegral h ζ (hasCentralBlockFactor_of_spherical h hp hF)) γ g
    have h1 := H 1
    rw [map_one, mul_one, mul_one] at h1
    have h2 := hp.2.2.2.2 b (e ▸ hg) ϖ hϖ i hi
    rw [hk, finsum_mem_eq_finite_toFinset_sum _ fo] at h2
    simp only [H]
    rw [h1, ← mul_assoc, ← h2, Finset.sum_mul]
    rfl
  · have R := centralIntegral_re_nonneg_and_pos hE.fn.1.1 hζ hE.pos.2
    have W := norm_pos_iff.2 (ser_ne hs hA (fun c => (R c).1) (by simpa [scalarMatrix_one₃] using (R 1).2 rfl hE.pos.1))
    refine ⟨‖ser 0 0 (cz ζ E) 1‖ / 2, half_pos W, fun v hv ϖ hϖ r => ?_⟩
    obtain ⟨ha, p, hp, hF⟩ := hE.fac v hv
    by_contra! N
    have hq : 0 < √(q v) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)))
    have e := congrArg norm (hp.2.2.2.1 ϖ hϖ r)
    rw [wv, ← exp_jFin, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, norm_div, ha, norm_pow, norm_real,
      Real.norm_of_nonneg hq.le, one_div, inv_pow, ← pow_mul] at e
    generalize (blockScalarDiagonal n (ϖ ^ r) : AdicGeneralLinear v (n + 1)) = d at e N
    have hX := Real.exp_pos ((n / 2 - (m + 1) : ℝ) * lnd (finitePlaceEmbedding v d : G k (n + 1)))
    have hQ := pow_pos hq (n * r)
    have := hA.ser_zero hs h (finitePlaceEmbedding v d) (c := ‖ser 0 0 (cz ζ E) 1‖ / 2 / (√(q v) ^ (n * r) * Real.exp ((n / 2 - (m + 1) : ℝ) * lnd (finitePlaceEmbedding v d : G k (n + 1)))))
      n le_rfl fun y hy => by
        have := (N y hy).le
        rw [ConverseSeries, logNormDet_unipotent_mul hy, norm_mul, norm_real, Real.norm_of_nonneg hX.le] at this
        rw [le_div_iff₀ (mul_pos hQ hX)]
        linarith
    rw [ser_j h hA.wh (hasCentralBlockFactor_centralIntegral h ζ (hasCentralBlockFactor_of_spherical h hp hF)), norm_mul, le_div_iff₀ (mul_pos hQ hX)] at this
    have e' := (mul_eq_one_iff_eq_inv₀ hQ.ne').2 e
    have := congrArg (· * ‖ser 0 0 (cz ζ E) 1‖) e'
    linarith
end GeneralLinearForms.Steinberg

import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.LocalNormTrace
section
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.F
section abs
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
def eT : AddChar K Circle where
  toFun q := Circle.exp (-(2 * Real.pi * (Algebra.trace ℚ K q : ℚ)))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [← Circle.exp_add]; congr 1; simp [mul_add, add_comm]
lemma eT_eq_one {q : K} : eT q = 1 ↔ ∃ m : ℤ, Algebra.trace ℚ K q = m := by
  change Circle.exp _ = 1 ↔ _
  rw [Circle.exp_neg, inv_eq_one, Circle.exp_eq_one]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have : ((Algebra.trace ℚ K q : ℚ) : ℝ) = m := by
    apply mul_left_cancel₀ (a := 2 * Real.pi) (by positivity); rw [h]; ring
  exact_mod_cast this
lemma eT_int (a : 𝓞 K) : eT (a : K) = 1 := by
  obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (Algebra.isIntegral_trace (L := ℚ) a.isIntegral_coe)
  exact eT_eq_one.2 ⟨m, hm.symm⟩
lemma exists_den : ∃ N : 𝓞 K, N ≠ 0 ∧ ∀ q : K, (∀ a : 𝓞 K, eT (q * a) = 1) → ∃ b : 𝓞 K, (b : K) = N * q := by
  let B := (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) (integralBasis K)
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) (S := K) B
  refine ⟨N, nonZeroDivisors.coe_ne_zero N, fun q h => ?_⟩
  choose c hc using hN
  choose m hm using fun i => eT_eq_one.1 (h (RingOfIntegers.basis K i))
  refine ⟨∑ i, m i • c i, ?_⟩
  conv_rhs => rw [← B.sum_repr q]
  rw [Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have : B.repr q i = m i := by
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, integralBasis_apply]; exact hm i
  rw [this]
  have h2 : ((c i : 𝓞 K) : K) = (N : 𝓞 K) * B i := (hc i).trans (Algebra.smul_def _ _)
  simp [h2, Algebra.smul_def]; ring
def IsPolarPartApprox (x : FinitePlaceCompletion v) (q : K) : Prop :=
  Valued.v (x - algebraMap K _ q) ≤ 1 ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K q ≤ 1
lemma exists_ap (x : FinitePlaceCompletion v) : ∃ q, IsPolarPartApprox x q := by
  obtain ⟨q, h1, h2⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (Pi.single (M := fun v => AdelicSymplecticBasics.Fv K v) v x)
    ((Set.finite_singleton v).eventually_cofinite_notMem.mono fun w hw => by
      rw [Pi.single_eq_of_ne hw]; simp) {v} one_pos
  refine ⟨q, (SymplecticTransfer.mem_int_iff _).2 (by simpa [AdelicSymplecticBasics.toV] using h1 v (by simp)), fun w hw => ?_⟩
  have := h2 w (by simpa using hw)
  rw [Pi.single_eq_of_ne hw, zero_sub, norm_neg] at this
  rw [← val_alg]; exact (SymplecticTransfer.mem_int_iff _).2 this
def Std (ψ : AddChar (FinitePlaceCompletion v) Circle) : Prop := (∀ y, Valued.v y ≤ 1 → ψ y = 1) ∧ ∀ a : K,
  (∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K a ≤ 1) → ψ (algebraMap K _ a) = eT a
lemma Std.eq {ψ : AddChar (FinitePlaceCompletion v) Circle} (h : Std ψ) {x q} (a : IsPolarPartApprox x q) : ψ x = eT q := by
  rw [← sub_add_cancel x (algebraMap K _ q), AddChar.map_add_eq_mul, h.1 _ a.1, one_mul, h.2 q a.2]
lemma Std.uniq {ψ ψ' : AddChar (FinitePlaceCompletion v) Circle} (h : Std ψ) (h' : Std ψ') : ψ = ψ' :=
  DFunLike.ext _ _ fun x => (h.eq (exists_ap x).choose_spec).trans (h'.eq (exists_ap x).choose_spec).symm
lemma ap_eq {x : FinitePlaceCompletion v} {q q' : K} (h : IsPolarPartApprox x q) (h' : IsPolarPartApprox x q') : eT q = eT q' := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (q - q') fun w => by
    by_cases e : w = v
    · rw [e, ← val_alg, map_sub, ← sub_sub_sub_cancel_left _ _ x]
      exact Valuation.map_sub_le _ h'.1 h.1
    · exact Valuation.map_sub_le _ (h.2 w e) (h'.2 w e)
  rw [show q = q' + a by rw [RingOfIntegers.coe_eq_algebraMap, ha]; ring, AddChar.map_add_eq_mul, eT_int, mul_one]
lemma exists_std (v : HeightOneSpectrum (𝓞 K)) : ∃ ψ : AddChar (FinitePlaceCompletion v) Circle, Std ψ := by
  choose r hr using exists_ap (v := v)
  have h0 : ∀ y, Valued.v y ≤ 1 → eT (r y) = 1 := fun y hy =>
    (ap_eq (hr y) (q' := 0) ⟨by simpa using hy, by simp⟩).trans (AddChar.map_zero_eq_one _)
  have h1 : ∀ x y, eT (r (x + y)) = eT (r x) * eT (r y) := fun x y => by
    rw [ap_eq (hr _) (q' := r x + r y) ⟨by
      rw [map_add, add_sub_add_comm]; exact Valuation.map_add_le _ (hr x).1 (hr y).1,
      fun w hw => Valuation.map_add_le _ ((hr x).2 w hw) ((hr y).2 w hw)⟩, AddChar.map_add_eq_mul]
  have h2 : ∀ a : K, (∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.valuation K a ≤ 1) →
      eT (r (algebraMap K _ a)) = eT a := fun a ha => ap_eq (hr _) ⟨by simp, ha⟩
  let ψ : AddChar (FinitePlaceCompletion v) Circle := ⟨fun x => eT (r x), h0 0 (by simp), h1⟩
  have e : ∀ x, ψ x = eT (r x) := fun x => by rw [AddChar.coe_mk]
  exact ⟨ψ, fun y hy => (e y).trans (h0 y hy), fun a ha => (e _).trans (h2 a ha)⟩
lemma cont_of_triv {ψ : AddChar (FinitePlaceCompletion v) Circle} {n : ℤ} (h : ∀ y, Valued.v y ≤ exp n → ψ y = 1) :
    Continuous ψ := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [((open_le v n).preimage (continuous_sub_right x)).mem_nhds (x := x) (by simp)] with y hy
  rw [← add_sub_cancel x y, AddChar.map_add_eq_mul, h _ hy, mul_one]
lemma triv_of_cont {ψ : AddChar (FinitePlaceCompletion v) Circle} (h : Continuous ψ) :
    ∃ n : ℤ, ∀ y, Valued.v y ≤ exp n → ψ y = 1 := by
  have h' : Continuous fun x => (ψ x : ℂ) := continuous_subtype_val.comp h
  obtain ⟨n, hn⟩ := small v ((h'.tendsto' 0 1 (by simp))
    (Metric.ball_mem_nhds (1 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨n, fun y hy => Circle.ext (no_small fun k => ?_)⟩
  have := hn (k • y) (by
    rw [nsmul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (int_le (isIntegral_natCast k))).trans hy)
  simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, AddChar.map_nsmul_eq_pow, Circle.coe_pow] using this
lemma std_bd : ∃ N : 𝓞 K, N ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 K)) (ψ : AddChar (FinitePlaceCompletion v) Circle) (n : ℤ),
    Std ψ → 0 < n → (∀ y, Valued.v y ≤ exp n → ψ y = 1) → v.valuation K N * exp n ≤ 1 := by
  obtain ⟨N, h0, hN⟩ := exists_den (K := K)
  refine ⟨N, h0, fun v ψ n hψ hn h => ?_⟩
  obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective K (exp n)
  obtain ⟨q, hq⟩ := exists_ap x
  have e : v.valuation K q = exp n := by
    rw [← val_alg, ← sub_sub_cancel x (algebraMap K _ q), Valuation.map_sub_eq_of_lt_left, hx]
    exact hq.1.trans_lt (hx ▸ exp_lt_exp.2 hn)
  obtain ⟨b, hb⟩ := hN q fun a => by
    rw [← hψ.2 _ fun w hw => by rw [map_mul]; exact mul_le_one' (hq.2 w hw) (w.valuation_le_one a)]
    refine h _ ?_
    rw [val_alg, map_mul, e]
    exact mul_le_of_le_one_right' (v.valuation_le_one a)
  rw [← e, ← map_mul, ← hb]; exact v.valuation_le_one b
lemma Std.ne {ψ : AddChar (FinitePlaceCompletion v) Circle} (h : Std ψ) : ψ ≠ 1 := fun e => by
  obtain ⟨N, h0, hN⟩ := std_bd (K := K)
  have h1 : v.valuation K N ≠ 0 := by simpa using h0
  have := hN v ψ (|log (v.valuation K N)| + 1) h (by positivity) (by simp [e])
  rw [← exp_log h1, log_exp, ← exp_add, ← exp_zero, exp_le_exp] at this
  have := neg_abs_le (log (v.valuation K N)); omega
lemma sSup_iff {ψ : AddChar (FinitePlaceCompletion v) Circle} (h : Continuous ψ) (h1 : ψ ≠ 1) (n : ℤ) :
    (∀ y, Valued.v y ≤ exp n → ψ y = 1) ↔ n ≤ sSup {n : ℤ | ∀ y, Valued.v y ≤ exp n → ψ y = 1} := by
  have b : BddAbove {n : ℤ | ∀ y, Valued.v y ≤ exp n → ψ y = 1} := by
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 h1
    refine ⟨log (Valued.v y), fun m hm => not_lt.1 fun l => hy (hm y ?_)⟩
    by_cases z : Valued.v y = 0
    · simp [z]
    · rw [← exp_log z]; exact exp_le_exp.2 l.le
  exact ⟨fun a => le_csSup b a, fun a y hy => Int.csSup_mem (triv_of_cont h) b y (hy.trans (exp_le_exp.2 a))⟩
lemma val_one_ae {N : K} (h : N ≠ 0) : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, v.valuation K N = 1 :=
  (FiniteAdeleRing.isUnit_iff.1 (FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.mk0 N h)).isUnit).2.mono
    fun v hv => (val_alg v N).symm.trans hv

variable {L : Type} [Field L] [NumberField L] {c : K →+* L}
def PlacesOverHom (c : K →+* L) (v : HeightOneSpectrum (𝓞 K)) : Finset (HeightOneSpectrum (𝓞 L)) :=
  Set.Finite.toFinset (s := {w | PlaceLiesOverAlong₂ c v w}) ((Ideal.finite_factors (I := v.asIdeal.map (RingOfIntegers.mapRingHom c))
    (mt (Ideal.map_eq_bot_iff_of_injective fun _ _ e => RingOfIntegers.ext
      (c.injective (congrArg (fun t : 𝓞 L => (t : L)) e))).1 v.ne_bot)).subset
      fun w (hw : PlaceLiesOverAlong₂ c v w) => Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 hw.ge))
lemma mem_placesOverHom {w} : w ∈ PlacesOverHom c v ↔ PlaceLiesOverAlong₂ c v w := Set.Finite.mem_toFinset _
def exT (w : PlacesOverHom c v) : FinitePlaceCompletion v →+* FinitePlaceCompletion w.1 := (mem_placesOverHom.1 w.2).ex.choose
lemma isContinuousExtension_placesOverHom (w : PlacesOverHom c v) : Ex c (exT w) := (mem_placesOverHom.1 w.2).ex.choose_spec
theorem trace_sum (v) (a : L) : letI := c.toAlgebra; algebraMap K (FinitePlaceCompletion v) (Algebra.trace K L a) =
    ∑ w : PlacesOverHom c v, (letI := (exT w).toAlgebra; Algebra.trace (FinitePlaceCompletion v) (FinitePlaceCompletion w.1) (algebraMap L _ a)) :=
  letI := c.toAlgebra; letI := fun w : PlacesOverHom c v => (exT w).toAlgebra
  AutomorphicRepresentationsGL.trace_eq_sum_loc (PlacesOverHom c v) (fun _ => mem_placesOverHom) (fun w => (isContinuousExtension_placesOverHom w).1) (fun w => (isContinuousExtension_placesOverHom w).2) a
theorem norm_prod (v) (a : L) : letI := c.toAlgebra; algebraMap K (FinitePlaceCompletion v) (Algebra.norm K a) =
    ∏ w : PlacesOverHom c v, (letI := (exT w).toAlgebra; Algebra.norm (FinitePlaceCompletion v) (algebraMap L (FinitePlaceCompletion w.1) a)) :=
  letI := c.toAlgebra; letI := fun w : PlacesOverHom c v => (exT w).toAlgebra
  AutomorphicRepresentationsGL.norm_eq_prod_loc (PlacesOverHom c v) (fun _ => mem_placesOverHom) (fun w => (isContinuousExtension_placesOverHom w).1) (fun w => (isContinuousExtension_placesOverHom w).2) a
theorem finrank_sum (v) : letI := c.toAlgebra;
    ∑ w : PlacesOverHom c v, (letI := (exT w).toAlgebra; Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion w.1)) = Module.finrank K L := by
  let _ := c.toAlgebra
  let _ := fun w : PlacesOverHom c v => (exT w).toAlgebra
  have := fun w : PlacesOverHom c v => (isContinuousExtension_placesOverHom w).fin
  obtain ⟨β, -⟩ := AutomorphicRepresentationsGL.exists_basis (PlacesOverHom c v) (fun _ => mem_placesOverHom) (fun w => (isContinuousExtension_placesOverHom w).1) (fun w => (isContinuousExtension_placesOverHom w).2)
    (Module.finBasis K L)
  rw [← Module.finrank_pi_fintype, Module.finrank_eq_card_basis β, Fintype.card_fin]
lemma Std.tr {ψ : AddChar (FinitePlaceCompletion v) Circle} (h : Std ψ) (w : PlacesOverHom c v) : letI := (exT w).toAlgebra;
    Std (ψ.compAddMonoidHom (Algebra.trace (FinitePlaceCompletion v) (FinitePlaceCompletion w.1)).toAddMonoidHom) := by
  let _ := c.toAlgebra
  refine ⟨fun y hy => h.1 _ ((isContinuousExtension_placesOverHom w).tr_int hy), fun a ha => ?_⟩
  have h1 := h.2 (Algebra.trace K L a) fun u hu => by
    rw [← val_alg, trace_sum]
    refine Valuation.map_sum_le _ fun t _ => (isContinuousExtension_placesOverHom t).tr_int ((val_alg _ _).trans_le (ha _ fun e => hu ?_))
    exact HeightOneSpectrum.ext ((mem_placesOverHom.1 t.2).symm.trans (e ▸ mem_placesOverHom.1 w.2))
  rw [trace_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ w), AddChar.map_add_eq_mul, h.1 (∑ _ ∈ _, _)
    (Valuation.map_sum_le _ fun t ht => (isContinuousExtension_placesOverHom t).tr_int ((val_alg _ _).trans_le
      (ha _ fun e => Finset.ne_of_mem_erase ht (Subtype.ext e)))), mul_one] at h1
  refine h1.trans ?_
  have : IsScalarTower ℚ K L := .of_algebraMap_eq fun q => by simp
  change Circle.exp _ = Circle.exp _
  rw [Algebra.trace_trace]
end abs
end WeilDeligneTheory.F
end
end
section
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter MeasureTheory
noncomputable section
namespace WeilDeligneTheory.F
variable {x y : Pt}
instance (x : Pt) : BorelSpace x.K := ⟨rfl⟩
lemma psi_std (x : Pt) : Std (psi x) := Classical.epsilon_spec (p := IsStd x) (exists_std x.v)
lemma psi_tr (h : x.IsLocalExtension y) (b : y.K) : psi y b = psi x (x.tr y b) := by
  let w : PlacesOverHom (inc h.1) x.v := ⟨y.v, mem_placesOverHom.2 (liesOver_inclusion_of_le h)⟩
  rw [(psi_std y).uniq ((psi_std x).tr w), tr_eq h.1 (isContinuousExtension_placesOverHom w)]; rfl
lemma exists_haar (x : Pt) {c : ℝ} (hc : 0 < c) : ∃ dx : Measure x.K, dx.IsAddHaarMeasure ∧ dx.real x.O = c := by
  let K₀ : TopologicalSpace.PositiveCompacts x.K :=
    ⟨⟨x.O, compact_O x.v⟩, ⟨0, mem_interior_iff_mem_nhds.2 ((open_le x.v 0).mem_nhds (by simp))⟩⟩
  refine ⟨ENNReal.ofReal c • Measure.addHaarMeasure K₀, Measure.IsAddHaarMeasure.smul _ (by simpa)
    ENNReal.ofReal_ne_top, ?_⟩
  rw [measureReal_def, Measure.smul_apply, show x.O = K₀ from rfl, Measure.addHaarMeasure_self]
  simp [hc.le]
lemma trivial_iff_le_conductor (x : Pt) {ψ} (h : GoodPsi x ψ) (n : ℤ) :
    (∀ y : x.K, Valued.v y ≤ exp n → ψ y = 1) ↔ n ≤ nPsi x ψ := sSup_iff h.1 h.2 n
lemma psi_good (x : Pt) : GoodPsi x (psi x) := ⟨cont_of_triv (n := 0) (psi_std x).1, (psi_std x).ne⟩
end WeilDeligneTheory.F
namespace WeilDeligneTheory
theorem psi' : T.Psi where
  std x := ⟨⟨_, F.psi_std x, fun _ h => F.Std.uniq h (F.psi_std x)⟩, F.psi_good x⟩
  tr _ _ := F.psi_tr
  sd x _ _ := Classical.epsilon_spec (F.exists_haar x (Real.rpow_pos_of_pos
    (Nat.cast_pos.2 (zero_lt_one.trans (one_lt_residueCard₁₃ _ _))) _))
  additiveCharacterLevel x _ := F.trivial_iff_le_conductor x
  ae k _ := by
    obtain ⟨N, h0, hN⟩ := F.std_bd (K := k)
    filter_upwards [F.val_one_ae (N := (N : k)) (by simpa using h0)] with v hv
    have g := F.psi_good (ptV k v)
    refine le_antisymm (not_lt.1 fun l => ?_) ((F.trivial_iff_le_conductor _ g 0).1 (F.psi_std _).1)
    have := hN v _ 1 (F.psi_std (ptV k v)) one_pos ((F.trivial_iff_le_conductor _ g 1).2 l)
    rw [hv, one_mul, ← exp_zero, exp_le_exp] at this
    omega
end WeilDeligneTheory
end
end

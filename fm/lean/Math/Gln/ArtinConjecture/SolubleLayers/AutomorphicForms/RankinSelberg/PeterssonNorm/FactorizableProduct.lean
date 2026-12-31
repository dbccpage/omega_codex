import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.EulerFactors
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.Smoothing
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.Limit
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF Cu IsSmoothBoundedCuspidal PartialWhittakerCoefficient pW AeS)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ continuous_localComponent₂)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter qV IsArchimedeanUnitriangular)
open SymplecticTransfer (UniT supA IntegralGLSubgroup PrincipalCongruenceSubgroupGL)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)

theorem exists_schwartz : ∃ (a : SchwartzMap (RankinSelbergTheory.ArchimedeanRowVector K (Fin n)) ℂ), RankinSelbergTheory.ArchimedeanFourierTransform₂ a 0 ≠ 0 ∧ ∀ x, (‖a x‖ : ℂ) = a x := by
  obtain ⟨b⟩ : Nonempty (ContDiffBump (0 : RankinSelbergTheory.ArchimedeanRowVector K (Fin n))) := ⟨default⟩
  refine ⟨(b.hasCompactSupport.comp_left (g := Complex.ofReal) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), ?_,
    fun x => congrArg Complex.ofReal (Complex.norm_of_nonneg b.nonneg)⟩
  show RankinSelbergTheory.ArchimedeanFourierTransform₂ (fun x => (b x : ℂ)) 0 ≠ 0
  simp only [RankinSelbergTheory.ArchimedeanFourierTransform₂, dotProduct_zero, show LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI (0 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) = 0 by simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI], mul_zero, Circle.exp_zero, Circle.coe_one, mul_one, integral_complex_ofReal]
  exact_mod_cast b.integral_pos.ne'

def point {v : RankinSelbergTheory.Pl K} (p : IwasawaCoordinates n v) : GLv (Fin (n + 1)) v := emb n.le_succ (SymplecticTransfer.tμ n v p.1 * p.2.1)

theorem measurable_point {S : Finset (RankinSelbergTheory.Pl K)} (v : S) : Measurable fun p : Space n S => point (p.2 v) := by
  refine Measurable.comp (g := point) (measurable_from_prod_countable_right fun μ => Continuous.measurable ?_) ((measurable_pi_apply v).comp measurable_snd)
  have := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_cont (v := v.1) n.le_succ
  unfold point; dsimp only; fun_prop

variable {C : Kind K (n + 1)} {a : SchwartzMap (RankinSelbergTheory.ArchimedeanRowVector K (Fin (n + 1))) ℂ}

def BoundedCuspFunction.val (x : BoundedCuspFunction C) (p : Space n C.S) : ℂ := x.w p.1 * ∏ v : C.S, x.W v (point (p.2 v))

theorem BoundedCuspFunction.measurable_val (x : BoundedCuspFunction C) : Measurable x.val :=
  (x.pure.cont_inf.measurable.comp measurable_fst).mul (Finset.measurable_prod _ fun v _ => (x.pure.cont v.1).measurable.comp (measurable_point v))

variable (C) in
theorem exists_weight (pos : ∀ x, (‖a x‖ : ℂ) = a x) : ∃ ρ l : Space n C.S → ℝ, Measurable ρ ∧ Measurable l ∧ ∀ (x y : BoundedCuspFunction C) (ε : ℝ) p,
    total C.S a x.w y.w x.W y.W (1 + ε) p = x.val p * conj (y.val p) * (ρ p ^ 2 * Real.exp (l p * ε) : ℝ) := by
  have ad : Measurable fun p : Space n C.S => RankinSelbergTheory.adI p.1 := RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.measurable.comp measurable_fst
  refine ⟨fun p => √(‖RankinSelbergTheory.ZetaIntegralConvergence₂.c0 a p.1‖ * RankinSelbergTheory.adI p.1 * ∏ v : C.S, (SymplecticTransfer.δnh v.1 (p.2 v).1 ^ 2)⁻¹),
    fun p => Real.log (RankinSelbergTheory.adI p.1) + ∑ v : C.S, Real.log ‖(point (p.2 v)).val.det‖, ?_, ?_, fun x y ε p => ?_⟩
  · exact ((((RankinSelbergTheory.ZetaIntegralConvergence₂.c0_cont a.continuous).norm.measurable.comp measurable_fst).mul ad).mul (Finset.measurable_prod _ fun v _ =>
      (measurable_of_countable fun μ : Fin n → ℤ => (SymplecticTransfer.δnh v.1 μ ^ 2)⁻¹).comp ((measurable_pi_apply v).comp measurable_snd).fst)).sqrt
  · exact ad.log.add (Finset.measurable_sum _ fun v _ => (Units.continuous_val.matrix_det.norm.measurable.comp (measurable_point v)).log)
  have a0 := RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos p.1
  have loc (v : C.S) : iwasawaCoordFunction (fun h => finFactor x.W y.W (1 + ε) v.1 (emb n.le_succ h)) (p.2 v) = ((SymplecticTransfer.δnh v.1 (p.2 v).1 ^ 2)⁻¹ : ℝ) *
      (x.W v (point (p.2 v)) * conj (y.W v (point (p.2 v))) * Real.exp (Real.log ‖(point (p.2 v)).val.det‖ * ε)) := by
    rw [← Real.rpow_def_of_pos (norm_pos_iff.2 (GeneralLinearGroup.det_ne_zero _)), Complex.ofReal_cpow (norm_nonneg _), iwasawaCoordFunction, finFactor,
      Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left]; rfl
  rw [Real.sq_sqrt (by positivity), total, infFactor, ← Complex.ofReal_cpow a0.le, Real.rpow_add a0, Real.rpow_one, Real.rpow_def_of_pos a0]
  simp only [loc, add_mul, Finset.sum_mul, Real.exp_add, Real.exp_sum, Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_mul_distrib, BoundedCuspFunction.val,
    map_mul, map_prod, RankinSelbergTheory.ZetaIntegralConvergence₂.c0, pos]
  ring

section
variable (m : Measure (Space n C.S)) (ρ : Space n C.S → ℝ) (μ : Measure (G1 K (Fin (n + 1)))) (κ : ℂ)

def Holds (P : BoundedCuspFunction C → Prop) : Prop := ∀ x y, P x → P y → MemLp (fun p => x.val p * ρ p) 2 m ∧
  ∫ p, x.val p * ρ p * conj (y.val p * ρ p) ∂m = κ * ∫ g, x.φ g.1 * conj (y.φ g.1) ∂μ

variable {m ρ μ κ} {P Q : BoundedCuspFunction C → Prop}

theorem Holds.of_limit {l : Space n C.S → ℝ} (mρ : Measurable ρ) (ml : Measurable l) {T : BoundedCuspFunction C → BoundedCuspFunction C → ℝ → Space n C.S → ℂ}
    (hT : ∀ x y ε p, T x y (1 + ε) p = x.val p * conj (y.val p) * (ρ p ^ 2 * Real.exp (l p * ε) : ℝ))
    (H : ∀ x y, P x → P y → (∀ σ, 1 < σ → Integrable (T x y σ) m) ∧
      Tendsto (fun σ => ∫ p, T x y σ p ∂m) (𝓝[>] 1) (𝓝 (κ * ∫ g, x.φ g.1 * conj (y.φ g.1) ∂μ))) : Holds m ρ μ κ P := by
  obtain ⟨ε, -, e0, te⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let u (x : BoundedCuspFunction C) (i : ℕ) (p : Space n C.S) : ℂ := x.val p * ρ p * Real.exp (l p * ε i)
  have eq (x y i j p) : u x i p * conj (u y j p) = T x y (1 + (ε i + ε j)) p := by
    simp only [u, hT, map_mul, Complex.conj_ofReal, mul_add, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  have gt (i j) : 1 < 1 + (ε i + ε j) := by linarith [e0 i, e0 j]
  have t : Tendsto (fun q : ℕ × ℕ => 1 + (ε q.1 + ε q.2)) (atTop ×ˢ atTop) (𝓝[>] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using ((te.comp tendsto_fst).add (te.comp tendsto_snd)).const_add 1, .of_forall fun q => gt _ _⟩
  have lim (x y) (hx : P x) (hy : P y) := (H x y hx hy).2.comp t
  simp only [Function.comp_def, ← eq] at lim
  have gl (x) (hx : P x) : GramLim m (u x) fun p => x.val p * ρ p := by
    refine ⟨fun i => memLp_of_mul_conj (Measurable.aestronglyMeasurable ?_) ?_, fun p => ?_, _, lim x x hx hx⟩
    · exact (x.measurable_val.mul mρ.complex_ofReal).mul (ml.mul_const _).exp.complex_ofReal
    · simpa only [eq] using (H x x hx hx).1 _ (gt i i)
    · simpa only [mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one] using (te.const_mul (l p)).rexp.ofReal.const_mul (x.val p * ρ p)
  exact fun x y hx hy => ⟨(gl x hx).memLp, (gl x hx).integral_eq (gl y hy) (lim x y hx hy)⟩

variable [IsFiniteMeasure μ]

theorem Holds.approx (h : Holds m ρ μ κ P) (ex : ∀ x, Q x → ∃ u, Approx u x ∧ ∀ i, P (u i)) : Holds m ρ μ κ Q := by
  choose u ap p using ex
  have lim (x y hx hy) : Tendsto (fun q : ℕ × ℕ => ∫ p, (u x hx q.1).val p * ρ p * conj ((u y hy q.2).val p * ρ p) ∂m) (atTop ×ˢ atTop)
      (𝓝 (κ * ∫ g, x.φ g.1 * conj (y.φ g.1) ∂μ)) := by
    refine Tendsto.congr (fun q => (h _ _ (p x hx q.1) (p y hy q.2)).2.symm) (Tendsto.const_mul κ ?_)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C.B * C.B) (.of_forall fun q => ?_) (.of_forall fun q => .of_forall fun g => ?_)
      (integrable_const _) (.of_forall fun g => (((ap x hx).φ g.1).comp tendsto_fst).mul (((ap y hy).φ g.1).comp tendsto_snd).star)
    · exact (((u x hx q.1).pure.cu.cont.mul (u y hy q.2).pure.cu.cont.star).comp continuous_subtype_val).aestronglyMeasurable
    · exact norm_mul_le_of_le (BoundedCuspFunction.bdd _ _) ((Complex.norm_conj _).trans_le (BoundedCuspFunction.bdd _ _))
  have gl (x hx) : GramLim m (fun i p => (u x hx i).val p * ρ p) fun p => x.val p * ρ p :=
    ⟨fun i => (h _ _ (p x hx i) (p x hx i)).1, fun q => (((ap x hx).w _).mul (tendsto_finset_prod _ fun v _ => (ap x hx).W _ _)).mul_const _, _, lim x x hx hx⟩
  exact fun x y hx hy => ⟨(gl x hx).memLp, (gl x hx).integral_eq (gl y hy) (lim x y hx hy)⟩

theorem Holds.all (h : Holds m ρ μ κ fun x => IsSmoothBoundedCuspidal x.φ ∧ ∀ v, Lev (x.W v)) (T) (sub : T ⊆ C.S) : Holds m ρ μ κ fun x => ∀ v ∉ T, Lev (x.W v) := by
  induction T using Finset.induction_on with
  | empty => exact h.approx fun x l => x.approx_inf fun v => l v (Finset.notMem_empty v)
  | insert v T _ ih =>
    rw [Finset.insert_subset_iff] at sub
    refine (ih sub.2).approx fun x l => (x.approx_fin sub.1).imp fun u hu => ⟨hu.1, fun i w m => ?_⟩
    rcases eq_or_ne w v with rfl | ne
    · exact (hu.2 i).1
    · exact (hu.2 i).2 w ne ▸ l w (by simp [ne, m])

end

theorem petersson (S : Finset (RankinSelbergTheory.Pl K)) {μ₁ : Measure (G1 K (Fin (n + 1)))} {D₁} (hμ₁ : μ₁.IsHaarMeasure) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K _) D₁ μ₁) :
    ∃ c : (ArchimedeanGL₃ K (n + 1) → ℂ) → (ArchimedeanGL₃ K (n + 1) → ℂ) → ℂ, ∀ C : Kind K (n + 1), C.S = S → ∀ U : Unram n S C.χ, U.IsCasselmanShalikaOutside C.W → ∀ x y : BoundedCuspFunction C,
      ∫ g in D₁, x.φ g.1 * conj (y.φ g.1) ∂μ₁ = c x.w y.w * U.r * ∏ v ∈ S, intN fun h => x.W v (emb n.le_succ h) * conj (y.W v (emb n.le_succ h)) := by
  obtain ⟨ν, hν⟩ := (RankinSelbergTheory.L1.sec K (n + 1)).1
  have := hν.1
  have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K _ μ₁ D₁ hμ₁ hD).1⟩
  obtain ⟨a, a0, pos⟩ := exists_schwartz (K := K) (n := n + 1)
  obtain ⟨c, c0, H⟩ := exists_limit S hν a0 hμ₁ hD
  refine ⟨fun w w' => (∫ x, infFactor a w w' 1 x ∂ν) / c, ?_⟩
  rintro C rfl U cs x y
  replace cs (x : BoundedCuspFunction C) : U.IsCasselmanShalikaOutside x.W := fun v m => x.off v m ▸ cs v m
  have lev (x : BoundedCuspFunction C) (v) (m : v ∉ C.S) : Lev (x.W v) := ⟨1, one_pos, fun κ k => RankinSelbergTheory.cs_K (cs x v m) (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ k)⟩
  obtain ⟨ρ, l, mρ, ml, hT⟩ := exists_weight C pos
  have h := Holds.all (m := spaceMeasure C.S ν) (μ := μ₁.restrict D₁) (κ := c / U.r)
    (.of_limit (T := fun x y => total C.S a x.w y.w x.W y.W) mρ ml hT fun x y hx hy => H U C.ω x.pure y.pure (cs x) (cs y) hx hy x.cen y.cen) _ subset_rfl
  have eq (p) : x.val p * ρ p * conj (y.val p * ρ p) = total C.S a x.w y.w x.W y.W 1 p := by
    have := hT x y 0 p
    rw [add_zero] at this
    simp only [this, map_mul, Complex.conj_ofReal, mul_zero, Real.exp_zero, mul_one, Complex.ofReal_pow]; ring
  obtain ⟨mx, val⟩ := h x y (lev x) (lev y)
  simp only [eq] at val
  rw [integral_total x.pure y.pure ((mx.integrable_mul (h y y (lev y) (lev y)).1.star).congr (.of_forall eq))] at val
  simp only [finFactor, Complex.ofReal_one, sub_self, SymplecticTransfer.E2.normDetPow_zero, mul_one] at val
  have alg (A B P : ℂ) (e : A * B = c / U.r * P) : P = A / c * U.r * B := by
    have := U.ne
    field_simp at e ⊢
    linear_combination -e
  exact alg _ _ _ val

end ArtinSoluble.X.A12.Norm

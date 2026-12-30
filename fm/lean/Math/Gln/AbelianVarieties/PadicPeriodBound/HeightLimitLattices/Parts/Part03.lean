import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.DistancesToSteps
import Gln.AbcConjecture.Foundations.JetTheory.PowerMap
import Gln.AbcConjecture.Foundations.JetTheory.DenseCore
import Gln.AbcConjecture.Foundations.JetTheory.BandCurves
import Gln.AbcConjecture.Foundations.HarderNarasimhan.SectionSpans.Spans

open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.Nm
open AbcFoundations HCone AbcFoundations.JetTheory AbcFoundations.HarderNarasimhan
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)}

theorem hR_lip (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F) (s) {c : ℝ}
    (h : ∀ v ∈ N, dist (z v) (z' v) ≤ c) : dist (hR p N z s) (hR p N z' s) ≤ N.card * c := by
  refine (hInf_lip p _ _ _ _).trans ?_
  rw [Finset.sum_map, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
  rw [Function.leftInverse_invFun (rat p).injective]
  exact h v hv

theorem bandA (B : Bands p M) (hm : B.m = logMeasure₂ p) {d d' : Vec p} (hd : LinearIndependent (ZMod p) ![d, d'])
    (ne : ∀ v, planeLine₂ p d d' v ≠ 0) (N : Finset (OnePoint (ZMod p))) {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ p)
    (h3 : 2 * x ≤ N.card) (s : ZMod p) :
    dist (hR p N (fun v => B.F 1 (planeLine₂ p d d' v)) s) ((N.card : ℝ≥0) • B.F 1 (planeLine₂ p d d' s)) ≤
      2 * N.card * √(Real.log (p / x)) + 2 * x * √(Real.log p) := by
  have one : IsBoundedBorelProfile p 1 := IsBoundedBorelProfile.const 1
  let γ : ℝ → ℝ≥0 := (Iio x).indicator 1
  have hγ : IsBoundedBorelProfile p γ := one.indicator measurableSet_Iio
  have nI : ∀ y : ℝ, 1 ≤ y → y ≤ p → ∀ v, nrm (B.F ((Ici y).indicator 1) (planeLine₂ p d d' v)) = √(Real.log (p / y)) :=
    fun y a b v => by
      have hδ := one.indicator (measurableSet_Ici (a := y))
      rw [← logInt a b, ← integral_indicator_one measurableSet_Ici, ← Real.sqrt_sq (nrm_nonneg _), ← coneInner_self,
        B.inner_lineBand_lineBand hδ hδ (ne v), hm]
      congr 2
      ext μ
      by_cases h : μ ∈ Ici y <;> simp [h]
  have d1 : ∀ v, dist (B.F γ (planeLine₂ p d d' v)) (B.F 1 (planeLine₂ p d d' v)) = √(Real.log (p / x)) := fun v => by
    have : (1 : ℝ → ℝ≥0) = γ + (Ici x).indicator 1 := by
      rw [← compl_Iio]; exact (indicator_self_add_compl _ _).symm
    conv_lhs => rw [this]
    rw [B.F_add hγ (one.indicator measurableSet_Ici) (ne v), dist_box_self, nI x h1 h2]
  have se : {μ | γ μ ≠ 0} = Iio x := by ext μ; simp [γ]
  let β : ℝ → ℝ≥0 := (Iio x).indicator Real.toNNReal
  have hβ : IsBoundedBorelProfile p β := IsBoundedBorelProfile.id.indicator measurableSet_Iio
  have βx : ∀ μ, (β μ : ℝ) ≤ x := fun μ => by
    by_cases h : μ ∈ Iio x
    · simp only [β, indicator_of_mem h, Real.coe_toNNReal']
      exact max_le (le_of_lt h) (by linarith)
    · simp only [β, indicator_of_notMem h, NNReal.coe_zero]; linarith
  have nβ : ∀ v, nrm (B.F β (planeLine₂ p d d' v)) ≤ x * √(Real.log p) := fun v => by
    rw [← Real.sqrt_sq (nrm_nonneg _), ← coneInner_self, B.inner_lineBand_lineBand hβ hβ (ne v), ← Real.sqrt_sq (zero_le_one.trans h1),
      ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ((integral_mono_of_nonneg (g := fun _ => x ^ 2) (.of_forall fun μ => by positivity)
      (integrable_const _) (.of_forall fun μ => ?_)).trans ?_)
    · beta_reduce
      rw [pow_two]; exact mul_le_mul (βx μ) (βx μ) (by positivity) (by linarith)
    · have e : B.m.real univ = B.m.real (Ici 1) := by
        refine measureReal_congr (ae_eq_univ.2 (measure_mono_null ?_ B.m_supp)).symm
        exact compl_subset_compl.2 Ico_subset_Ici_self
      rw [integral_const, e, hm, logMeasure₂, logInt le_rfl (h1.trans h2), div_one, smul_eq_mul, mul_comm]
  have h₁ : IsBoundedBorelProfile p fun μ => N.card * γ μ - μ.toNNReal := (hγ.smul N.card).sub measurable_real_toNNReal
  have cs := B.curve_small_weight hd hγ N (fun μ hμ => by
    by_cases h : μ ∈ Iio x
    · have := mem_Iio.1 h
      right; simp only [γ, indicator_of_mem h, Pi.one_apply, NNReal.coe_one, mul_one]
      exact ⟨by linarith, hμ.1⟩
    · exact .inl (indicator_of_notMem h _)) (OnePoint.coe_ne_infty s)
  have sp : (N.card : ℝ≥0) • B.F γ (planeLine₂ p d d' s) =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (planeLine₂ p d d' s) ⊞₂ B.F β (planeLine₂ p d d' s) := by
    rw [← B.F_smul hγ _ (ne _), ← B.F_add h₁ hβ (ne _)]
    congr 1
    funext μ
    by_cases h : μ ∈ Iio x
    · have := mem_Iio.1 h
      have l : μ.toNNReal ≤ N.card := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
      simp only [β, γ, Pi.add_apply, Pi.smul_apply, indicator_of_mem h, Pi.one_apply, smul_eq_mul, mul_one,
        tsub_add_cancel_of_le l]
    · simp only [β, γ, Pi.add_apply, Pi.smul_apply, indicator_of_notMem h, smul_eq_mul, mul_zero, zero_tsub, add_zero]
  have a1 := hR_lip N (fun v => B.F 1 (planeLine₂ p d d' v)) (fun v => B.F γ (planeLine₂ p d d' v)) s
    fun v _ => ((dist_comm _ _).trans (d1 v)).le
  have a2 : dist (hR p N (fun v => B.F γ (planeLine₂ p d d' v)) s) ((N.card : ℝ≥0) • B.F γ (planeLine₂ p d d' s)) ≤
      2 * x * √(Real.log p) := by
    rw [cs, sp, se]
    refine (dist_box _ _ _ _).trans ?_
    have := dist_triangle_right (B.F β (planeLine₂ p d d' OnePoint.infty)) (B.F β (planeLine₂ p d d' s)) 0
    have b1 := nβ OnePoint.infty
    have b2 := nβ s
    rw [dist_self]
    unfold nrm at b1 b2
    linarith
  have a3 := HCone.dist_smul (N.card : ℝ≥0) (B.F γ (planeLine₂ p d d' s)) (B.F 1 (planeLine₂ p d d' s))
  rw [d1, NNReal.coe_natCast] at a3
  linarith [dist_triangle4 (hR p N (fun v => B.F 1 (planeLine₂ p d d' v)) s) (hR p N (fun v => B.F γ (planeLine₂ p d d' v)) s)
    ((N.card : ℝ≥0) • B.F γ (planeLine₂ p d d' s)) ((N.card : ℝ≥0) • B.F 1 (planeLine₂ p d d' s))]

theorem exactA (hp : 3 ≤ p) (W : LeveledPartitionPartyModel (Kb p)) {E E' : JetTheory.NameSampleSpace → ZMod p} (he : JetTheory.Unif (pair E E'))
    (N : Finset (OnePoint (ZMod p))) {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ p) (h3 : 2 * x ≤ N.card) (s : ZMod p) :
    dist (hR p N (fun v => FZ W (planeLine E E' v)) s) ((N.card : ℝ≥0) • FZ W (planeLine E E' (s : OnePoint (ZMod p)))) ≤
      2 * N.card * √(Real.log (p / x)) + 2 * x * √(Real.log p) := by
  classical
  obtain ⟨c⟩ := exists_core (by
    obtain ⟨α, h⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (Kb p))
    exact ⟨α, by simpa using h⟩) W
  obtain ⟨D⟩ := exists_digits (W := c.W')
  have u := FormMemberDigits.unif_pair (ι := .refl ℕ) (FormMemberDigits.indep_e (p := p))
  obtain ⟨g, hg⟩ := conj' u.1 he.1 fun a => (u.2 a).trans (he.2 a).symm
  obtain ⟨rfl, rfl⟩ : variableMap₂ g (form p (.refl ℕ) (JetTheory.e p 0)) = E ∧ variableMap₂ g (form p (.refl ℕ) (JetTheory.e p 1)) = E' :=
    ⟨congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have ne : ∀ v, planeLine₂ p (JetTheory.e p 0) (JetTheory.e p 1) v ≠ 0 := fun v => by
    induction v using OnePoint.rec with
    | infty => exact Finsupp.single_ne_zero.2 one_ne_zero
    | coe s => exact fun h => by simpa [planeLine₂, JetTheory.e] using DFunLike.congr_fun h 0
  have line : ∀ v, c.inc (((D.B (.refl ℕ)).move g).F 1 (planeLine₂ p (JetTheory.e p 0) (JetTheory.e p 1) v)) =
      FZ W (planeLine (variableMap₂ g (form p (.refl ℕ) (JetTheory.e p 0))) (variableMap₂ g (form p (.refl ℕ) (JetTheory.e p 1))) v) := fun v => by
    have uv := FormMemberDigits.unif_form (ι := .refl ℕ) (ne v)
    rw [Bands.move_F, D.link _ 1 _ (IsBoundedBorelProfile.const 1) (ne v), D.eqv 1 (IsBoundedBorelProfile.const 1) g _ uv]
    refine (congrArg c.inc (D.one _ (uv.variableMap₃ g))).trans ((c.inclusion_variableFiltration (uv.variableMap₃ g).1).trans (congrArg _ ?_))
    induction v using OnePoint.rec with
    | infty => rfl
    | coe s => simp only [planeLine₂, planeLine, form_add, form_smul, ZMod.natCast_zmod_val]; rfl
  have := bandA ((D.B (.refl ℕ)).move g) ((D.m_eq _).trans (D.m_log hp)) FormMemberDigits.indep_e ne N h1 h2 h3 s
  rw [← c.isometry_inc.dist_eq, c.inc_smul, line] at this
  refine le_trans (le_of_eq (congrArg (dist · _) ?_)) this
  simp only [← line]
  exact hInf_hom p _ _ _ c.φ (c.lg Unit)

theorem finB (N : Finset (ZMod p)) (z : OnePoint (ZMod p) → M.F) (R : ℕ) (hz : ∀ v, IsIntegerLabel (z v) R) (a : ℝ) (m : ℕ)
    (hm : 2 * (N.card * R) + 1 ≤ m) : ∃ Γ : M.Sub (Fin m),
    (∀ s, ((m : ℝ) - (2 * (N.card * R) + 1)) * val ((hR p (N.map ⟨_, OnePoint.coe_injective⟩) z s).step a) ≤ FiniteLengthSystem.lg Γ) ∧
    ∀ s ∉ N, (Γ.map (fun (_ : Unit) (i : Fin m) => ((s.val : Kb p)) ^ (i : ℕ)) : M.Sub Unit) ≤
      (hR p (N.map ⟨_, OnePoint.coe_injective⟩) z (s : OnePoint (ZMod p))).step a := by
  set N₁ : Finset (OnePoint (ZMod p)) := N.map ⟨_, OnePoint.coe_injective⟩
  let D := ofNodes (N₁.map (rat p)) (fun v => z (Function.invFun (rat p) v)) R
  have RR : D.RR = N.card * R := by simp [D, Data.RR, ofNodes, N₁]
  have off : ∀ s ∉ N₁, D.Off (pt (rat p s)) := fun s hs => ⟨pt_ne_zero _, fun v h => hs (by
    have := (lin_nodeMat_eq_zero _ _).1 h
    exact (Finset.mem_map' (rat p)).1 (this ▸ ((N₁.map (rat p)).equivFin.symm v).2))⟩
  set e := min (D.idx a) (2 * D.RR + 1) with he
  have st : ∀ s ∉ N₁, (hR p N₁ z s).step a = (D.Gam e).map (evRow (pt (rat p s)) e) := fun s hs => by
    rw [hR, hInf_int p _ _ _ (R := R) fun v _ => hz _]
    refine (D.labelWordSubbundle_fib_off (D.idx a) (off s hs)).trans ?_
    rcases le_total (D.idx a) (2 * D.RR + 1) with l | l
    · rw [he, min_eq_left l]
    · rw [he, min_eq_right l, D.ev_Gam_top (off s hs) l, D.ev_Gam_top (off s hs) (Nat.lt_succ_self _)]
  have em : e ≤ 2 * (N.card * R) + 1 := RR ▸ min_le_right _ _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (em.trans hm)
  have inf : OnePoint.infty ∉ N₁ := by simp [N₁]
  refine ⟨D.GeneratedSections e (e + j), fun s => ?_, fun s hs => ?_⟩
  · have l : val ((hR p N₁ z s).step a) = D.rho e := by
      rw [← Fil.law_Ici, hR, hInf_law p _ _ _ (rat p OnePoint.infty), Fil.law_Ici, ← D.length_eval_sections (off _ inf), ← st _ inf]
      rfl
    have r0 : 0 ≤ D.rho e := l ▸ RkLat.val_nonneg _
    have g0 : 0 ≤ FiniteLengthSystem.lg (D.Gam e) := RkLat.val_nonneg (D.Gam e)
    have em' : (e : ℝ) ≤ 2 * (N.card * R) + 1 := by exact_mod_cast em
    rw [l, D.length_GammaJ]
    push_cast
    nlinarith
  · rw [st _ (by simpa [N₁] using hs), ← SectionSpans.ev_span (pt_ne_zero _) (Nat.le_add_right e j)]
    refine le_of_eq (congrArg (PP.Sub.map · _) ?_)
    funext _ i
    change _ = (algebraMap (ZMod p) (Kb p) s) ^ (i : ℕ) * 1 ^ _
    rw [one_pow, mul_one, ← map_natCast (algebraMap (ZMod p) (Kb p)), ZMod.natCast_zmod_val]

end HeightLimitLattices.Nm

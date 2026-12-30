import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.GammaBounds
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalSelfDuality
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
section
open Complex Filter
noncomputable section
namespace RankinSelbergTheory.GammaVerticalStrips
theorem gam_rec (C : ℝ) : ∀ (k : ℕ) (a b : ℝ), (∀ w : ℂ, a + k ≤ w.re → w.re ≤ b + k → 1 ≤ |w.im| → ‖Gamma w‖ ≤ C) →
    ∀ w : ℂ, a ≤ w.re → w.re ≤ b → 1 ≤ |w.im| → ‖Gamma w‖ * (1 + |w.im|) ^ k ≤ C * 2 ^ k := by
  intro k
  induction k with
  | zero => intro a b h w h1 h2 h3; simpa using h w (by simpa using h1) (by simpa using h2) h3
  | succ k ih =>
    intro a b h w h1 h2 h3
    have h' := ih (a + 1) (b + 1) (fun w' h1' h2' h3' => h w' (by push_cast at *; linarith)
      (by push_cast at *; linarith) h3') (w + 1) (by simp; linarith) (by simp; linarith) (by simpa using h3)
    have hw : w ≠ 0 := fun h0 => by rw [h0] at h3; simp at h3; linarith
    rw [Complex.Gamma_add_one w hw, norm_mul] at h'
    have im1 : (w + 1).im = w.im := by simp
    rw [im1] at h'
    have hn : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have : (1 + |w.im|) ≤ 2 * ‖w‖ := by linarith
    have g0 : 0 ≤ ‖Gamma w‖ * (1 + |w.im|) ^ k := by positivity
    calc ‖Gamma w‖ * (1 + |w.im|) ^ (k + 1) = ‖Gamma w‖ * (1 + |w.im|) ^ k * (1 + |w.im|) := by ring
      _ ≤ ‖Gamma w‖ * (1 + |w.im|) ^ k * (2 * ‖w‖) := by gcongr
      _ = 2 * (‖w‖ * ‖Gamma w‖ * (1 + |w.im|) ^ k) := by ring
      _ ≤ 2 * (C * 2 ^ k) := by gcongr
      _ = C * 2 ^ (k + 1) := by ring
theorem gam_dec (a b : ℝ) (N : ℕ) : ∃ C, ∀ w : ℂ, a ≤ w.re → w.re ≤ b → 1 ≤ |w.im| →
    ‖Gamma w‖ * (1 + |w.im|) ^ N ≤ C := by
  obtain ⟨k0, hk0⟩ := exists_nat_ge (1 - a)
  have hc : ContinuousOn Real.Gamma (Set.Icc (a + (N + k0 : ℕ)) (b + (N + k0 : ℕ))) := fun x hx =>
    (Real.differentiableAt_Gamma fun m hm => by
      have : (0:ℝ) ≤ m := m.cast_nonneg
      have := hx.1; push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) N]).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hb : ∀ w : ℂ, a + (N + k0 : ℕ) ≤ w.re → w.re ≤ b + (N + k0 : ℕ) → 1 ≤ |w.im| → ‖Gamma w‖ ≤ |M| := fun w h1 h2 _ => by
    have hpos : 0 < w.re := by push_cast at h1; linarith [Nat.cast_nonneg (α := ℝ) N]
    have := hM _ ⟨h1, h2⟩
    rw [Real.norm_eq_abs] at this
    linarith [LocalFactorsTheory.norm_Gamma_le hpos, le_abs_self (Real.Gamma w.re), le_abs_self M]
  refine ⟨|M| * 2 ^ (N + k0), fun w h1 h2 h3 => ?_⟩
  have := gam_rec |M| (N + k0) a b hb w h1 h2 h3
  have hk : (1 + |w.im|) ^ N ≤ (1 + |w.im|) ^ (N + k0) :=
    pow_le_pow_right₀ (by linarith [abs_nonneg w.im]) (by omega)
  calc _ ≤ ‖Gamma w‖ * (1 + |w.im|) ^ (N + k0) := by gcongr
    _ ≤ _ := this
theorem im_bd {t y : ℝ} (h : 2 * |y| + 2 ≤ |t|) : 2 ≤ |t + y| ∧ 1 + |t| ≤ 2 * (1 + |t + y|) := by
  have := abs_add_le (t + y) (-y)
  simp only [add_neg_cancel_right, abs_neg] at this
  constructor <;> linarith [abs_nonneg y]
theorem gammaReal_decay_vertical_strip (c : ℂ) (a b : ℝ) (N : ℕ) : ∃ e C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → e ≤ |s.im| →
    Gammaℝ (s + c) ≠ 0 ∧ ‖Gammaℝ (s + c)‖ * (1 + |s.im|) ^ N ≤ C := by
  obtain ⟨C1, h1⟩ := gam_dec ((a + c.re) / 2) ((b + c.re) / 2) N
  obtain ⟨C2, h2⟩ := LocalFactorsTheory.cpow_bdd Real.pi_pos (-(b + c.re) / 2) (-(a + c.re) / 2)
  refine ⟨2 * |c.im| + 2, C2 * C1 * 4 ^ N, fun s hs1 hs2 hs3 => ?_⟩
  obtain ⟨i1, i2⟩ := im_bd hs3
  have wim : ((s + c) / 2).im = (s.im + c.im) / 2 := by simp
  have wre : ((s + c) / 2).re = (s.re + c.re) / 2 := by simp
  have him : 1 ≤ |((s + c) / 2).im| := by rw [wim, abs_div]; norm_num; linarith
  have hY : 1 + |s.im| ≤ 4 * (1 + |((s + c) / 2).im|) := by rw [wim, abs_div]; norm_num; linarith
  have g0 : Gamma ((s + c) / 2) ≠ 0 := Complex.Gamma_ne_zero fun m hm => by
    have : ((s + c) / 2).im = 0 := by rw [hm]; simp
    rw [this] at him; norm_num at him
  have p0 : (Real.pi : ℂ) ^ (-(s + c) / 2) ≠ 0 := fun h0 =>
    (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) ((Complex.cpow_eq_zero_iff _ _).1 h0).1
  refine ⟨by rw [Gammaℝ_def]; exact mul_ne_zero p0 g0, ?_⟩
  have b1 := h1 _ (by rw [wre]; linarith) (by rw [wre]; linarith) him
  have b2 := h2 (-(s + c) / 2) (by simp; linarith) (by simp; linarith)
  rw [Gammaℝ_def, norm_mul]
  have e4 : (1 + |s.im|) ^ N ≤ 4 ^ N * (1 + |((s + c) / 2).im|) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hY N
  have n0 : 0 ≤ ‖Gamma ((s + c) / 2)‖ := norm_nonneg _
  have n1 : 0 ≤ ‖(Real.pi : ℂ) ^ (-(s + c) / 2)‖ := norm_nonneg _
  calc ‖(Real.pi : ℂ) ^ (-(s + c) / 2)‖ * ‖Gamma ((s + c) / 2)‖ * (1 + |s.im|) ^ N
      ≤ ‖(Real.pi : ℂ) ^ (-(s + c) / 2)‖ * ‖Gamma ((s + c) / 2)‖ * (4 ^ N * (1 + |((s + c) / 2).im|) ^ N) := by
        gcongr
    _ = ‖(Real.pi : ℂ) ^ (-(s + c) / 2)‖ * (‖Gamma ((s + c) / 2)‖ * (1 + |((s + c) / 2).im|) ^ N) * 4 ^ N := by ring
    _ ≤ C2 * C1 * 4 ^ N := by gcongr; exact (n1.trans b2)
theorem gammaComplex_decay_vertical_strip (c : ℂ) (a b : ℝ) (N : ℕ) : ∃ e C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → e ≤ |s.im| →
    Gammaℂ (s + c) ≠ 0 ∧ ‖Gammaℂ (s + c)‖ * (1 + |s.im|) ^ N ≤ C := by
  obtain ⟨C1, h1⟩ := gam_dec (a + c.re) (b + c.re) N
  obtain ⟨C2, h2⟩ := LocalFactorsTheory.cpow_bdd (by positivity : (0:ℝ) < 2 * Real.pi) (-(b + c.re)) (-(a + c.re))
  refine ⟨2 * |c.im| + 2, 2 * C2 * C1 * 2 ^ N, fun s hs1 hs2 hs3 => ?_⟩
  obtain ⟨i1, i2⟩ := im_bd hs3
  have wim : (s + c).im = s.im + c.im := by simp
  have wre : (s + c).re = s.re + c.re := by simp
  have him : 1 ≤ |(s + c).im| := by rw [wim]; linarith
  have hY : 1 + |s.im| ≤ 2 * (1 + |(s + c).im|) := by rw [wim]; linarith
  have g0 : Gamma (s + c) ≠ 0 := Complex.Gamma_ne_zero fun m hm => by
    have : (s + c).im = 0 := by rw [hm]; simp
    rw [this] at him; norm_num at him
  have p0 : ((2 * Real.pi : ℝ) : ℂ) ^ (-(s + c)) ≠ 0 := fun h0 =>
    (Complex.ofReal_ne_zero.2 (by positivity)) ((Complex.cpow_eq_zero_iff _ _).1 h0).1
  have e2 : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  refine ⟨by rw [Gammaℂ_def, e2]; exact mul_ne_zero (mul_ne_zero two_ne_zero p0) g0, ?_⟩
  have b1 := h1 _ (by rw [wre]; linarith) (by rw [wre]; linarith) him
  have b2 := h2 (-(s + c)) (by simp; linarith) (by simp; linarith)
  rw [Gammaℂ_def, e2, norm_mul, norm_mul]
  have e4 : (1 + |s.im|) ^ N ≤ 2 ^ N * (1 + |(s + c).im|) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hY N
  have n0 : 0 ≤ ‖Gamma (s + c)‖ := norm_nonneg _
  have n1 : 0 ≤ ‖((2 * Real.pi : ℝ) : ℂ) ^ (-(s + c))‖ := norm_nonneg _
  calc ‖(2 : ℂ)‖ * ‖((2 * Real.pi : ℝ) : ℂ) ^ (-(s + c))‖ * ‖Gamma (s + c)‖ * (1 + |s.im|) ^ N
      ≤ ‖(2 : ℂ)‖ * ‖((2 * Real.pi : ℝ) : ℂ) ^ (-(s + c))‖ * ‖Gamma (s + c)‖ * (2 ^ N * (1 + |(s + c).im|) ^ N) := by
        gcongr
    _ = 2 * ‖((2 * Real.pi : ℝ) : ℂ) ^ (-(s + c))‖ * (‖Gamma (s + c)‖ * (1 + |(s + c).im|) ^ N) * 2 ^ N := by
        simp; ring
    _ ≤ 2 * C2 * C1 * 2 ^ N := by
        have b2' : ‖((2 * Real.pi : ℝ) : ℂ) ^ (-(s + c))‖ ≤ C2 := b2
        have h := mul_le_mul b2' b1 (by positivity) (n1.trans b2')
        have hp : (0:ℝ) < 2 * 2 ^ N := by positivity
        nlinarith
end RankinSelbergTheory.GammaVerticalStrips
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C4
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem ext_lR {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h : ∀ᶠ s in lR, f s = g s) : f = g := by
  obtain ⟨x, h⟩ := ev_lR.1 h
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := (x + 1 : ℝ)) (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show x < Complex.re ((x + 1 : ℝ) : ℂ) by simp)] with s hs using h s hs
theorem ev_ne {h : ℂ → ℂ} (hh : Differentiable ℂ h) (h0 : h ≠ 0) (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, h z ≠ 0 := by
  by_contra e
  exact h0 (funext fun z => AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (U := Set.univ)
    (fun z _ => hh.analyticAt z) isPreconnected_univ (Set.mem_univ s) (by simpa using e) (Set.mem_univ z))
theorem cancel {h g : ℂ → ℂ} (hh : Differentiable ℂ h) (h0 : h ≠ 0) {x : ℝ} (hg : ContinuousOn g {s | x < s.re})
    (e : ∀ s : ℂ, x < s.re → h s * g s = 0) (s : ℂ) (hs : x < s.re) : g s = 0 := by
  have o := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show s ∈ {s : ℂ | x < s.re} from hs)
  refine tendsto_nhds_unique_of_eventuallyEq ((hg.continuousAt o).tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ)))
    tendsto_const_nhds ?_
  filter_upwards [ev_ne hh h0 s, nhdsWithin_le_nhds o] with z a b using (mul_eq_zero.1 (e z b)).resolve_left a
theorem mul_ne {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (a : f ≠ 0) (b : g ≠ 0) :
    (fun s => f s * g s) ≠ 0 := fun e =>
  let ⟨z, p, q⟩ := ((ev_ne hf a 0).and (ev_ne hg b 0)).exists; mul_ne_zero p q (congrFun e z)
theorem fr_ne {h : ℂ → ℂ} (hh : Differentiable ℂ h) (h0 : h ≠ 0) : ∃ᶠ s in lR, h s ≠ 0 := fun e =>
  h0 (ext_lR hh (differentiable_const 0) (by simpa using e))
theorem refl_ne {h : ℂ → ℂ} (h0 : h ≠ 0) : (fun s => h (1 - s)) ≠ 0 := fun e =>
  h0 (funext fun s => by simpa using congrFun e (1 - s))
theorem refl_d {h : ℂ → ℂ} (hh : Differentiable ℂ h) : Differentiable ℂ fun s => h (1 - s) :=
  hh.comp ((differentiable_const 1).sub differentiable_id)
def IsInverseEulerProduct (P : Pl K → ℂ[X]) (E : ℂ → ℂ) : Prop := ∃ x : ℝ, ContinuousOn E {s | x < s.re} ∧ ∀ s : ℂ, x < s.re → E s ≠ 0 ∧
  (∀ v, (P v).eval (Xs v s) ≠ 0) ∧ HasProd (fun v => ((P v).eval (Xs v s))⁻¹) (E s)⁻¹
theorem one_le_residueCard₃ (v : Pl K) : 1 ≤ qv v := (one_lt_residueCard₇ v).le
theorem far {C : ℝ} {v : Pl K} {a : ℂ} (h : ‖a‖ ≤ qv v ^ C) {s : ℂ} (hs : C + 2 < s.re) : ‖a * Xs v s‖ ≤ qv v ^ (-2 : ℝ) := by
  rw [norm_mul, norm_residueCard_cpow_neg₂]
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).le).trans ?_
  rw [← Real.rpow_add (residueCard_pos₃ v)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_residueCard₃ v) (by linarith)
theorem euler {P : Pl K → ℂ[X]} {S : Finset (Pl K)} {α : Pl K → Fin n → ℂ} {β : Pl K → Fin m → ℂ} {C : ℝ}
    (h0 : ∀ v, (P v).eval 0 = 1) (h : ∀ v ∉ S, P v = rankinSelbergEulerPolynomial (α v) (β v) ∧ ∀ i j, ‖α v i * β v j‖ ≤ qv v ^ C) : ∃ E, IsInverseEulerProduct P E := by
  obtain ⟨x, hx⟩ := ev_lR.1 ((eventually_all_finset S).2 fun v _ => poly_ev (v := v) (P := P v) fun e => by
    simpa [e] using h0 v)
  have su : Summable fun v : Pl K => 2 * ((n * m : ℕ) * qv v ^ (-2 : ℝ)) :=
    ((summable_residueCard_rpow_neg₂ (F := K) one_lt_two).mul_left _).mul_left _
  have bd : ∀ᶠ v in cofinite, ∀ s ∈ {s : ℂ | max x (C + 2) < s.re},
      ‖(P v).eval (Xs v s) - 1‖ ≤ 2 * ((n * m : ℕ) * qv v ^ (-2 : ℝ)) := by
    filter_upwards [S.finite_toSet.compl_mem_cofinite, su.tendsto_cofinite_zero.eventually_lt_const one_pos] with v hv l s hs
    have p : 0 ≤ ((n * m : ℕ) : ℝ) * qv v ^ (-2 : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).le
    rw [(h v hv).1, rankinSelbergEulerPolynomial_eval, eul, ← Fintype.prod_prod_type' (f := fun i j => 1 - α v i * β v j * Xs v s)]
    simp only [sub_eq_add_neg (1 : ℂ)]
    refine (norm_prod_one_add_sub_one_le _ _).trans (le_trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
      ((le_abs_self _).trans ((Real.abs_exp_sub_one_le (by rw [abs_of_nonneg p]; linarith)).trans_eq
        (by rw [abs_of_nonneg p]))))
    refine (sum_le_card_nsmul _ _ (qv v ^ (-2 : ℝ)) fun x _ => ?_).trans_eq (by simp)
    rw [norm_neg]; exact far ((h v hv).2 _ _) ((le_max_right _ _).trans_lt hs)
  have c : ∀ v, Continuous fun s => (P v).eval (Xs v s) - 1 := fun v =>
    ((P v).continuous.comp (differentiable_neg.const_cpow (.inl qc0)).continuous).sub continuous_const
  have o : IsOpen {s : ℂ | max x (C + 2) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have u := Summable.hasProdLocallyUniformlyOn_one_add o su bd fun v => (c v).continuousOn
  refine ⟨_, max x (C + 2), (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 u).continuousOn
    (Frequently.of_forall fun t => (continuous_finsetProd t fun v _ => continuous_const.add (c v)).continuousOn), fun s hs => ?_⟩
  have nz : ∀ v, (P v).eval (Xs v s) ≠ 0 := fun v => by
    by_cases e : v ∈ S
    · exact hx s ((le_max_left _ _).trans_lt hs) v e
    · rw [(h v e).1, rankinSelbergEulerPolynomial_eval]
      exact prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => one_sub_ne
        ((far ((h v e).2 i j) ((le_max_right _ _).trans_lt hs)).trans_lt
          (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard₇ v) (by norm_num)))
  have sm : Summable fun v => ‖(P v).eval (Xs v s) - 1‖ :=
    su.of_norm_bounded_eventually (bd.mono fun v a => by simpa using a s hs)
  have z := tprod_one_add_ne_zero_of_summable (f := fun v => (P v).eval (Xs v s) - 1) (by simpa using nz) sm
  refine ⟨z, nz, ?_⟩
  have := (multipliable_one_add_of_summable sm).hasProd
  simpa [HasProd] using this.inv₀ z
theorem hp_mod {ι : Type} {f g e : ι → ℂ} {a : ℂ} {S : Finset ι} (h : HasProd f a) (p : ∀ v ∈ S, g v = f v * e v)
    (q : ∀ v ∉ S, g v = f v) : HasProd g (a * ∏ v ∈ S, e v) := by
  classical
  have := h.mul (hasProd_prod_of_ne_finset_one (f := fun v => if v ∈ S then e v else 1) (s := S) fun v hv => if_neg hv)
  rw [prod_congr rfl fun v hv => if_pos hv] at this
  convert this using 2 with v
  split_ifs with z
  exacts [p v z, by rw [mul_one, q v z]]
theorem glue {Q E : ℂ → ℂ} {x₁ : ℝ} (hQ : Continuous Q) (hE : ContinuousOn E {s | x₁ < s.re}) (E0 : ∀ s : ℂ, x₁ < s.re → E s ≠ 0)
    (h : ∀ x y : ℝ, ∃ δ Ψ, Low x y δ Ψ ∧ ∃ (I : ℝ → ℂ → ℂ) (C : ℝ) (N : ℕ), (∀ t, Differentiable ℂ (I t)) ∧
      (∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖I s.im s‖ ≤ C * (1 + |s.im|) ^ N) ∧ ∀ᶠ s in lR, ∀ t, I t s = Q s * Ψ t s * (E s)⁻¹) :
    ∃ f, Differentiable ℂ f ∧ Poly f ∧ ∀ᶠ s in lR, f s = Q s * (E s)⁻¹ := by
  choose δ Ψ L I C N d b e using h
  have cr : ∀ x y t x' y' t' s, I x y t s * Ψ x' y' t' s = I x' y' t' s * Ψ x y t s := fun x y t x' y' t' =>
    congrFun (ext_lR ((d x y t).mul ((L x' y').2.1 t')) ((d x' y' t').mul ((L x y).2.1 t))
      (((e x y).and (e x' y')).mono fun s z => by simp only [z.1, z.2]; ring))
  have nz : ∀ x y (s : ℂ), x ≤ s.re → s.re ≤ y → Ψ x y s.im s ≠ 0 := fun x y s p q =>
    norm_pos_iff.1 ((L x y).1.trans_le ((L x y).2.2 s p q))
  let f : ℂ → ℂ := fun s => I s.re s.re s.im s / Ψ s.re s.re s.im s
  have k : ∀ x y t s, f s * Ψ x y t s = I x y t s := fun x y t s => by
    rw [div_mul_eq_mul_div, cr, mul_div_cancel_right₀ _ (nz _ _ s le_rfl le_rfl)]
  have df : Differentiable ℂ f := fun s => by
    have z := nz _ _ s le_rfl le_rfl
    refine ((d s.re s.re s.im s).div ((L _ _).2.1 _ s) z).congr_of_eventuallyEq ?_
    filter_upwards [((L s.re s.re).2.1 s.im).continuous.continuousAt.eventually_ne z] with u hu
    exact eq_div_of_mul_eq hu (k _ _ _ u)
  refine ⟨f, df, fun x y => ⟨C x y / δ x y, N x y, fun s p q => ?_⟩, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ (L x y).1]
    refine le_trans ?_ (b x y s p q)
    rw [← k, norm_mul]
    exact mul_le_mul_of_nonneg_left ((L x y).2.2 s p q) (norm_nonneg _)
  · obtain ⟨x, hx⟩ := ev_lR.1 (e 0 0)
    refine ev_lR.2 ⟨max x x₁, fun s hs => ?_⟩
    have := cancel (g := fun s => f s * E s - Q s) ((L 0 0).2.1 0) (fun z => nz 0 0 0 le_rfl le_rfl (congrFun z 0))
      (x := max x x₁) ((df.continuous.continuousOn.mul (hE.mono fun s hs => (le_max_right x x₁).trans_lt hs)).sub
        hQ.continuousOn) (fun s hs => by
          have := E0 s ((le_max_right _ _).trans_lt hs)
          rw [mul_sub, ← mul_assoc, mul_comm _ (f s), k, hx s ((le_max_left _ _).trans_lt hs)]
          field_simp; ring) s hs
    rw [eq_mul_inv_iff_mul_eq₀ (E0 s ((le_max_right _ _).trans_lt hs))]
    exact sub_eq_zero.1 this
theorem isFinitePart_of_eventually_eq {P : Pl K → ℂ[X]} {E Q f} (h : IsInverseEulerProduct P E) (e : ∀ᶠ s in lR, f s = Q s * (E s)⁻¹) : LfK P Q f := by
  obtain ⟨x, -, h⟩ := h
  exact ev_lR.1 ((e.and (ev_lR.2 ⟨x, h⟩)).mono fun s z => ⟨_, z.2.2.2, z.1⟩)
theorem eventually_eq_of_isFinitePart {P : Pl K → ℂ[X]} {E Q f} (h : IsInverseEulerProduct P E) (e : LfK P Q f) : ∀ᶠ s in lR, f s = Q s * (E s)⁻¹ := by
  obtain ⟨x, -, h⟩ := h
  exact ((ev_lR.2 e).and (ev_lR.2 ⟨x, h⟩)).mono fun s ⟨⟨a, p, q⟩, z⟩ => by rw [q, p.unique z.2.2]
theorem ent_abs {X : Pl K → Type} {ok : ∀ v, X v → Prop} {Z : ∀ v, X v → ℂ → ℂ} {P : Pl K → ℂ[X]} {E Q : ℂ → ℂ}
    {S : Finset (Pl K)} {x0 : ∀ v, X v} (hQ : Continuous Q) (hE : IsInverseEulerProduct P E)
    (a : ∀ v, ∃ (ι : Type) (_ : Fintype ι) (x : ι → X v), (∀ i, ok v (x i)) ∧
      ∀ᶠ s in lR, (∑ i, Z v (x i) s) * (P v).eval (Xs v s) = 1)
    (b : ∀ v ∉ S, ok v (x0 v)) (c : ∀ᶠ s in lR, ∀ v ∉ S, Z v (x0 v) s * (P v).eval (Xs v s) = 1)
    (d : ∀ x y : ℝ, ∃ δ Ψ, Low x y δ Ψ ∧ ∀ W : ∀ v, X v, (∀ v, ok v (W v)) → (∀ v ∉ S, W v = x0 v) →
      HasPolynomiallyBoundedContinuation x y δ Q Ψ fun v => Z v (W v)) : ∃ f, Differentiable ℂ f ∧ Poly f ∧ LfK P Q f := by
  classical
  choose ι _ x a1 a2 using a
  obtain ⟨x₁, e1, e2⟩ := id hE
  obtain ⟨f, p, q, r⟩ := glue hQ e1 (fun s hs => (e2 s hs).1) fun u y => by
    obtain ⟨δ, Ψ, L, d⟩ := d u y
    let W : (∀ v : S, ι v) → ∀ v, X v := fun i v => if h : v ∈ S then x v (i ⟨v, h⟩) else x0 v
    choose I z C N d1 d2 d3 using fun i => d (W i) (fun v => by
      simp only [W]; split_ifs with h
      exacts [a1 _ _, b v h]) fun v h => dif_neg h
    refine ⟨δ, Ψ, L, fun t s => ∑ i, I i t s, ∑ i, |C i|, univ.sup N, fun t => by fun_prop, fun s p q => ?_, ?_⟩
    · rw [sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (d2 i s p q).trans ?_)
      exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (by linarith [abs_nonneg s.im]) (le_sup (mem_univ i)))
        (by positivity) (abs_nonneg _)
    · filter_upwards [eventually_all.2 fun i => ev_lR.2 ⟨_, d3 i⟩, ev_lR.2 ⟨_, e2⟩, c,
        (eventually_all_finset S).2 fun v _ => a2 v] with s h1 h2 h3 h4 t
      choose A h1 h1' using h1
      have : ∀ i, A i = (E s)⁻¹ * ∏ v : S, Z v (x v (i v)) s * (P v).eval (Xs v.1 s) := fun i => by
        rw [(h1 i).unique (hp_mod (S := S) (e := fun v => Z v (W i v) s * (P v).eval (Xs v s)) h2.2.2
          (fun v _ => by have := h2.2.1 v; field_simp) fun v hv => by
            simp only [W, dif_neg hv]; exact eq_inv_of_mul_eq_one_left (h3 v hv)), ← prod_coe_sort]
        simp [W]
      simp only [h1', this, ← mul_sum]
      rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
        fun (v : S) i => Z v (x v i) s * (P v).eval (Xs v.1 s), prod_eq_one fun v _ => by
          rw [← sum_mul]; exact h4 v v.2, mul_one]
  exact ⟨f, p, q, isFinitePart_of_eventually_eq hE r⟩
end RankinSelbergTheory.C4
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C4
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
  {Ψ Ψd ε a b : ℂ → ℂ} {σ : ℂ} {P Pd : Pl K → ℂ[X]}
def Pack (Ψ Ψd : ℂ → ℂ) (σ : ℂ) (P Pd : Pl K → ℂ[X]) (ε : ℂ → ℂ) : Prop := ∃ Q0 Q1 I f e e' E Ed : ℂ → ℂ,
  (Differentiable ℂ Q0 ∧ Differentiable ℂ Q1 ∧ Differentiable ℂ I ∧ Differentiable ℂ f ∧ Differentiable ℂ e ∧
    Differentiable ℂ e' ∧ Differentiable ℂ ε) ∧ (Q0 ≠ 0 ∧ Q1 ≠ 0 ∧ e ≠ 0 ∧ e' ≠ 0) ∧ IsInverseEulerProduct P E ∧ IsInverseEulerProduct Pd Ed ∧
  (∀ᶠ s in lR, f s = Q0 s * (E s)⁻¹ ∧ I s = Q1 s * Ψ s * ((E s)⁻¹ * e s) ∧
    I (1 - s) = Q1 (1 - s) * Ψd s * ((Ed s)⁻¹ * e' s)) ∧ ∀ s, e' (1 - s) = σ * ε s * e s
theorem IsInverseEulerProduct.ne {E} (h : IsInverseEulerProduct P E) : ∀ᶠ s in lR, E s ≠ 0 := let ⟨x, _, h⟩ := h; ev_lR.2 ⟨x, fun s hs => (h s hs).1⟩
theorem ne_of_fr {f : ℂ → ℂ} (h : ∃ᶠ s in lR, f s ≠ 0) : f ≠ 0 := fun e => let ⟨s, z⟩ := h.exists; z (congrFun e s)
theorem pack_ab (h : Pack Ψ Ψd σ P Pd ε) (d : Differentiable ℂ Ψd) (d0 : Ψd ≠ 0) (s0 : σ ≠ 0) : ∃ a b : ℂ → ℂ,
    Differentiable ℂ a ∧ Differentiable ℂ b ∧ a ≠ 0 ∧ b ≠ 0 ∧ ∀ᶠ s in lR, σ * Ψd (1 - s) * b s = a s * Ψ s := by
  obtain ⟨Q0, Q1, I, f, e, e', E, Ed, ⟨a1, a2, a3, a4, a5, a6, -⟩, ⟨b1, b2, b3, b4⟩, c1, c2, k, -⟩ := h
  have f0 : f ≠ 0 := ne_of_fr (((fr_ne a1 b1).and_eventually (k.and c1.ne)).mono fun s z => by
    rw [z.2.1.1]; exact mul_ne_zero z.1 (inv_ne_zero z.2.2))
  have i0 : I ≠ 0 := fun z => by
    obtain ⟨s, p, q⟩ := ((fr_ne ((refl_d a2).mul (d.mul a6)) (mul_ne (refl_d a2) (d.mul a6) (refl_ne b2)
      (mul_ne d a6 d0 b4))).and_eventually (k.and c2.ne)).exists
    have := q.1.2.2
    rw [z, Pi.zero_apply] at this
    refine mul_ne_zero p (inv_ne_zero q.2) (Eq.trans ?_ this.symm)
    simp only [Pi.mul_apply]; ring
  have r := refl_d d
  refine ⟨fun s => σ * (Ψd (1 - s) * (Q1 s * (f s * e s))), fun s => Q0 s * I s, by fun_prop, by fun_prop,
    mul_ne (differentiable_const σ) (by fun_prop) (fun z => s0 (congrFun z 0)) (mul_ne r (by fun_prop) (refl_ne d0)
      (mul_ne a2 (by fun_prop) b2 (mul_ne a4 a5 f0 b3))), mul_ne a1 a3 b1 i0, k.mono fun s z => ?_⟩
  simp only [z.1, z.2.1]; ring
theorem pack_gam (h : Pack Ψ Ψd σ P Pd ε) (d : Differentiable ℂ Ψd) (d0 : Ψd ≠ 0) (ha : Differentiable ℂ a)
    (hb : Differentiable ℂ b) (r : ∀ᶠ s in lR, σ * Ψd (1 - s) * b s = a s * Ψ s) : ∃ f g Q : ℂ → ℂ,
    Differentiable ℂ f ∧ Differentiable ℂ g ∧ Differentiable ℂ Q ∧ Q ≠ 0 ∧ LfK P Q f ∧ LfK Pd (fun s => Q (1 - s)) g ∧
      ∀ s, f s * b s = a s * ε s * g (1 - s) := by
  obtain ⟨Q0, Q1, I, f, e, e', E, Ed, ⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, b3, b4⟩, c1, c2, k, fe⟩ := h
  have r1 := refl_d d
  have r2 := refl_d a6
  have r3 := refl_d a1
  have r4 := refl_d a3
  refine ⟨fun s => Q1 s * (Ψd (1 - s) * e' (1 - s)) * f s, fun s => Q0 (1 - s) * I (1 - s),
    fun s => Q0 s * (Q1 s * (Ψd (1 - s) * e' (1 - s))), by fun_prop, r3.mul r4, by fun_prop,
    mul_ne a1 (by fun_prop) b1 (mul_ne a2 (by fun_prop) b2 (mul_ne r1 r2 (refl_ne d0) (refl_ne b4))),
    isFinitePart_of_eventually_eq c1 (k.mono fun s z => by simp only [z.1]; ring), isFinitePart_of_eventually_eq c2 (k.mono fun s z => by
      simp only [z.2.2, sub_sub_cancel]; ring), congrFun (ext_lR (by fun_prop) (by simp only [sub_sub_cancel]; fun_prop)
        ((k.and r).mono fun s z => ?_))⟩
  simp only [sub_sub_cancel, fe, z.1.1, z.1.2.1]
  linear_combination Q1 s * ε s * e s * Q0 s * (E s)⁻¹ * z.2
theorem mono_d {v : Pl K} {η} (h : Ja.Mono v η) : Differentiable ℂ η := by
  obtain ⟨c, f, -, e⟩ := h
  rw [show η = _ from funext e]
  exact (Differentiable.const_cpow (by fun_prop) (.inl qc0)).const_mul c
theorem prod_ne {ι : Type} {S : Finset ι} {e : ι → ℂ → ℂ} (d : ∀ v, Differentiable ℂ (e v)) (h : ∀ v ∈ S, e v ≠ 0) :
    (fun s => ∏ v ∈ S, e v s) ≠ 0 := fun z =>
  let ⟨s, p⟩ := ((eventually_all_finset S).2 fun v hv => ev_ne (d v) (h v hv) 0).exists
  prod_ne_zero_iff.2 p (congrFun z s)
theorem pack_abs {X : Pl K → Type} {ok : ∀ v, X v → Prop} {Z Zd : ∀ v, X v → ℂ → ℂ} {E Ed Q0 Q1 f : ℂ → ℂ}
    {S : Finset (Pl K)} {x0 : ∀ v, X v} {ε : Pl K → ℂ → ℂ} {η : Pl K → ℂ} (hE : IsInverseEulerProduct P E) (hEd : IsInverseEulerProduct Pd Ed)
    (q0 : Differentiable ℂ Q0) (q1 : Differentiable ℂ Q1) (n0 : Q0 ≠ 0) (n1 : Q1 ≠ 0) (hf : Differentiable ℂ f) (lf : LfK P Q0 f)
    (mo : ∀ v, Ja.Mono v (ε v)) (h0 : ∀ v, η v ≠ 0)
    (fe : ∀ v x, ok v x → ∃ e e', Quot v (P v) (Z v x) e ∧ Quot v (Pd v) (Zd v x) e' ∧ ∀ s, e' (1 - s) = η v * ε v s * e s)
    (one : ∀ v, ∃ x, ok v x ∧ ∀ s, Z v x s = 1) (b : ∀ v ∉ S, ok v (x0 v) ∧ η v = 1 ∧ ε v = 1)
    (c : ∀ᶠ s in lR, ∀ v ∉ S, Z v (x0 v) s * (P v).eval (Xs v s) = 1 ∧ Zd v (x0 v) s * (Pd v).eval (Xs v s) = 1)
    (d : ∀ W : ∀ v, X v, (∀ v, ok v (W v)) → (∀ v ∉ S, W v = x0 v) →
      HasDualCommonContinuation Q1 Ψ Ψd (fun v => Z v (W v)) fun v => Zd v (W v)) :
    Pack Ψ Ψd (∏ᶠ v, η v) P Pd fun s => ∏ᶠ v, ε v s := by
  classical
  choose x x1 x2 using one
  choose e e' p p' r using fun v => fe v _ (x1 v)
  let W : ∀ v, X v := fun v => if v ∈ S then x v else x0 v
  obtain ⟨I, z, dI, k⟩ := d W (fun v => by simp only [W]; split_ifs with h; exacts [x1 v, (b v h).1]) fun v h => if_neg h
  have e1 : ∏ᶠ v, η v = ∏ v ∈ S, η v := finprod_eq_prod_of_mulSupport_subset _ fun v h => by_contra fun l => h (b v l).2.1
  have e2 : ∀ s, ∏ᶠ v, ε v s = ∏ v ∈ S, ε v s := fun s => finprod_eq_prod_of_mulSupport_subset _ fun v h =>
    by_contra fun l => h (congrFun (b v l).2.2 s)
  have de := fun v => (quot_ent (p v)).1
  have de' := fun v => (quot_ent (p' v)).1
  have dε := fun v => mono_d (mo v)
  obtain ⟨y, -, hy⟩ := id hE
  obtain ⟨y', -, hy'⟩ := id hEd
  have ne : ∀ v, e v ≠ 0 := fun v => ne_of_fr (((quot_iff.1 (p v)).2.and (ev_lR.2 ⟨y, hy⟩)).mono fun s z => by
    rw [z.1, x2, one_mul]; exact z.2.2.1 v).frequently
  have ne' : ∀ v, e' v ≠ 0 := fun v z => ne v (funext fun s => by
    simpa [z, h0 v, (mo v).ne s] using r v s)
  refine ⟨Q0, Q1, I, f, fun s => ∏ v ∈ S, e v s, fun s => ∏ v ∈ S, e' v s, E, Ed, ⟨q0, q1, dI, hf, by fun_prop, by fun_prop,
    by simp only [e2]; fun_prop⟩, ⟨n0, n1, prod_ne de fun v _ => ne v, prod_ne de' fun v _ => ne' v⟩, hE, hEd, ?_,
    fun s => by simp only [e1, e2, r, prod_mul_distrib]⟩
  filter_upwards [eventually_eq_of_isFinitePart hE lf, ev_lR.2 ⟨z, k⟩, ev_lR.2 ⟨y, hy⟩, ev_lR.2 ⟨y', hy'⟩, c,
    (eventually_all_finset S).2 fun v _ => ((quot_iff.1 (p v)).2.and (quot_iff.1 (p' v)).2)] with s h1 h2 h3 h4 h5 h6
  obtain ⟨A, h7, h8⟩ := h2.2
  refine ⟨h1, h2.1 _ (hp_mod h3.2.2 (fun v hv => ?_) fun v hv => ?_), h8.trans (congrArg _
    (h7.unique (hp_mod (S := S) (e := fun v => e' v s) h4.2.2 (fun v hv => ?_) fun v hv => ?_)))⟩
  · have := h3.2.1 v; simp only [W, if_pos hv, (h6 v hv).1]; field_simp
  · simp only [W, if_neg hv]; exact eq_inv_of_mul_eq_one_left (h5 v hv).1
  · have := h4.2.1 v; simp only [W, if_pos hv, (h6 v hv).2]; field_simp
  · simp only [W, if_neg hv]; exact eq_inv_of_mul_eq_one_left (h5 v hv).2
end RankinSelbergTheory.C4
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C4
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne psi_unram)
open AutomorphicComparison (GLv Rp)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ} {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)}
  {P Pd : Pl K → ℂ[X]} {ε : Pl K → ℂ → ℂ}
theorem ψt (v : Pl K) : ψb true v = psi v := by simp [ψb]
theorem ψf (v : Pl K) : ψb false v = (psi v)⁻¹ := by simp [ψb]
theorem gw (F : FacEx) (hn : 0 < n) (u : π.Unitary) (v) : IsIrreducibleGeneric₂ (π.loc v) (psi v) :=
  have h := (F K n π true hn u).1 v
  isIrreducibleGeneric_of_generic h.1 (psi_cont v) (psi_ne v) (ψt v ▸ h.2.2)
structure Dat (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) where
  S : Finset (Pl K)
  α : Pl K → Fin n → ℂ
  β : Pl K → Fin m → ℂ
  C : ℝ
  W : ∀ v : Pl K, GLv (Fin n) v → ℂ
  W' : ∀ v : Pl K, GLv (Fin m) v → ℂ
  g : ∀ v, IsIrreducibleGeneric₂ (π.loc v) (psi v)
  g' : ∀ v, IsIrreducibleGeneric₂ (π'.loc v) (psi v)
  u : ∀ v ∉ S, Unram v (psi v)
  h : ∀ v ∉ S, HeckeM (π.loc v) (α v)
  h' : ∀ v ∉ S, HeckeM (π'.loc v) (β v)
  b : ∀ v ∉ S, ∀ i j, ‖α v i * β v j‖ ≤ qv v ^ C
  b' : ∀ v ∉ S, ∀ i j, ‖(α v)⁻¹ i * (β v)⁻¹ j‖ ≤ qv v ^ C
  w : ∀ v ∉ S, W v ∈ Wh (π.loc v) (psi v) ∧ IsCasselmanShalika (psi v) (α v) (W v)
  w' : ∀ v ∉ S, W' v ∈ Wh (π'.loc v) (psi v)⁻¹ ∧ IsCasselmanShalika (psi v)⁻¹ (β v) (W' v)
theorem ae_hecke (π : Cusp K (Fin n)) : ∃ α : Pl K → Fin n → ℂ, ∀ᶠ v in cofinite, HeckeM (π.loc v) (α v) := by
  have := (LocalHarmonicAnalysis.flathAll K n π).unr.mono fun v h => hecke_ex (LocalCoefficients.locF_holds K n π v).1.1 (h _ (LocalCoefficients.locF_holds K n π v).1)
  refine ⟨fun v => Classical.epsilon (HeckeM (π.loc v)), this.mono fun v h => Classical.epsilon_spec h⟩
theorem exDat (F : FacEx) (Cr : CrudeSatakeBound) (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) : Nonempty (Dat π π') := by
  obtain ⟨α, a⟩ := ae_hecke π
  obtain ⟨β, b⟩ := ae_hecke π'
  obtain ⟨C, c⟩ := Cr K n π u
  obtain ⟨C', c'⟩ := Cr K m π' u'
  have e := (a.and b).and (psi_unram (F := K))
  have k : ∀ v ∉ e.toFinset, (HeckeM (π.loc v) (α v) ∧ HeckeM (π'.loc v) (β v)) ∧ Unram v (psi v) := fun v hv =>
    by_contra fun z => hv ((Set.Finite.mem_toFinset e).2 z)
  have g := gw F hn u
  have g' := gw F hm u'
  choose! W p using fun v hv => sph_cs (g v).good (k v hv).1.1 (psi_cont v) (k v hv).2 (g v).gen
  choose! W' p' using fun v hv => sph_cs (g' v).good (k v hv).1.2 (MirabolicRankinSelberg.cont_inv (psi_cont v)) (unram_inv (k v hv).2)
    (g' v).inv.gen
  have m : ∀ {v : Pl K} {x y : ℂ}, ‖x‖ ≤ qv v ^ C → ‖y‖ ≤ qv v ^ C' → ‖x * y‖ ≤ qv v ^ (C + C') := fun {v x y} p q => by
    rw [norm_mul, Real.rpow_add (residueCard_pos₃ v)]; exact mul_le_mul p q (norm_nonneg _) ((norm_nonneg _).trans p)
  exact ⟨⟨e.toFinset, α, β, C + C', W, W', g, g', fun v h => (k v h).2, fun v h => (k v h).1.1, fun v h => (k v h).1.2,
    fun v h i j => m (c v _ (k v h).1.1 i).1 (c' v _ (k v h).1.2 j).1,
    fun v h i j => m (c v _ (k v h).1.1 i).2 (c' v _ (k v h).1.2 j).2, p, p'⟩⟩
theorem ae_spherical_of_isCasselmanShalika {S : Finset (Pl K)} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} {ψ : ∀ v : Pl K, AddChar (AdelicSymplecticBasics.Fv K v) Circle}
    {α : Pl K → Fin n → ℂ} (h : ∀ v ∉ S, IsCasselmanShalika (ψ v) (α v) (W v)) : AeS W :=
  S.finite_toSet.compl_mem_cofinite |> Filter.Eventually.mono <| fun v hv => ⟨cs_one (h v hv), fun k hk g => cs_K (h v hv) hk g⟩
theorem le_zero {v : Pl K} {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)} {ψ P Pd ε} (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) :
    P.eval 0 = 1 ∧ Pd.eval 0 = 1 := by
  rcases L with ⟨-, L⟩ | ⟨-, L⟩ | ⟨rfl, L⟩ <;> exact ⟨L.1.1, L.2.1.1⟩
theorem le_symm {v : Pl K} {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)} {ψ P Pd ε} (h : n < m)
    (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : HasPairLAndEpsilonFactors ρ' ρ ψ P Pd ε := by
  rcases L with ⟨l, L⟩ | ⟨-, L⟩ | ⟨rfl, L⟩
  exacts [absurd l h.not_gt, .inl ⟨h, L⟩, absurd h (lt_irrefl _)]
theorem le_lt {v : Pl K} {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)} {ψ P Pd ε} (h : m < n)
    (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε := by
  rcases L with ⟨-, L⟩ | ⟨l, L⟩ | ⟨rfl, L⟩
  exacts [L, absurd l h.not_gt, absurd h (lt_irrefl _)]
theorem le_eq {v : Pl K} {ρ ρ' : Rp (GLv (Fin n) v)} {ψ P Pd ε} (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε := by
  rcases L with ⟨l, L⟩ | ⟨l, L⟩ | ⟨_, L⟩
  exacts [absurd l (lt_irrefl _), absurd l (lt_irrefl _), L]
namespace Dat
variable (D : Dat π π')
theorem adm {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} (a : ∀ v, W v ∈ Wh (π.loc v) (psi v)) (b : ∀ v ∉ D.S, W v = D.W v) :
    Adm true π W := ⟨fun v => ψt v ▸ a v, ae_spherical_of_isCasselmanShalika (S := D.S) fun v hv => b v hv ▸ (D.w v hv).2⟩
theorem adm' {W : ∀ v : Pl K, GLv (Fin m) v → ℂ} (a : ∀ v, W v ∈ Wh (π'.loc v) (psi v)⁻¹) (b : ∀ v ∉ D.S, W v = D.W' v) :
    Adm false π' W := ⟨fun v => ψf v ▸ a v, ae_spherical_of_isCasselmanShalika (S := D.S) fun v hv => b v hv ▸ (D.w' v hv).2⟩
variable (hn : 0 < n) (hm : 0 < m) (J : IsLocalFactorData π π' P Pd ε)
include D hn hm J
theorem unr (v) (hv : v ∉ D.S) : P v = rankinSelbergEulerPolynomial (D.α v) (D.β v) ∧ Pd v = rankinSelbergEulerPolynomial (D.α v)⁻¹ (D.β v)⁻¹ ∧ ε v = 1 :=
  have := le_unr hn hm (D.g v).good (D.g' v).good (D.h v hv) (D.h' v hv) (psi_cont v) (psi_ne v) (D.g v).gen (D.g' v).gen (J v)
  ⟨this.1, this.2.1, this.2.2 (D.u v hv)⟩
theorem ep : (∃ E, IsInverseEulerProduct P E) ∧ ∃ E, IsInverseEulerProduct Pd E :=
  ⟨euler (fun v => (le_zero (J v)).1) fun v hv => ⟨(D.unr hn hm J v hv).1, D.b v hv⟩,
    euler (fun v => (le_zero (J v)).2) fun v hv => ⟨(D.unr hn hm J v hv).2.1, D.b' v hv⟩⟩
theorem mono (v) : Ja.Mono v (ε v) :=
  Ja.mono_LE (D.g v).good (D.g' v).good (psi_cont v) (psi_ne v) (D.g v).gen (D.g' v).gen (J v)
theorem val {Z Zd : Pl K → ℂ → ℂ} (h : ∀ v ∉ D.S, ∀ s : ℂ,
      ((∀ i j, ‖D.α v i * D.β v j‖ < qv v ^ s.re) → Z v s = (eul (D.α v) (D.β v) ((qv v : ℂ) ^ (-s)))⁻¹) ∧
      ((∀ i j, ‖(D.α v)⁻¹ i * (D.β v)⁻¹ j‖ < qv v ^ s.re) → Zd v s = (eul (D.α v)⁻¹ (D.β v)⁻¹ ((qv v : ℂ) ^ (-s)))⁻¹)) :
    ∀ᶠ s in lR, ∀ v ∉ D.S, Z v s * (P v).eval (Xs v s) = 1 ∧ Zd v s * (Pd v).eval (Xs v s) = 1 := by
  obtain ⟨⟨_, x, -, a⟩, _, y, -, b⟩ := D.ep hn hm J
  filter_upwards [ev_lR.2 ⟨x, a⟩, ev_lR.2 ⟨y, b⟩, ev_lR.2 ⟨D.C, fun _ h => h⟩] with s a b c v hv
  have l := Real.rpow_lt_rpow_of_exponent_lt (one_lt_residueCard₇ v) c
  have a := a.2.1 v
  have b := b.2.1 v
  rw [(D.unr hn hm J v hv).1, rankinSelbergEulerPolynomial_eval] at a ⊢
  rw [(D.unr hn hm J v hv).2.1, rankinSelbergEulerPolynomial_eval] at b ⊢
  rw [(h v hv s).1 fun i j => (D.b v hv i j).trans_lt l, (h v hv s).2 fun i j => (D.b' v hv i j).trans_lt l]
  exact ⟨inv_mul_cancel₀ a, inv_mul_cancel₀ b⟩
theorem valJ (l : m < n) : ∀ᶠ s in lR, ∀ v ∉ D.S, PsiJ (psi v) 0 (D.W v) (D.W' v) s * (P v).eval (Xs v s) = 1 ∧
    PsiJ (psi v) (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde (D.W v))) (tilde (D.W' v)) s * (Pd v).eval (Xs v s) = 1 :=
  D.val hn hm J fun v hv s =>
    have i := hecke_ne (D.h v hv)
    have i' := hecke_ne (D.h' v hv)
    ⟨psiJ_eq_inv_eulerFactor (selfDualVolume_of_unramified (D.u v hv)) (D.u v hv) (D.w v hv).2 (D.w' v hv).2 l i i', fun b => by
      rw [isCasselmanShalika_rightTranslate (cs_tilde (D.w v hv).2 i) (blockWeylElement_mem_integralGL l.le)]
      exact psiJ_eq_inv_eulerFactor (selfDualVolume_of_unramified (D.u v hv)) (unram_inv (D.u v hv)) (cs_tilde (D.w v hv).2 i) (cs_tilde (D.w' v hv).2 i')
        (by omega) (fun a => inv_ne_zero (i a)) (fun a => inv_ne_zero (i' a)) b⟩
end Dat
theorem Dat.unramified_zetaIntegral_mul_eval_eq_one {π' : Cusp K (Fin n)} (D : Dat π π') (hn : 0 < n) (J : IsLocalFactorData π π' P Pd ε) : ∀ᶠ s in lR, ∀ v ∉ D.S,
    PsiE (D.W v) (D.W' v) (integralVectorIndicator n v) s * (P v).eval (Xs v s) = 1 ∧
    PsiE (tilde (D.W v)) (tilde (D.W' v)) (hat (psi v) (integralVectorIndicator n v)) s * (Pd v).eval (Xs v s) = 1 :=
  D.val hn hn J fun v hv s =>
    have i := hecke_ne (D.h v hv)
    have i' := hecke_ne (D.h' v hv)
    ⟨psiE_eq_inv_eulerFactor (D.w v hv).2 (D.w' v hv).2 i i', fun b => by
      rw [hat_one (D.u v hv)]
      exact psiE_eq_inv_eulerFactor (cs_tilde (D.w v hv).2 i) (cs_tilde (D.w' v hv).2 i')
        (fun a => inv_ne_zero (i a)) (fun a => inv_ne_zero (i' a)) b⟩
abbrev LocalWhittakerPair (n m : ℕ) (v : Pl K) := (GLv (Fin n) v → ℂ) × (GLv (Fin m) v → ℂ)
abbrev LocalWhittakerSchwartzTriple (n : ℕ) (v : Pl K) := (GLv (Fin n) v → ℂ) × (GLv (Fin n) v → ℂ) × ((Fin n → AdelicSymplecticBasics.Fv K v) → ℂ)
def okJ (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) (v : Pl K) (x : LocalWhittakerPair n m v) : Prop :=
  x.1 ∈ Wh (π.loc v) (psi v) ∧ x.2 ∈ Wh (π'.loc v) (psi v)⁻¹
def okE (π π' : Cusp K (Fin n)) (v : Pl K) (x : LocalWhittakerSchwartzTriple n v) : Prop :=
  x.1 ∈ Wh (π.loc v) (psi v) ∧ x.2.1 ∈ Wh (π'.loc v) (psi v)⁻¹ ∧ x.2.2 ∈ SymplecticTransfer.SchwartzBruhatSpace n v
theorem admΦ {S : Finset (Pl K)} {Φ : ∀ v : Pl K, (Fin n → AdelicSymplecticBasics.Fv K v) → ℂ} (a : ∀ v, Φ v ∈ SymplecticTransfer.SchwartzBruhatSpace n v)
    (b : ∀ v ∉ S, Φ v = integralVectorIndicator n v) : AdmΦ Φ := ⟨a, S.finite_toSet.compl_mem_cofinite |> Filter.Eventually.mono <| b⟩
theorem ent_lt (A : DirLt) (F : FacEx) (Cr : CrudeSatakeBound) (hm : 0 < m) (l : m < n) (u : π.Unitary) (u' : π'.Unitary)
    (J : IsLocalFactorData π π' P Pd ε) : ∃ f, Differentiable ℂ f ∧ Poly f ∧ LfK P 1 f := by
  have hn := hm.trans l
  obtain ⟨D⟩ := exDat F Cr hn hm u u'
  obtain ⟨E, e⟩ := (D.ep hn hm J).1
  refine ent_abs (ok := okJ π π') (Z := fun v x => PsiJ (psi v) 0 x.1 x.2) (S := D.S) (x0 := fun v => (D.W v, D.W' v))
    continuous_const e (fun v => ?_) (fun v hv => ⟨(D.w v hv).1, (D.w' v hv).1⟩)
    ((D.valJ hn hm J l).mono fun s h v hv => (h v hv).1) fun x y => ?_
  · obtain ⟨ι, _, W, W', a, b⟩ := sum_zetaIntegral_lFactor_of_lt (D.g v) l (le_lt l (J v))
    exact ⟨ι, inferInstance, fun i => (W i, W' i), a, b.mono fun s h => h.1⟩
  · obtain ⟨δ, Ψ, a, b⟩ := A K m n π π' x y hm l u u'
    exact ⟨δ, Ψ, a, fun W p q => b _ _ (D.adm (fun v => (p v).1) fun v hv => congrArg Prod.fst (q v hv))
      (D.adm' (fun v => (p v).2) fun v hv => congrArg Prod.snd (q v hv))⟩
theorem kill_d {π' : Cusp K (Fin n)} {Q} (h : IsPoleCancellingFactor π π' Q) : Differentiable ℂ Q ∧ Q ≠ 0 := by
  rcases h with ⟨-, rfl⟩ | ⟨t, -, rfl⟩
  · exact ⟨differentiable_const 1, one_ne_zero⟩
  · exact ⟨by fun_prop, fun e => by simpa using congrArg Complex.re (congrFun e 0)⟩
theorem ent_eq (A : DirEq) (F : FacEx) (Cr : CrudeSatakeBound) {π' : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) (u' : π'.Unitary)
    (J : IsLocalFactorData π π' P Pd ε) {Q} (k : IsPoleCancellingFactor π π' Q) : ∃ f, Differentiable ℂ f ∧ Poly f ∧ LfK P Q f := by
  obtain ⟨D⟩ := exDat F Cr hn hn u u'
  obtain ⟨E, e⟩ := (D.ep hn hn J).1
  refine ent_abs (ok := okE π π') (Z := fun v x => PsiE x.1 x.2.1 x.2.2) (S := D.S)
    (x0 := fun v => (D.W v, D.W' v, integralVectorIndicator n v)) (kill_d k).1.continuous e (fun v => ?_)
    (fun v hv => ⟨(D.w v hv).1, (D.w' v hv).1, integralIndicator_mem_schwartzBruhat₂⟩) ((D.unramified_zetaIntegral_mul_eval_eq_one hn J).mono fun s h v hv => (h v hv).1) fun x y => ?_
  · obtain ⟨ι, _, W, W', Φ, a, b⟩ := sum_zetaIntegral_lFactor_of_eq (psi_cont v) (psi_ne v) (le_eq (J v))
    exact ⟨ι, inferInstance, fun i => (W i, W' i, Φ i), a, b.mono fun s h => h.1⟩
  · obtain ⟨δ, Ψ, a, b⟩ := A K n π π' x y Q hn u u' k
    exact ⟨δ, Ψ, a, fun W p q => b _ _ _ (D.adm (fun v => (p v).1) fun v hv => congrArg Prod.fst (q v hv))
      (D.adm' (fun v => (p v).2.1) fun v hv => congrArg (·.2.1) (q v hv))
      (admΦ (fun v => (p v).2.2) fun v hv => congrArg (·.2.2) (q v hv))⟩
theorem entire_bounded_of_crudeSatakeBound (A : DirLt) (B : DirEq) (F : FacEx) (Cr : CrudeSatakeBound) : ConjugateRankinSelbergEntire := fun K _ _ n m π π' P Pd ε hn hm u u' J =>
  ⟨fun h => h.lt_or_gt.elim (fun l => ent_lt A F Cr hn l u' u fun v => le_symm l (J v)) fun l => ent_lt A F Cr hm l u u' J,
    by rintro rfl Q k; exact ent_eq B F Cr hn u u' J k⟩
end RankinSelbergTheory.C4
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GammaVerticalStrips
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem tw_zero (π : Cusp K (Fin n)) : π.twAbs 0 = π := Subtype.ext (by
  rw [Cusp.twAbs_val]
  exact (congrArg (fun f => Submodule.map f _) (LinearMap.ext fun f => funext fun g => by simp [mulFn])).trans
    (Submodule.map_id _))
theorem sat_mono {π : Cusp K (Fin n)} {S S' : Finset (Pl K)} {α} (h : Sat π S α) (hs : S ⊆ S') : Sat π S' α :=
  fun v hv => h v fun h' => hv (hs h')
theorem ex_sat (π : Cusp K (Fin n)) : ∃ (S : Finset (Pl K)) (α : Pl K → Fin n → ℂ), Sat π S α := by
  obtain ⟨α, h⟩ := RankinSelbergTheory.C4.ae_hecke π
  exact ⟨h.toFinset, α, fun v hv => by_contra fun c => hv ((Set.Finite.mem_toFinset h).2 c)⟩
theorem eulerFactor_eq_prod_map_multiset (α : Fin n → ℂ) (β : Fin m → ℂ) (x : ℂ) :
    eul α β x = ((ms α).map fun a => ∏ j, (1 - a * β j * x)).prod := by
  simp [eul, ms, Finset.prod_eq_multiset_prod, Function.comp_def]
theorem eul_congr {α α' : Fin n → ℂ} (β : Fin m → ℂ) (x : ℂ) (h : ms α = ms α') : eul α β x = eul α' β x := by
  rw [eulerFactor_eq_prod_map_multiset, eulerFactor_eq_prod_map_multiset, h]
theorem isPartialRankinSelbergL_congr {S : Finset (Pl K)} {α α' : Pl K → Fin n → ℂ} {β : Pl K → Fin m → ℂ} {L L' : ℂ → ℂ}
    (h : IsPartialRankinSelbergL S α β L) (h' : IsPartialRankinSelbergL S α' β L') (e : ∀ v ∉ S, ms (α v) = ms (α' v)) (s : ℂ) (hs : 1 < s.re) : L s = L' s := by
  refine (h s hs).unique ?_
  convert h' s hs using 2 with v
  rw [eul_congr _ _ (e v.1 v.2)]
theorem tends {f : ℂ → ℂ} (hf : Continuous f) : Tendsto (fun x : ℝ => f x) (𝓝[>] 1) (𝓝 (f 1)) := by
  have : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 ((1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have := (hf.tendsto _).comp this
  simpa [Function.comp_def] using this
theorem ev_gt : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < ((x : ℂ)).re := by
  filter_upwards [self_mem_nhdsWithin] with x hx using by simpa using hx
theorem pole_cmp {L f g : ℂ → ℂ} {c : ℂ} (hf : Continuous f) (hg : Continuous g) (f1 : f 1 ≠ 0)
    (ef : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * L s) (eg : ∀ s : ℂ, 1 < s.re → g s = (s - c) * L s) : c = 1 := by
  by_contra hc
  have e : ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * g x = ((x : ℂ) - c) * f x := by
    filter_upwards [ev_gt] with x hx
    rw [ef _ hx, eg _ hx]; ring
  have t1 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * g x) (𝓝[>] 1) (𝓝 ((1 - 1) * g 1)) :=
    ((tends (continuous_id.sub continuous_const)).mul (tends hg))
  have t2 : Tendsto (fun x : ℝ => ((x : ℂ) - c) * f x) (𝓝[>] 1) (𝓝 ((1 - c) * f 1)) :=
    ((tends (continuous_id.sub continuous_const)).mul (tends hf))
  have := tendsto_nhds_unique (t1.congr' e) t2
  simp only [sub_self, zero_mul] at this
  exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hc)) f1 this.symm
theorem no_pole {L L' f : ℂ → ℂ} (hf : Continuous f) (hL : Continuous L') (f1 : f 1 ≠ 0)
    (ef : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * L s) (e : ∀ s : ℂ, 1 < s.re → L s = L' s) : False := by
  have := pole_cmp (g := fun s => (s - 2) * L' s) hf ((continuous_id.sub continuous_const).mul hL) f1 ef
    fun s hs => by rw [e s hs]
  norm_num at this
theorem strong_multiplicity_one_satake (hP : Part) (π π' : Cusp K (Fin n)) (S : Finset (Pl K)) (α α' : Pl K → Fin n → ℂ)
    (hn : 0 < n) (u : π.Unitary) (u' : π'.Unitary) (h : Sat π S α) (h' : Sat π' S α')
    (e : ∀ v ∉ S, ms (α v) = ms (α' v)) : π = π' := by
  have ud : π.dual.Unitary := (LocalCoefficients.cusps K n π).2.2.2.2.2.1 u
  obtain ⟨S₀, β, hβ⟩ := ex_sat π.dual
  have hT : S ⊆ S ∪ S₀ := Finset.subset_union_left
  have hα := sat_mono h hT
  have hα' := sat_mono h' hT
  have hβ' := sat_mono hβ (Finset.subset_union_right (s₁ := S))
  have eT : ∀ v ∉ S ∪ S₀, ms (α v) = ms (α' v) := fun v hv => e v fun h => hv (hT h)
  have du0 : Du π π.dual 0 := ⟨rfl, by simp [tw_zero]⟩
  obtain ⟨f, L, fd, -, hL, fne, ef⟩ := (hP K n n π π.dual _ α β hn hn u ud hα hβ').2 0 du0
  have f1 : f 1 ≠ 0 := fne 1 (by simp)
  have ef' : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * L s := fun s hs => by simpa using ef s hs
  have P2 := hP K n n π' π.dual _ α' β hn hn u' ud hα' hβ'
  by_cases hd : ∃ t, Du π' π.dual t
  · obtain ⟨t, ht⟩ := hd
    obtain ⟨g, L', gd, -, hL', -, eg⟩ := P2.2 t ht
    have c := pole_cmp (c := 1 + t * Complex.I) fd.continuous gd.continuous f1 ef' fun s hs => by
      rw [eg s hs, isPartialRankinSelbergL_congr hL' hL (fun v hv => (eT v hv).symm) s hs]; ring
    have t0 : (t : ℂ) * Complex.I = 0 := by linear_combination c
    obtain ⟨hh, ht'⟩ := ht
    rw [t0, tw_zero] at ht'
    have : π.dual = π'.dual := ht'
    rw [← (LocalCoefficients.cusps K n π).2.1, this, (LocalCoefficients.cusps K n π').2.1]
  · push Not at hd
    obtain ⟨L', L'd, -, hL', -⟩ := P2.1 hd
    exact (no_pole fd.continuous L'd.continuous f1 ef' fun s hs => isPartialRankinSelbergL_congr hL hL' eT s hs).elim
end RankinSelbergTheory.GammaVerticalStrips
end
end
section
open NumberField Filter Topology Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GammaVerticalStrips
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem esymm_mul_const (r : ℕ) (β : Fin n → ℂ) (w : ℂ) : es r (fun i => β i * w) = w ^ r * es r β := by
  simp only [es, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hS).2, mul_comm]
theorem es_eq_esymm (r : ℕ) (β : Fin n → ℂ) : es r β = (ms β).esymm r := by
  rw [ms, Finset.esymm_map_val]; rfl
theorem ms_eq_of_es_eq {α β : Fin n → ℂ} (h : ∀ r ≤ n, es r α = es r β) : ms α = ms β := by
  have cα : Multiset.card (ms α) = n := by simp [ms]
  have cβ : Multiset.card (ms β) = n := by simp [ms]
  rw [← Polynomial.roots_multiset_prod_X_sub_C (ms α), ← Polynomial.roots_multiset_prod_X_sub_C (ms β),
    Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, cα, cβ]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← es_eq_esymm, ← es_eq_esymm, h j (by simpa [Nat.lt_succ_iff] using hj)]
theorem det_ind (T : Finset (Fin n)) (z : ℂ) :
    (‖(tμ n v (ind T)).val.det‖ : ℂ) ^ z = ((qv v : ℂ) ^ (-z)) ^ T.card := by
  have : ∑ i, ind T i = (T.card : ℤ) := by simp [ind]
  rw [norm_det_tμ, this, LA.zpow_cpow, _root_.zpow_neg, zpow_natCast, Complex.cpow_neg, inv_pow]
theorem satakeMultiset_twist_absDet {ρ ρ' : Rp (GLv (Fin n) v)} {α β : Fin n → ℂ} (hρ : HeckeM ρ α) (sρ : SymplecticTransfer.Smooth ρ.π)
    (hρ' : HeckeM ρ' β) (sρ' : SymplecticTransfer.Smooth ρ'.π) (e : ρ.Y ≃ₗ[ℂ] ρ'.Y) (z : ℂ)
    (he : ∀ g y, e (ρ.π g y) = (‖g.val.det‖ : ℂ) ^ z • ρ'.π g (e y)) :
    ms α = ms fun i => β i * (qv v : ℂ) ^ (-z) := by
  obtain ⟨y', y0, hy'⟩ := hρ'.1
  have hy : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k (e.symm y') = e.symm y' := fun k hk => by
    apply e.injective
    rw [he, norm_det_integralGLSubgroup hk, LinearEquiv.apply_symm_apply, hy' k hk]; simp
  obtain ⟨l, hl⟩ : ∃ l : ρ'.Y →ₗ[ℂ] ℂ, l y' ≠ 0 := by
    by_contra! c; exact y0 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 c)
  refine ms_eq_of_es_eq fun r hr => ?_
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := r) (by simpa using hr)
  have e1 := hecke_eig sρ hρ hy (l.comp e.toLinearMap) T
  have e2 := hecke_eig sρ' hρ' (y := y') hy' l T
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.apply_symm_apply, map_smul,
    smul_eq_mul] at e1
  have hk : ∀ k : IntegralGLSubgroup v (Fin n), (‖((k : GLv (Fin n) v) * tμ n v (ind T)).val.det‖ : ℂ) ^ z =
      (‖(tμ n v (ind T)).val.det‖ : ℂ) ^ z := fun k => by
    rw [Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup k.2, one_mul]
  simp only [hk] at e1
  rw [MeasureTheory.integral_const_mul, e2, det_ind, hT] at e1
  have hC : (HeckeFormulaConstant v T : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_CT T).ne'
  rw [esymm_mul_const]
  have k : (HeckeFormulaConstant v T : ℂ) * (es r α - ((qv v : ℂ) ^ (-z)) ^ r * es r β) * l y' = 0 := by linear_combination -e1
  rcases mul_eq_zero.1 k with k | k
  · rcases mul_eq_zero.1 k with k | k
    · exact (hC k).elim
    · exact sub_eq_zero.1 k
  · exact (hl k).elim
end RankinSelbergTheory.GammaVerticalStrips
end
end
section
open NumberField Filter Topology Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GammaVerticalStrips
open SymplecticTransfer AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n k m : ℕ}
theorem tw_tw (π : Cusp K (Fin n)) (z z' : ℂ) : (π.twAbs z).twAbs z' = π.twAbs (z + z') := Subtype.ext (by
  rw [Cusp.twAbs_val, Cusp.twAbs_val, Cusp.twAbs_val, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, Complex.cpow_add _ _ (idelicNorm_ne_zero _)]; ring)
theorem good (π : Cusp K (Fin n)) (v : Pl K) : (π.loc v).Good := (LocalCoefficients.locF_holds K n π v).1.1
theorem ms_eq_of_heckeM {π : Cusp K (Fin n)} {v : Pl K} {t t' : Fin n → ℂ} (h : HeckeM (π.loc v) t)
    (h' : HeckeM (π.loc v) t') : ms t = ms t' := by
  have := satakeMultiset_twist_absDet h (good π v).1 h' (good π v).1 (LinearEquiv.refl ℂ _) 0 fun g y => by simp
  simpa using this
theorem satake_multiset_twAbs {π : Cusp K (Fin n)} {v : Pl K} {z : ℂ} {t α : Fin n → ℂ} (h : HeckeM (π.loc v) t)
    (h' : HeckeM ((π.twAbs z).loc v) α) : ms t = ms fun i => α i * (qv v : ℂ) ^ z := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds K n (π.twAbs z) v).2.2.1 _ ((LocalCoefficients.locF_holds K n π v).2.2.2.2.1 z)
  let e' : (π.loc v).Y ≃ₗ[ℂ] ((π.twAbs z).loc v).Y := e
  have := satakeMultiset_twist_absDet h (good π v).1 h' (good _ v).1 e' (-z) fun g y => by
    have c0 : ((‖g.val.det‖ : ℝ) : ℂ) ^ z ≠ 0 := by
      have hd : ((‖g.val.det‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Matrix.isUnits_det_units g).ne_zero)
      intro h0; exact hd ((Complex.cpow_eq_zero_iff _ _).1 h0).1
    have : e' ((‖g.val.det‖ : ℂ) ^ z • (π.loc v).π g y) = ((π.twAbs z).loc v).π g (e' y) := he g y
    rw [map_smul] at this
    rw [Complex.cpow_neg, ← this, smul_smul, inv_mul_cancel₀ c0, one_smul]
  simpa using this
theorem tends' {g : ℂ → ℂ} (hg : Continuous g) (s0 c : ℝ) :
    Tendsto (fun s : ℝ => g ((s : ℂ) + c)) (𝓝[>] s0) (𝓝 (g ((s0 : ℂ) + c))) := by
  have : Tendsto (fun s : ℝ => (s : ℂ) + c) (𝓝[>] s0) (𝓝 ((s0 : ℂ) + c)) :=
    ((Complex.continuous_ofReal.add continuous_const).tendsto s0).mono_left nhdsWithin_le_nhds
  exact (hg.tendsto _).comp this
theorem ev_gt' (s0 c : ℝ) : ∀ᶠ s : ℝ in 𝓝[>] s0, s0 + c < ((s : ℂ) + c).re := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Complex.add_re, Complex.ofReal_re]; linarith [Set.mem_Ioi.1 hs]
theorem fac (hP : Part) (ρ : Cusp K (Fin k)) (τ : Cusp K (Fin m)) (S : Finset (Pl K)) (α β)
    (hk : 0 < k) (hm : 0 < m) (uρ : ρ.Unitary) (uτ : τ.Unitary) (hα : Sat ρ S α) (hβ : Sat τ S β)
    (s0 c : ℝ) (hc : 1 ≤ s0 + c) : ∃ L, IsPartialRankinSelbergL S α β L ∧ ∃ ℓ : ℂ, ℓ ≠ 0 ∧
      Tendsto (fun s : ℝ => ((s : ℂ) - s0) ^ (if s0 + c = 1 ∧ Du ρ τ 0 then 1 else 0) * L (s + c))
        (𝓝[>] s0) (𝓝 ℓ) := by
  have P := hP K k m ρ τ S α β hk hm uρ uτ hα hβ
  by_cases hd : s0 + c = 1 ∧ Du ρ τ 0
  · rw [if_pos hd]
    obtain ⟨f, L, fd, -, hL, fne, ef⟩ := P.2 0 hd.2
    have p1 : (s0 : ℂ) + c = 1 := by exact_mod_cast hd.1
    refine ⟨L, hL, f 1, fne 1 (by simp), ?_⟩
    have := tends' fd.continuous s0 c
    rw [p1] at this
    refine this.congr' ?_
    filter_upwards [ev_gt' s0 c] with s hs
    rw [ef _ (by linarith), pow_one]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    congr 1; linear_combination p1
  · rw [if_neg hd]
    simp only [pow_zero, one_mul]
    by_cases hD : ∃ t, Du ρ τ t
    · obtain ⟨t, ht⟩ := hD
      obtain ⟨f, L, fd, -, hL, fne, ef⟩ := P.2 t ht
      have hp : (s0 : ℂ) + c - 1 - t * Complex.I ≠ 0 := by
        intro h0
        have h1 := congrArg Complex.re h0
        have h2 := congrArg Complex.im h0
        simp at h1 h2
        subst h2
        exact hd ⟨by linarith, by simpa using ht⟩
      refine ⟨L, hL, f (s0 + c) / ((s0 : ℂ) + c - 1 - t * Complex.I),
        div_ne_zero (fne _ (by simp; linarith)) hp, ?_⟩
      have := (tends' fd.continuous s0 c).div
        (tends' (g := fun w => w - 1 - t * Complex.I) (by fun_prop) s0 c) hp
      refine this.congr' ?_
      filter_upwards [ev_gt' s0 c] with s hs
      have hs1 : 1 < ((s : ℂ) + c).re := by linarith
      have hne : (s : ℂ) + c - 1 - t * Complex.I ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.zero_re] at this hs1
        linarith
      show f (s + c) / ((s : ℂ) + c - 1 - t * Complex.I) = L (s + c)
      rw [ef _ hs1, mul_div_cancel_left₀ _ hne]
    · push Not at hD
      obtain ⟨L, Ld, -, hL, Lne⟩ := P.1 hD
      exact ⟨L, hL, L (s0 + c), Lne _ (by simp; linarith), tends' Ld.continuous s0 c⟩
end RankinSelbergTheory.GammaVerticalStrips
end
end
section
open NumberField Filter Topology Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GammaVerticalStrips
open SymplecticTransfer AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
variable (K) in
abbrev CuspAnyRank := Σ k : ℕ, Cusp K (Fin k)
def ux (x : CuspAnyRank K) : ℝ := if h : ∃ a : ℝ, (x.2.twAbs a).Unitary then h.choose else 0
def rx (x : CuspAnyRank K) : CuspAnyRank K := ⟨x.1, x.2.twAbs (ux x)⟩
def ex (x : CuspAnyRank K) : ℝ := -ux x
def sm (x : CuspAnyRank K) (v : Pl K) : Multiset ℂ := ms (Classical.epsilon fun t : Fin x.1 → ℂ => HeckeM (x.2.loc v) t)
theorem unitary_rx (x : CuspAnyRank K) (h : 0 < x.1) : (rx x).2.Unitary := by
  have e := (LocalCoefficients.cusps K x.1 x.2).2.2.2.2.2.2 h
  simp only [rx, ux, dif_pos e]; exact e.choose_spec
theorem twist_normalForm_exponent (x : CuspAnyRank K) : (⟨(rx x).1, (rx x).2.twAbs (ex x)⟩ : CuspAnyRank K) = x := by
  have h : (x.2.twAbs (ux x)).twAbs ((ex x : ℝ) : ℂ) = x.2 := by
    rw [tw_tw, ex, Complex.ofReal_neg, add_neg_cancel, tw_zero]
  exact congrArg (fun P => (⟨x.1, P⟩ : CuspAnyRank K)) h
theorem eq_of_normalForm_eq_of_exponent_eq {x y : CuspAnyRank K} (h : rx x = rx y) (e : ex x = ex y) : x = y := by
  rw [← twist_normalForm_exponent x, ← twist_normalForm_exponent y, h, e]
theorem du_dual_of_eq {p q : CuspAnyRank K} (h : p = q) : Du p.2 q.2.dual 0 := by
  subst h; exact ⟨rfl, by simp [tw_zero]⟩
theorem eq_of_isTwistedContragredient_dual {p q : CuspAnyRank K} (h : Du p.2 q.2.dual 0) : p = q := by
  obtain ⟨a, P⟩ := p
  obtain ⟨b, Q⟩ := q
  obtain ⟨e, h⟩ := h
  dsimp only at e h
  subst e
  have : Q.dual = P.dual := by simpa [tw_zero] using h
  rw [← (LocalCoefficients.cusps K a P).2.1, ← this, (LocalCoefficients.cusps K a Q).2.1]
theorem card_satakeMultiset (x : CuspAnyRank K) (v : Pl K) : Multiset.card (sm x v) = x.1 := by simp [sm, ms]
def E (s : Multiset ℂ) (b : Fin m → ℂ) (X : ℂ) : ℂ := (s.map fun a => ∏ j, (1 - a * b j * X)).prod
theorem eul_E (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) : eul α β X = E (ms α) β X := eulerFactor_eq_prod_map_multiset α β X
theorem E_add (s t : Multiset ℂ) (b : Fin m → ℂ) (X : ℂ) : E (s + t) b X = E s b X * E t b X := by
  simp [E, Multiset.map_add, Multiset.prod_add]
theorem E_sum {ι : Type} (M : Multiset ι) (f : ι → Multiset ℂ) (b : Fin m → ℂ) (X : ℂ) :
    E (M.map f).sum b X = (M.map fun x => E (f x) b X).prod := by
  induction M using Multiset.induction_on with
  | empty => simp [E]
  | cons a M ih => simp [E_add, ih]
theorem E_map (s : Multiset ℂ) (b : Fin m → ℂ) (w X : ℂ) : E (s.map (· * w)) b X = E s b (w * X) := by
  simp only [E, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [Function.comp]; ring
theorem multiset_mul_const (α : Fin n → ℂ) (w : ℂ) : ms (fun i => α i * w) = (ms α).map (· * w) := by
  simp [ms, Multiset.map_map, Function.comp_def]
theorem hasProd_mprod {ι β : Type} (M : Multiset ι) {f : ι → β → ℂ} {a : ι → ℂ}
    (h : ∀ x ∈ M, HasProd (f x) (a x)) : HasProd (fun v => (M.map fun x => f x v).prod) (M.map a).prod := by
  induction M using Multiset.induction_on with
  | empty => simpa using hasProd_one
  | cons y M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h y (Multiset.mem_cons_self _ _)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))
theorem cuspIsometricEquivalent_refl {a : ℕ} (P : Cusp K (Fin a)) : LocalHarmonicAnalysis.CuspIsometricEquivalent P P :=
  ⟨P.1, LinearMap.id, (LocalCoefficients.inv K (Fin a) P).2.1, le_rfl, (LocalCoefficients.inv K (Fin a) P).1,
    fun φ h => ⟨h, fun g => rfl⟩, fun μ D _ _ φ _ => rfl⟩
theorem exists_uIso_of_sigma_eq {a b : ℕ} {P : Cusp K (Fin a)} {Q : Cusp K (Fin b)} (h : (⟨a, P⟩ : CuspAnyRank K) = ⟨b, Q⟩) :
    ∃ e : b = a, LocalHarmonicAnalysis.CuspIsometricEquivalent P (e ▸ Q) := by
  cases h; exact ⟨rfl, cuspIsometricEquivalent_refl P⟩
end RankinSelbergTheory.GammaVerticalStrips
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GammaVerticalStrips
open SymplecticTransfer AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K]
theorem lim_prod {ι : Type} (N : Multiset ι) {d : ι → ℕ} {g : ι → ℝ → ℂ} {s0 : ℝ}
    (h : ∀ x ∈ N, ∃ ℓ : ℂ, ℓ ≠ 0 ∧ Tendsto (fun s : ℝ => ((s : ℂ) - s0) ^ d x * g x s) (𝓝[>] s0) (𝓝 ℓ)) :
    ∃ ℓ : ℂ, ℓ ≠ 0 ∧ Tendsto (fun s : ℝ => ((s : ℂ) - s0) ^ (N.map d).sum * (N.map fun x => g x s).prod)
      (𝓝[>] s0) (𝓝 ℓ) := by
  induction N using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simpa using tendsto_const_nhds⟩
  | cons y N ih =>
    obtain ⟨a, ha, ta⟩ := h y (Multiset.mem_cons_self _ _)
    obtain ⟨b, hb, tb⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    refine ⟨a * b, mul_ne_zero ha hb, (ta.mul tb).congr' (Eventually.of_forall fun s => ?_)⟩
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, pow_add]; ring
theorem key (hP : Part) (M M' : Multiset (CuspAnyRank K)) (pos : ∀ x ∈ M + M', 0 < x.1)
    (H : ∀ᶠ v in cofinite, (M.map (sm · v)).sum = (M'.map (sm · v)).sum)
    {x0 : CuspAnyRank K} (h0 : x0 ∈ M) (hmin : ∀ x ∈ M + M', ex x0 ≤ ex x) : x0 ∈ M' := by
  by_contra hn
  have m0 : x0 ∈ M + M' := Multiset.mem_add.2 (Or.inl h0)
  have p0 := pos x0 m0
  have σu := unitary_rx x0 p0
  have σdu : (rx x0).2.dual.Unitary := (LocalCoefficients.cusps K _ (rx x0).2).2.2.2.2.2.1 σu
  obtain ⟨S₀, β, hβ⟩ := ex_sat (rx x0).2.dual
  choose Sa αa hαa using fun x : CuspAnyRank K => ex_sat (rx x).2
  choose St ta hta using fun x : CuspAnyRank K => ex_sat x.2
  let T : Finset (Pl K) := S₀ ∪ Set.Finite.toFinset H ∪ (M + M').toFinset.biUnion fun x => Sa x ∪ St x
  have hT : ∀ v ∉ T, ∀ x ∈ M + M', v ∉ Sa x ∧ v ∉ St x := fun v hv x hx => by
    have h1 : v ∉ (M + M').toFinset.biUnion fun x => Sa x ∪ St x := fun h => hv (Finset.mem_union_right _ h)
    rw [Finset.mem_biUnion] at h1
    push Not at h1
    have h2 := h1 x (Multiset.mem_toFinset.2 hx)
    exact ⟨fun h => h2 (Finset.mem_union_left _ h), fun h => h2 (Finset.mem_union_right _ h)⟩
  have hT0 : ∀ v ∉ T, v ∉ S₀ := fun v hv h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hTH : ∀ v ∉ T, (M.map (sm · v)).sum = (M'.map (sm · v)).sum := fun v hv => by
    by_contra c
    exact hv (Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset H).2 c)))
  have satT : ∀ x ∈ M + M', Sat (rx x).2 T (αa x) := fun x hx v hv => hαa x v (hT v hv x hx).1
  have satβ : Sat (rx x0).2.dual T β := fun v hv => hβ v (hT0 v hv)
  have loc : ∀ v ∉ T, ∀ x ∈ M + M', ∀ s : ℂ,
      eul (αa x v) (β v) ((qv v : ℂ) ^ (-(s + ex x))) = E (sm x v) (β v) ((qv v : ℂ) ^ (-s)) := by
    intro v hv x hx s
    have h1 := hαa x v (hT v hv x hx).1
    have h2 := hta x v (hT v hv x hx).2
    have e1 : sm x v = ms (ta x v) := ms_eq_of_heckeM (Classical.epsilon_spec ⟨_, h2⟩) h2
    have e2 : ms (ta x v) = ms fun i => αa x v i * (qv v : ℂ) ^ ((ux x : ℝ) : ℂ) := satake_multiset_twAbs h2 h1
    have hq : (qv v : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos₃ v).ne'
    rw [e1, e2, eul_E, multiset_mul_const, E_map, ← Complex.cpow_add _ _ hq, ex]
    congr 2; push_cast; ring
  obtain ⟨A, hA⟩ : ∃ A, A = ex x0 := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = 1 - A := ⟨_, rfl⟩
  let δ : CuspAnyRank K → ℕ := fun x => if s0 + ex x = 1 ∧ Du (rx x).2 (rx x0).2.dual 0 then 1 else 0
  have fx : ∀ x : CuspAnyRank K, ∃ L : ℂ → ℂ, x ∈ M + M' → IsPartialRankinSelbergL T (αa x) β L ∧ ∃ ℓ : ℂ, ℓ ≠ 0 ∧
      Tendsto (fun s : ℝ => ((s : ℂ) - s0) ^ δ x * L (s + ex x)) (𝓝[>] s0) (𝓝 ℓ) := fun x => by
    by_cases hx : x ∈ M + M'
    · obtain ⟨L, hL, ℓ, hℓ, t⟩ := fac hP (rx x).2 (rx x0).2.dual T (αa x) β (pos x hx) p0
        (unitary_rx x (pos x hx)) σdu (satT x hx) satβ s0 (ex x) (by linarith [hmin x hx])
      exact ⟨L, fun _ => ⟨hL, ℓ, hℓ, t⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose L hL using fx
  let G : Multiset (CuspAnyRank K) → ℝ → {v // v ∉ T} → ℂ := fun N s v =>
    (E ((N.map (sm · v.1)).sum) (β v.1) ((qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹
  have FM : ∀ N : Multiset (CuspAnyRank K), N ≤ M + M' → ∀ s : ℝ, s0 < s →
      HasProd (G N s) (N.map fun x => L x (s + ex x)).prod := by
    intro N hN s hs
    have := hasProd_mprod N (f := fun x (v : {v // v ∉ T}) =>
        (eul (αa x v) (β v) ((qv v.1 : ℂ) ^ (-((s : ℂ) + ex x))))⁻¹)
      (a := fun x => L x (s + ex x)) fun x hx => by
        have hx' := Multiset.mem_of_le hN hx
        refine (hL x hx').1 _ ?_
        simp only [Complex.add_re, Complex.ofReal_re]; linarith [hmin x hx']
    convert this using 1
    funext v
    simp only [G]
    rw [E_sum, Multiset.prod_map_inv]
    congr 2
    refine Multiset.map_congr rfl fun x hx => ?_
    exact (loc v.1 v.2 x (Multiset.mem_of_le hN hx) _).symm
  have eqF : ∀ s : ℝ, s0 < s →
      (M.map fun x => L x (s + ex x)).prod = (M'.map fun x => L x (s + ex x)).prod := by
    intro s hs
    have h1 := FM M (Multiset.le_add_right _ _) s hs
    have h2 := FM M' (Multiset.le_add_left _ _) s hs
    have e : G M s = G M' s := funext fun v => by simp only [G, hTH v.1 v.2]
    rw [e] at h1
    exact h1.unique h2
  obtain ⟨ℓ, hℓ, tM⟩ := lim_prod M (d := δ) (g := fun x (s : ℝ) => L x (s + ex x)) (s0 := s0)
    fun x hx => (hL x (Multiset.mem_add.2 (Or.inl hx))).2
  obtain ⟨ℓ', hℓ', tM'⟩ := lim_prod M' (d := δ) (g := fun x (s : ℝ) => L x (s + ex x)) (s0 := s0)
    fun x hx => (hL x (Multiset.mem_add.2 (Or.inr hx))).2
  have d0 : (M'.map δ).sum = 0 := by
    refine Multiset.sum_eq_zero fun d hd => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hd
    simp only [δ]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have : y = x0 := eq_of_normalForm_eq_of_exponent_eq (eq_of_isTwistedContragredient_dual h2) (by linarith)
    exact hn (this ▸ hy)
  have d1 : 1 ≤ (M.map δ).sum := by
    have : δ x0 = 1 := by
      simp only [δ]
      rw [if_pos ⟨by linarith, du_dual_of_eq rfl⟩]
    rw [← this]
    exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem δ h0)
  have t2 : Tendsto (fun s : ℝ => ((s : ℂ) - s0) ^ (M.map δ).sum * (((s : ℂ) - s0) ^ (M'.map δ).sum *
      (M'.map fun x => L x (s + ex x)).prod)) (𝓝[>] s0) (𝓝 (((s0 : ℂ) - s0) ^ (M.map δ).sum * ℓ')) := by
    refine Tendsto.mul ?_ tM'
    have : Continuous fun s : ℝ => ((s : ℂ) - s0) ^ (M.map δ).sum := by fun_prop
    exact (this.tendsto s0).mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique (tM.congr' ?_) t2
  · rw [sub_self, zero_pow (by omega), zero_mul] at this
    exact hℓ this
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [eqF s hs, d0, pow_zero, one_mul]
end RankinSelbergTheory.GammaVerticalStrips
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GammaVerticalStrips
open SymplecticTransfer AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K]
theorem z_side (M M' : Multiset (CuspAnyRank K)) (h0 : M = 0) (pos : ∀ x ∈ M', 0 < x.1)
    (H : ∀ᶠ v in cofinite, (M.map (sm · v)).sum = (M'.map (sm · v)).sum) : M' = 0 := by
  by_contra hne
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨v, hv⟩ := H.exists
  rw [h0, Multiset.map_zero, Multiset.sum_zero, ← Multiset.cons_erase hy, Multiset.map_cons,
    Multiset.sum_cons] at hv
  have := congrArg Multiset.card hv
  rw [Multiset.card_add, card_satakeMultiset, Multiset.card_zero] at this
  have := pos y hy
  omega
theorem multiset_eq_of_eventually_sum_sm_eq (hP : Part) : ∀ (N : ℕ) (M M' : Multiset (CuspAnyRank K)), Multiset.card M = N → (∀ x ∈ M + M', 0 < x.1) →
    (∀ᶠ v in cofinite, (M.map (sm · v)).sum = (M'.map (sm · v)).sum) → M = M' := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro M M' hc pos H
  by_cases hM : M = 0
  · rw [hM, z_side M M' hM (fun x hx => pos x (Multiset.mem_add.2 (Or.inr hx))) H]
  by_cases hM' : M' = 0
  · rw [hM', z_side M' M hM' (fun x hx => pos x (Multiset.mem_add.2 (Or.inl hx))) (H.mono fun v h => h.symm)]
  obtain ⟨x0, hx0, hmin⟩ := (M + M').toFinset.exists_min_image ex (by
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hM
    exact ⟨y, Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl hy))⟩)
  rw [Multiset.mem_toFinset] at hx0
  have hmin' : ∀ x ∈ M + M', ex x0 ≤ ex x := fun x hx => hmin x (Multiset.mem_toFinset.2 hx)
  have both : x0 ∈ M ∧ x0 ∈ M' := by
    rcases Multiset.mem_add.1 hx0 with h | h
    · exact ⟨h, key hP M M' pos H h hmin'⟩
    · exact ⟨key hP M' M (fun x hx => pos x (by rwa [add_comm])) (H.mono fun v h => h.symm) h
        (fun x hx => hmin' x (by rwa [add_comm])), h⟩
  obtain ⟨a, b⟩ := both
  have e : M.erase x0 = M'.erase x0 := by
    refine ih _ ?_ (M.erase x0) (M'.erase x0) rfl (fun x hx => pos x ?_) ?_
    · rw [← hc, ← Multiset.card_erase_add_one a]; omega
    · rcases Multiset.mem_add.1 hx with h | h
      · exact Multiset.mem_add.2 (Or.inl (Multiset.mem_of_mem_erase h))
      · exact Multiset.mem_add.2 (Or.inr (Multiset.mem_of_mem_erase h))
    · filter_upwards [H] with v hv
      rw [← Multiset.cons_erase a, ← Multiset.cons_erase b] at hv
      simpa using hv
  rw [← Multiset.cons_erase a, ← Multiset.cons_erase b, e]
theorem fin_equiv {α β γ : Type} [Fintype α] [Fintype β] (f : α → γ) (g : β → γ)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  have : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [eq_comm (a := c)] at this
    exact this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (this c), fun a => Equiv.ofFiberEquiv_map _ a⟩
theorem isobaricStrongMultiplicityOne_of_partial (hP : Part) : AutomorphicRepresentationsGL.JacquetShalikaIsobaricClassification := by
  intro K _ _ r r' n n' π π' hn hn' hs H
  let f : Fin r → CuspAnyRank K := fun i => ⟨n i, π i⟩
  let g : Fin r' → CuspAnyRank K := fun j => ⟨n' j, π' j⟩
  have e : Finset.univ.val.map f = Finset.univ.val.map g := by
    refine multiset_eq_of_eventually_sum_sm_eq hP _ _ _ rfl (fun x hx => ?_) ?_
    · rcases Multiset.mem_add.1 hx with h | h
      · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h; exact hn i
      · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h; exact hn' i
    · filter_upwards [H] with v ⟨t, t', ht, ht', he⟩
      have a : ∀ i, sm (f i) v = ms (t i) := fun i => ms_eq_of_heckeM (Classical.epsilon_spec ⟨_, ht i⟩) (ht i)
      have b : ∀ j, sm (g j) v = ms (t' j) := fun j => ms_eq_of_heckeM (Classical.epsilon_spec ⟨_, ht' j⟩) (ht' j)
      simp only [Multiset.map_map, Function.comp_def, a, b]
      simpa [Finset.sum_eq_multiset_sum] using he
  obtain ⟨σ, hσ⟩ := fin_equiv f g e
  exact ⟨σ, fun i => exists_uIso_of_sigma_eq (hσ i).symm⟩
end RankinSelbergTheory.GammaVerticalStrips
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL Polynomial RankinSelbergTheory.C4
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne psi_unram)
open AutomorphicComparison (GLv Rp)
open AutomorphicRepresentationsGL.Loc (cp)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
  {Ψ Ψd ε a b f g Q : ℂ → ℂ} {σ : ℂ} {P Pd : Pl K → ℂ[X]}
theorem rel (h : Pack Ψ Ψd σ P Pd ε) (d : Differentiable ℂ Ψd) (hg : Differentiable ℂ g)
    (hQ : Differentiable ℂ Q) (Q0 : Q ≠ 0) (lf : LfK P Q f) (lg : LfK Pd (fun s => Q (1 - s)) g)
    (s0 : σ ≠ 0) (fe : ∀ s, f s * b s = a s * ε s * g (1 - s)) :
    ∃ C : ℂ → ℂ, Differentiable ℂ C ∧ C ≠ 0 ∧ ∀ᶠ s in lR, C s * (a s * Ψ s - σ * Ψd (1 - s) * b s) = 0 := by
  obtain ⟨Q0', Q1, I, f', e, e', E, Ed, ⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, b3, b4⟩, c1, c2, k, fe'⟩ := h
  have r1 := refl_d d
  have e1 := eventually_eq_of_isFinitePart c1 lf
  have e2 := eventually_eq_of_isFinitePart c2 lg
  have g0 : g ≠ 0 := ne_of_fr (((fr_ne (refl_d hQ) (refl_ne Q0)).and_eventually (e2.and c2.ne)).mono fun s z => by
    rw [z.2.1]; exact mul_ne_zero z.1 (inv_ne_zero z.2.2))
  have ε0 : ε ≠ 0 := fun z => b4 (funext fun s => by
    have := fe' (1 - s)
    rw [sub_sub_cancel] at this
    simp [this, z])
  have key : ∀ s, I (1 - s) * Q (1 - s) = Q1 (1 - s) * Ψd s * e' s * g s := fun s =>
    congrFun (ext_lR ((refl_d a3).mul (refl_d hQ)) ((((refl_d a2).mul d).mul a6).mul hg)
      ((k.and e2).mono fun s z => by
        have z2 : g s = Q (1 - s) * (Ed s)⁻¹ := z.2
        show I (1 - s) * Q (1 - s) = Q1 (1 - s) * Ψd s * e' s * g s
        rw [z.1.2.2, z2]; ring)) s
  refine ⟨fun s => Q1 s * e s * ε s * g (1 - s), ((a2.mul a5).mul a7).mul (refl_d hg),
    mul_ne ((a2.mul a5).mul a7) (refl_d hg) (mul_ne (a2.mul a5) a7 (mul_ne a2 a5 b2 b3) ε0) (refl_ne g0), ?_⟩
  filter_upwards [k, e1, c1.ne] with s z y w
  have k1 := key (1 - s)
  simp only [sub_sub_cancel, fe'] at k1
  rw [z.2.1] at k1
  have y' : Q s = f s * E s := by rw [y]; field_simp
  rw [y'] at k1
  have k2 : Q1 s * Ψ s * e s * f s = Q1 s * Ψd (1 - s) * (σ * ε s * e s) * g (1 - s) := by
    rw [← k1]; field_simp
  linear_combination (Q1 s * e s * Ψ s) * (- fe s) + b s * k2
theorem combine {C C' A B : ℂ → ℂ} (d : Differentiable ℂ Ψd) (d0 : Ψd ≠ 0) (hC : Differentiable ℂ C) (hC' : Differentiable ℂ C')
    (C0 : C ≠ 0) (C0' : C' ≠ 0) (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (h : ∀ᶠ s in lR, C s * (a s * Ψ s - 1 * Ψd (1 - s) * b s) = 0)
    (h' : ∀ᶠ s in lR, C' s * (A s * Ψ s - 1 * Ψd (1 - s) * B s) = 0) (s : ℂ) : a s * B s = b s * A s := by
  have r := refl_d d
  have z : (fun s => C s * C' s * Ψd (1 - s) * (a s * B s - b s * A s)) = 0 :=
    ext_lR (((hC.mul hC').mul r).mul ((ha.mul hB).sub (hb.mul hA))) (differentiable_const 0)
      ((h.and h').mono fun s z => by
        simp only [Pi.zero_apply]
        linear_combination (C' s * A s) * z.1 - (C s * a s) * z.2)
  by_contra c
  have : (fun s => C s * C' s * Ψd (1 - s)) ≠ 0 := mul_ne (hC.mul hC') r (mul_ne hC hC' C0 C0') (refl_ne d0)
  refine mul_ne ((hC.mul hC').mul r) ((ha.mul hB).sub (hb.mul hA)) this (fun e => c ?_) z
  exact sub_eq_zero.1 (congrFun e s)
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL Polynomial RankinSelbergTheory.C4
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne psi_unram)
open AutomorphicComparison (GLv Rp)
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def P2 (P : Pl K → ℂ[X]) (u₁ u₂ : ℂ) (v : Pl K) : ℂ[X] := Ld.sh v u₁ (P v) * Ld.sh v u₂ (P v)
theorem P2_eval (P : Pl K → ℂ[X]) (u₁ u₂ : ℂ) (v) (s) :
    (P2 P u₁ u₂ v).eval (Xs v s) = (P v).eval (Xs v (s + u₁)) * (P v).eval (Xs v (s + u₂)) := by
  simp only [P2, eval_mul, WhittakerTypeLFactors.sh_X]
theorem eulerProduct_mul_shift {P : Pl K → ℂ[X]} {E : ℂ → ℂ} (h : IsInverseEulerProduct P E) (u₁ u₂ : ℂ) :
    IsInverseEulerProduct (P2 P u₁ u₂) fun s => E (s + u₁) * E (s + u₂) := by
  obtain ⟨x, c, h⟩ := h
  refine ⟨x + |u₁.re| + |u₂.re|, ?_, fun s hs => ?_⟩
  · refine (c.comp (by fun_prop) fun s hs => ?_).mul (c.comp (by fun_prop) fun s hs => ?_) <;>
      simp only [Set.mem_ofPred_eq, Complex.add_re] at hs ⊢ <;>
      linarith [neg_abs_le u₁.re, neg_abs_le u₂.re, abs_nonneg u₁.re, abs_nonneg u₂.re]
  have a1 : x < (s + u₁).re := by simp only [Complex.add_re]; linarith [neg_abs_le u₁.re, abs_nonneg u₂.re]
  have a2 : x < (s + u₂).re := by simp only [Complex.add_re]; linarith [neg_abs_le u₂.re, abs_nonneg u₁.re]
  obtain ⟨b1, b2, b3⟩ := h _ a1
  obtain ⟨c1, c2, c3⟩ := h _ a2
  refine ⟨mul_ne_zero b1 c1, fun v => by rw [P2_eval]; exact mul_ne_zero (b2 v) (c2 v), ?_⟩
  have := b3.mul c3
  simp only [P2_eval, mul_inv] at this ⊢
  exact this
theorem isFinitePart_mul_shift {P : Pl K → ℂ[X]} {Q f : ℂ → ℂ} (h : LfK P Q f) (u₁ u₂ : ℂ) :
    LfK (P2 P u₁ u₂) (fun s => Q (s + u₁) * Q (s + u₂)) fun s => f (s + u₁) * f (s + u₂) := by
  obtain ⟨x, h⟩ := h
  refine ⟨x + |u₁.re| + |u₂.re|, fun s hs => ?_⟩
  have a1 : x < (s + u₁).re := by simp only [Complex.add_re]; linarith [neg_abs_le u₁.re, abs_nonneg u₂.re]
  have a2 : x < (s + u₂).re := by simp only [Complex.add_re]; linarith [neg_abs_le u₂.re, abs_nonneg u₁.re]
  obtain ⟨a, p, e⟩ := h _ a1
  obtain ⟨b, q, e'⟩ := h _ a2
  refine ⟨a * b, ?_, by show f (s + u₁) * f (s + u₂) = Q (s + u₁) * Q (s + u₂) * (a * b); rw [e, e']; ring⟩
  convert p.mul q using 1
  funext v
  show _ = _ * _
  rw [← mul_inv]
  congr 1
  exact P2_eval P u₁ u₂ v s
theorem mono_sh {v : Pl K} {ε : ℂ → ℂ} (h : Ja.Mono v ε) (u₁ u₂ : ℂ) : Ja.Mono v fun s => ε (s + u₁) * ε (s + u₂) := by
  obtain ⟨c, f, c0, e⟩ := h
  have q := qc0 (v := v)
  refine ⟨c * (qv v : ℂ) ^ (-(f * u₁)) * (c * (qv v : ℂ) ^ (-(f * u₂))), 2 * f,
    mul_ne_zero (mul_ne_zero c0 (by simp [q])) (mul_ne_zero c0 (by simp [q])), fun s => ?_⟩
  show ε (s + u₁) * ε (s + u₂) = _
  rw [e, e]
  simp only [mul_add, neg_add, Complex.cpow_add _ _ q]
  push_cast
  rw [show -(2 * (f : ℂ) * s) = -(f * s) + -(f * s) by ring, Complex.cpow_add _ _ q]
  ring
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GammaVerticalStrips
open AutomorphicRepresentationsGL SymmetricPowerDeduction SymmetricPowerDeduction.Loc
def Bd (N : ℕ) (u : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ e C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → e ≤ |s.im| →
  u s ≠ 0 ∧ ‖(u s)⁻¹‖ * (1 + |s.im|) ^ N ≤ C
theorem bd_one : Bd 0 fun _ => 1 := fun a b => ⟨0, 1, fun s _ _ _ => ⟨one_ne_zero, by simp⟩⟩
theorem bd_mul {N M : ℕ} {u v : ℂ → ℂ} (hu : Bd N u) (hv : Bd M v) : Bd (N + M) fun s => u s * v s := fun a b => by
  obtain ⟨e1, C1, h1⟩ := hu a b
  obtain ⟨e2, C2, h2⟩ := hv a b
  refine ⟨max e1 e2, C1 * C2, fun s hs1 hs2 hs3 => ?_⟩
  obtain ⟨u0, ub⟩ := h1 s hs1 hs2 (le_of_max_le_left hs3)
  obtain ⟨v0, vb⟩ := h2 s hs1 hs2 (le_of_max_le_right hs3)
  refine ⟨mul_ne_zero u0 v0, ?_⟩
  rw [mul_inv, norm_mul, pow_add]
  calc ‖(u s)⁻¹‖ * ‖(v s)⁻¹‖ * ((1 + |s.im|) ^ N * (1 + |s.im|) ^ M)
      = (‖(u s)⁻¹‖ * (1 + |s.im|) ^ N) * (‖(v s)⁻¹‖ * (1 + |s.im|) ^ M) := by ring
    _ ≤ C1 * C2 := mul_le_mul ub vb (by positivity) ((by positivity : (0:ℝ) ≤ _).trans ub)
theorem bd_mono {N M : ℕ} {u : ℂ → ℂ} (hu : Bd N u) (h : M ≤ N) : Bd M u := fun a b => by
  obtain ⟨e, C, h1⟩ := hu a b
  refine ⟨e, C, fun s hs1 hs2 hs3 => ⟨(h1 s hs1 hs2 hs3).1, le_trans ?_ (h1 s hs1 hs2 hs3).2⟩⟩
  have : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  gcongr
theorem growthBound_multiset_prod {ι : Type} (θ : Multiset ι) (u : ι → ℂ → ℂ) (h : ∀ j ∈ θ, ∀ N, Bd N (u j)) :
    ∀ N, Bd (N * Multiset.card θ) fun s => (θ.map fun j => u j s).prod := by
  induction θ using Multiset.induction_on with
  | empty => intro N; simpa using bd_one
  | cons y θ ih =>
    intro N
    have := bd_mul (h y (Multiset.mem_cons_self _ _) N) (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)) N)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    convert this using 1; ring
theorem growthBound_finset_prod {ι : Type} (S : Finset ι) (u : ι → ℂ → ℂ) (d : ι → ℕ) (h : ∀ i ∈ S, ∀ N, Bd (N * d i) (u i)) :
    ∀ N, Bd (N * ∑ i ∈ S, d i) fun s => ∏ i ∈ S, u i s := by
  induction S using Finset.induction_on with
  | empty => intro N; simpa using bd_one
  | insert y S hy ih =>
    intro N
    have := bd_mul (h y (Finset.mem_insert_self _ _) N) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) N)
    simp only [Finset.prod_insert hy, Finset.sum_insert hy]
    convert this using 1; ring
theorem growthBound_realLFactorInv (r : RI) (x : ℝ) (N : ℕ) : Bd N fun s => RI.RealWeilLFactorInv r (s + x) := fun a b => by
  rcases r with ⟨e', y⟩ | ⟨k, y⟩
  · obtain ⟨e, C, h⟩ := gammaReal_decay_vertical_strip (x + y * Complex.I + ((e'.toNat : ℕ) : ℂ)) a b N
    refine ⟨e, C, fun s hs1 hs2 hs3 => ?_⟩
    have eq : s + x + y * Complex.I + ((e'.toNat : ℕ) : ℂ) = s + (x + y * Complex.I + ((e'.toNat : ℕ) : ℂ)) := by ring
    simp only [RI.RealWeilLFactorInv, eq, inv_inv]
    exact ⟨inv_ne_zero (h s hs1 hs2 hs3).1, (h s hs1 hs2 hs3).2⟩
  · obtain ⟨e, C, h⟩ := gammaComplex_decay_vertical_strip (x + y * Complex.I + ((k : ℕ) : ℂ) / 2) a b N
    refine ⟨e, C, fun s hs1 hs2 hs3 => ?_⟩
    have eq : s + x + y * Complex.I + ((k : ℕ) : ℂ) / 2 = s + (x + y * Complex.I + ((k : ℕ) : ℂ) / 2) := by ring
    simp only [RI.RealWeilLFactorInv, eq, inv_inv]
    exact ⟨inv_ne_zero (h s hs1 hs2 hs3).1, (h s hs1 hs2 hs3).2⟩
theorem growthBound_parameterLFactorInv (θ : WeilDeligneTheory.locR.Par) (N : ℕ) : Bd (N * Multiset.card θ) (ParameterLFactorInv θ) :=
  growthBound_multiset_prod θ (fun a s => RI.RealWeilLFactorInv a.1 (s + a.2)) (fun j _ N => growthBound_realLFactorInv j.1 j.2 N) N
theorem diff_parameterLFactorInv (θ : WeilDeligneTheory.locR.Par) : Differentiable ℂ (ParameterLFactorInv θ) := by
  induction θ using Multiset.induction_on with
  | empty =>
    have : ParameterLFactorInv (0 : WeilDeligneTheory.locR.Par) = fun _ => 1 := by funext s; simp [ParameterLFactorInv]
    rw [this]; exact differentiable_const _
  | cons y θ ih =>
    have : ParameterLFactorInv (y ::ₘ θ) = fun s => WeilDeligneTheory.locR.Linv y.1 (s + y.2) * ParameterLFactorInv θ s := by funext s; simp [ParameterLFactorInv]
    rw [this]
    exact ((WeilDeligneTheory.laws_real.L_diff y.1).1.comp (differentiable_id.add_const _)).mul ih
end RankinSelbergTheory.GammaVerticalStrips
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GammaVerticalStrips
open AutomorphicRepresentationsGL SymmetricPowerDeduction SymmetricPowerDeduction.Loc
theorem parR_ne {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (w : RP K) :
    π.parR w ≠ 0 := by
  obtain ⟨β, a, ε, -, -, e, -⟩ := (((LocalCoefficients.locInf K n π).1 w).1 (π.parR w)).2 rfl
  rw [e]
  have := (Fin.pos (β.blk ⟨0, hn⟩)).ne'
  simpa using this
theorem realParameter_tensor_ne_zero (a b : RI) : RI.realWeilTensorDecomposition a b ≠ 0 := by
  rcases a with a | a <;> rcases b with b | b <;> simp [RI.realWeilTensorDecomposition, RI.D]
theorem tenP_ne_zero {φ ψ : WeilDeligneTheory.locR.Par} (h : φ ≠ 0) (h' : ψ ≠ 0) : tenP φ ψ ≠ 0 := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero h'
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero (realParameter_tensor_ne_zero a.1 b.1)
  intro h0
  have hm : (c, a.2 + b.2) ∈ tenP φ ψ :=
    Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_bind.2 ⟨b, hb, Multiset.mem_map.2 ⟨c, hc, rfl⟩⟩⟩
  rw [h0] at hm
  exact (Multiset.notMem_zero _ hm).elim
theorem gs (hE : Ent) : AutomorphicRepresentationsGL.RankinSelbergBoundedInStrips := by
  intro K n m π π' P Pd ε L hn hm c c' hJ hL hC a b
  have u : π.Unitary := ⟨0, by simp, c⟩
  have u' : π'.Unitary := ⟨0, by simp, c'⟩
  obtain ⟨f, q, d, hd, fd, fp, hf⟩ : ∃ (f : ℂ → ℂ) (q : ℂ) (d : ℕ), d ≤ 1 ∧ Differentiable ℂ f ∧ Poly f ∧
      HasEulerProductFarRight P (fun s => (s - q) ^ d) f := by
    have E := hE K.K n m π π' P Pd ε hn hm u u' hJ
    by_cases hD : ∃ t, Du π π' t
    · obtain ⟨t, ht⟩ := hD
      obtain ⟨f, fd, fp, -, hf⟩ := E.2 t ht
      refine ⟨f, 1 + t * Complex.I, 1, le_rfl, fd, fp, ?_⟩
      rw [show (fun s : ℂ => (s - (1 + t * Complex.I)) ^ 1) = fun s => s - 1 - t * Complex.I from
        funext fun s => by ring]
      exact hf
    · push Not at hD
      obtain ⟨f, fd, fp, hf⟩ := E.1 hD
      refine ⟨f, 0, 0, zero_le_one, fd, fp, ?_⟩
      rw [show (fun s : ℂ => (s - 0) ^ 0) = 1 from funext fun s => by simp]
      exact hf
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun s => ∏ w, ParameterLFactorInv (AutomorphicRepresentationsGL.tR π π' w) s := ⟨_, rfl⟩
  obtain ⟨x1, h1⟩ := hC
  obtain ⟨x2, h2⟩ := hf
  have ev : ∀ s : ℂ, max x1 x2 < s.re → (s - q) ^ d * L s * G s = f s := fun s hs => by
    obtain ⟨a1, p1, e1⟩ := h1 s (lt_of_le_of_lt (le_max_left _ _) hs)
    obtain ⟨a2, p2, e2⟩ := h2 s (lt_of_le_of_lt (le_max_right _ _) hs)
    have : a1 = a2 := p1.unique p2
    have gs : G s = ∏ w, ParameterLFactorInv (AutomorphicRepresentationsGL.tR π π' w) s := by rw [hG]
    rw [← gs] at e1
    rw [e2, ← this, mul_assoc, e1]; simp
  have D1 : Differentiable ℂ fun s => (s - q) ^ d * L s * G s :=
    (((differentiable_id.sub_const q).pow d).mul hL).mul
      (hG ▸ Differentiable.fun_finsetProd fun w _ => diff_parameterLFactorInv _)
  have key : (fun s => (s - q) ^ d * L s * G s) = f := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (D1.differentiableOn.analyticOnNhd isOpen_univ)
      (fd.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := ((max x1 x2 + 1 : ℝ) : ℂ)) ?_
    have : IsOpen {s : ℂ | max x1 x2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [this.mem_nhds (by show max x1 x2 < (((max x1 x2 + 1 : ℝ)) : ℂ).re; simp)] with s hs using ev s hs
  obtain ⟨Cf, Nf, hfb⟩ := fp a b
  obtain w0 : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K := Classical.arbitrary _
  have c0 : 0 < Multiset.card (AutomorphicRepresentationsGL.tR π π' w0) :=
    Multiset.card_pos.2 (tenP_ne_zero (parR_ne π hn (rp w0)) (parR_ne π' hm (rp w0)))
  have tot : 1 ≤ ∑ w, Multiset.card (AutomorphicRepresentationsGL.tR π π' w) := c0.trans_le
      (Finset.single_le_sum (f := fun w => Multiset.card (AutomorphicRepresentationsGL.tR π π' w)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w0))
  have hGd : Bd (Nf + 2) G := hG ▸ bd_mono (growthBound_finset_prod Finset.univ (fun w => ParameterLFactorInv (AutomorphicRepresentationsGL.tR π π' w))
    (fun w => Multiset.card (AutomorphicRepresentationsGL.tR π π' w)) (fun w _ N => growthBound_parameterLFactorInv _ N) (Nf + 2)) (Nat.le_mul_of_pos_right _ tot)
  obtain ⟨e, CG, hGb⟩ := hGd a b
  refine ⟨max (max e 1) (|q.im| + 1), by positivity, (|a| + |b| + 1) ^ 2 * |Cf| * CG, fun s hs h1' h2' => ?_⟩
  obtain ⟨G0, Gb⟩ := hGb s h1' h2' ((le_max_left _ _).trans ((le_max_left _ _).trans hs))
  have hsq : |q.im| + 1 ≤ |s.im| := (le_max_right _ _).trans hs
  have hQ : 1 ≤ ‖(s - q) ^ d‖ := by
    rw [norm_pow]
    apply one_le_pow₀
    have h3 : |(s - q).im| ≤ ‖s - q‖ := Complex.abs_im_le_norm _
    have h4 : |s.im| - |q.im| ≤ |s.im - q.im| := abs_sub_abs_le_abs_sub _ _
    simp only [Complex.sub_im] at h3
    linarith
  have k1 : (s - q) ^ d * L s * G s = f s := congrFun key s
  have eq1 : (s - q) ^ d * L s = f s * (G s)⁻¹ := by rw [← k1, mul_inv_cancel_right₀ G0]
  have hLs : ‖L s‖ ≤ ‖f s‖ * ‖(G s)⁻¹‖ := by
    calc ‖L s‖ ≤ ‖(s - q) ^ d‖ * ‖L s‖ := le_mul_of_one_le_left (norm_nonneg _) hQ
      _ = ‖f s * (G s)⁻¹‖ := by rw [← norm_mul, eq1]
      _ = _ := norm_mul _ _
  have T0 : 0 ≤ |s.im| := abs_nonneg _
  have hre : |s.re| ≤ |a| + |b| := abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩
  have hs1 : ‖s‖ ≤ (|a| + |b| + 1) * (1 + |s.im|) := by
    have := Complex.norm_le_abs_re_add_abs_im s
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hs2 : ‖s - 1‖ ≤ (|a| + |b| + 1) * (1 + |s.im|) := by
    have := norm_sub_le s 1
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [norm_one] at *
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hf' : ‖f s‖ ≤ |Cf| * (1 + |s.im|) ^ Nf := (hfb s h1' h2').trans (by gcongr; exact le_abs_self _)
  calc ‖s * (s - 1) * L s‖ = ‖s‖ * ‖s - 1‖ * ‖L s‖ := by rw [norm_mul, norm_mul]
    _ ≤ ((|a| + |b| + 1) * (1 + |s.im|)) * ((|a| + |b| + 1) * (1 + |s.im|)) * (‖f s‖ * ‖(G s)⁻¹‖) := by
        gcongr
    _ ≤ ((|a| + |b| + 1) * (1 + |s.im|)) * ((|a| + |b| + 1) * (1 + |s.im|)) *
        (|Cf| * (1 + |s.im|) ^ Nf * ‖(G s)⁻¹‖) := by gcongr
    _ = (|a| + |b| + 1) ^ 2 * |Cf| * (‖(G s)⁻¹‖ * (1 + |s.im|) ^ (Nf + 2)) := by ring
    _ ≤ (|a| + |b| + 1) ^ 2 * |Cf| * CG := by gcongr
end RankinSelbergTheory.GammaVerticalStrips
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.LocalZetaIntegrals₂
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs poly_ev qc0)

theorem split {ι : Type} {g : ι → ℂ} {S : Finset ι} {a b : ℂ} (h : HasProd g a)
    (h' : HasProd (fun w : {w // w ∉ S} => g w) b) : a = (∏ u ∈ S, g u) * b :=
  h.unique ((S.hasProd g).mul_compl h')

theorem le_P0 {F : Type} [Field F] [NumberField F] {n m : ℕ} {v : AdelicSymplecticBasics.Pl F} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)}
    {ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) v)} {ψ} {P Pd : ℂ[X]} {ε} (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : P.eval 0 = 1 := by
  rcases L with ⟨_, L⟩ | ⟨_, L⟩ | ⟨_, L⟩ <;> exact L.1.1

theorem localAdditiveCharacter_continuous_ne_one (k : CharactersWithLocalConditions.Fld) [NumberField k] (v : Pl k) :
    Continuous (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) ∧ WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v) ≠ 1 := by
  rw [RankinSelbergTheory.standard_characters_eq]; exact ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont _, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne _⟩

theorem dXs {F : Type} [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) (R : ℂ[X]) :
    Differentiable ℂ fun s => R.eval (Xs v s) :=
  R.differentiable.comp (differentiable_neg.const_cpow (Or.inl qc0))

theorem localFactorsHaveNoPoles_of_entire (hP : Part) (hE : Ent) (hF : FacEx) : LocalFactorsHaveNoPoles₂ := by
  intro k _ n m π π' P Pd ε hn hm u u' J v s hs
  obtain ⟨S1, α, hα⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π
  obtain ⟨S2, β, hβ⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π'
  set S : Finset (Pl k) := insert v (S1 ∪ S2) with hSdef
  have sα : Sat π S α := RankinSelbergTheory.GammaVerticalStrips.sat_mono hα (fun x hx => by simp [S, hx])
  have sβ : Sat π' S β := RankinSelbergTheory.GammaVerticalStrips.sat_mono hβ (fun x hx => by simp [S, hx])
  have hPe : ∀ w ∉ S, P w = rankinSelbergEulerPolynomial (α w) (β w) := fun w hw => by
    obtain ⟨c, c1⟩ := localAdditiveCharacter_continuous_ne_one k w
    obtain ⟨g, gn⟩ := sha hF k n π w _ hn c c1
    obtain ⟨g', gn'⟩ := sha hF k m π' w _ hm c c1
    exact (le_unr hn hm g g' (sα w hw) (sβ w hw) c c1 gn gn' (J w)).1
  have P0 : ∀ w, P w ≠ 0 := fun w e => by simpa [e] using le_P0 (J w)
  have key : ∀ {f Q L : ℂ → ℂ}, HasEulerProductFarRight P Q f → IsPartialRankinSelbergL S α β L →
      ∀ᶠ s in lR, f s * ∏ w ∈ S, (P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)) = Q s * L s := by
    intro f Q L hf hL
    obtain ⟨x₀, hf⟩ := hf
    have e1 : ∀ᶠ s : ℂ in lR, x₀ < s.re ∧ 1 < s.re := ev_lR.2 ⟨max x₀ 1, fun s hs =>
      ⟨(le_max_left _ _).trans_lt hs, (le_max_right _ _).trans_lt hs⟩⟩
    filter_upwards [e1, (Filter.eventually_all_finset S).2 fun w _ => poly_ev (v := w) (P0 w)] with s a hne
    obtain ⟨b, hb, hfb⟩ := hf s a.1
    have hl : HasProd (fun w : {w // w ∉ S} => ((P w).eval ((SymplecticTransfer.qv w.1 : ℂ) ^ (-s)))⁻¹) (L s) := by
      convert hL s a.2 using 2 with w
      rw [hPe w.1 w.2, rankinSelbergEulerPolynomial_eval]
    have h1 : (∏ w ∈ S, ((P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹) * ∏ w ∈ S, (P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)) = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun w hw => inv_mul_cancel₀ (hne w hw)
    rw [hfb, split hb hl]
    linear_combination (Q s * L s) * h1
  have Fd : ∀ f : ℂ → ℂ, Differentiable ℂ f →
      Differentiable ℂ fun s => f s * ∏ w ∈ S, (P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)) := fun f fd =>
    fd.mul (by
      have := Differentiable.finsetProd (u := S) fun w _ => dXs w (P w)
      rw [Finset.prod_fn] at this; exact this)
  have z : ∀ f : ℂ → ℂ, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = 0 → f s * ∏ w ∈ S, (P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)) = 0 :=
    fun f h0 => by rw [Finset.prod_eq_zero (Finset.mem_insert_self v _) h0, mul_zero]
  by_cases hD : ∃ t, Du π π' t
  · obtain ⟨t, ht⟩ := hD
    obtain ⟨f, fd, -, -, hf⟩ := (hE k n m π π' P Pd ε hn hm u u' J).2 t ht
    obtain ⟨g, L, gd, -, hL, g0, hg⟩ := (hP k n m π π' S α β hn hm u u' sα sβ).2 t ht
    have e := C4.ext_lR (Fd f fd) gd (by
      filter_upwards [key hf hL, ev_lR.2 ⟨1, fun s hs => hs⟩] with s h1 h2
      rw [h1, hg s h2])
    exact fun h0 => g0 s hs (by rw [← congrFun e s]; exact z f h0)
  · push Not at hD
    obtain ⟨f, fd, -, hf⟩ := (hE k n m π π' P Pd ε hn hm u u' J).1 hD
    obtain ⟨L, Ld, -, hL, L0⟩ := (hP k n m π π' S α β hn hm u u' sα sβ).1 hD
    have e := C4.ext_lR (Fd f fd) Ld (by
      filter_upwards [key hf hL] with s h
      rw [h, Pi.one_apply, one_mul])
    exact fun h0 => L0 s hs (by rw [← congrFun e s]; exact z f h0)

end RankinSelbergTheory.LocalZetaIntegrals₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL Polynomial RankinSelbergTheory.C4
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne psi_unram)
open AutomorphicComparison (GLv Rp)
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
theorem isLaurent_one {v : Pl K} : La v (fun _ => (1 : ℂ)) := ⟨1, 0, fun s => by simp⟩
theorem isLaurent_polynomial_eval {v : Pl K} (P : ℂ[X]) : La v fun s => P.eval (Xs v s) := ⟨P, 0, fun s => by simp⟩
theorem shift_ne {Q : ℂ → ℂ} (h : Q ≠ 0) (u : ℂ) : (fun s => Q (s + u)) ≠ 0 := fun e =>
  h (funext fun s => by simpa using congrFun e (s - u))
theorem eulerFactor_pair_shift (v : Pl K) {n : ℕ} (α : Fin n → ℂ) (β : Fin 1 → ℂ) (u₁ u₂ s : ℂ) :
    eul α (bt2 v (β 0) u₁ u₂) (Xs v s) = eul α β (Xs v (s + u₁)) * eul α β (Xs v (s + u₂)) := by
  simp only [eul, Fin.prod_univ_two, Fin.prod_univ_one, bt2, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Finset.prod_mul_distrib, Xs, neg_add, Complex.cpow_add _ _ qc0]
  refine Finset.prod_congr rfl fun i _ => by ring
theorem eulerFactor_inv_pair_shift (v : Pl K) {n : ℕ} (α : Fin n → ℂ) (β : Fin 1 → ℂ) (u₁ u₂ s : ℂ) :
    eul α⁻¹ (bt2 v (β 0) u₁ u₂)⁻¹ (Xs v s) = eul α⁻¹ β⁻¹ (Xs v (s + -u₁)) * eul α⁻¹ β⁻¹ (Xs v (s + -u₂)) := by
  have q := qc0 (v := v)
  simp only [eul, Fin.prod_univ_two, Fin.prod_univ_one, bt2, Pi.inv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Finset.prod_mul_distrib, Xs, neg_add, neg_neg, Complex.cpow_add _ _ q, mul_inv, ← Complex.cpow_neg]
  refine Finset.prod_congr rfl fun i _ => by ring
theorem eul_ne {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {v : Pl K} {s : ℂ}
    (h : ∀ i j, ‖α i * β j‖ < qv v ^ s.re) : eul α β (Xs v s) ≠ 0 := by
  simp only [eul]
  refine prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 fun e => ?_
  have h1 : ‖α i * β j * Xs v s‖ = 1 := by rw [← e, norm_one]
  rw [norm_mul, Xs, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v)] at h1
  have := h i j
  have q0 := residueCard_pos₃ v
  have : ‖α i * β j‖ * qv v ^ (-s).re < 1 := by
    rw [Complex.neg_re, Real.rpow_neg q0.le]
    rwa [← div_eq_mul_inv, div_lt_one (by positivity)]
  linarith
theorem functionalEquationData_shift_product {ρ : Cusp K (Fin N)} {χ : Cusp K (Fin 1)} (D : Dat ρ χ) (hN : 2 < N) {P₁ Pd₁ : Pl K → ℂ[X]}
    {ε₁ : Pl K → ℂ → ℂ} (J : IsLocalFactorData ρ χ P₁ Pd₁ ε₁) (u₁ u₂ : ℂ) {Ψ Ψd : ℂ → ℂ} {W' : ∀ v : Pl K, GLv (Fin 2) v → ℂ}
    {η : Pl K → ℂ} {Q₁ f₁ : ℂ → ℂ} (hQ : Differentiable ℂ Q₁) (Q0 : Q₁ ≠ 0) (hf : Differentiable ℂ f₁) (lf : LfK P₁ Q₁ f₁)
    (hloc : ∀ v, ∃ W ∈ Wh (ρ.loc v) (psi v), (∀ s, PsiJ (psi v) 0 W (W' v) s = 1) ∧ ∃ e',
      Quot v (P2 Pd₁ (-u₁) (-u₂) v) (PsiJ (psi v) (N - 2 - 1) (rt (partialLongWeylElement₂ N 2 v) (tilde W)) (tilde (W' v))) e' ∧
        ∀ s, e' (1 - s) = η v * (ε₁ v (s + u₁) * ε₁ v (s + u₂)) * (P2 P₁ u₁ u₂ v).eval (Xs v s))
    (hunr : ∀ v ∉ D.S, IsCasselmanShalika (psi v)⁻¹ (bt2 v (D.β v 0) u₁ u₂) (W' v) ∧ η v = 1) (h0 : ∀ v, η v ≠ 0)
    (hd : ∀ W, Adm true ρ W → HasDualCommonContinuation 1 Ψ Ψd (fun v => PsiJ (psi v) 0 (W v) (W' v))
      fun v => PsiJ (psi v) (N - 2 - 1) (rt (partialLongWeylElement₂ N 2 v) (tilde (W v))) (tilde (W' v))) :
    Pack Ψ Ψd (∏ᶠ v, η v) (P2 P₁ u₁ u₂) (P2 Pd₁ (-u₁) (-u₂)) fun s => ∏ᶠ v, ε₁ v (s + u₁) * ε₁ v (s + u₂) := by
  classical
  have hn : 0 < N := by omega
  have hm : 0 < 1 := one_pos
  choose W1 a1 a2 a3 using hloc
  obtain ⟨⟨E, e⟩, E', e'⟩ := D.ep hn hm J
  have nq : ∀ (v : Pl K) (u : ℂ), ‖(qv v : ℂ) ^ (-u)‖ = qv v ^ (-u.re) := fun v u => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v)]; simp
  have c : ∀ᶠ s in lR, ∀ v ∉ D.S, PsiJ (psi v) 0 (D.W v) (W' v) s * (P2 P₁ u₁ u₂ v).eval (Xs v s) = 1 ∧
      PsiJ (psi v) (N - 2 - 1) (rt (partialLongWeylElement₂ N 2 v) (tilde (D.W v))) (tilde (W' v)) s *
        (P2 Pd₁ (-u₁) (-u₂) v).eval (Xs v s) = 1 := by
    filter_upwards [ev_lR.2 ⟨D.C + |u₁.re| + |u₂.re| + 1, fun s h => h⟩] with s hs v hv
    have i := hecke_ne (D.h v hv)
    have i' := hecke_ne (D.h' v hv)
    have ib : ∀ j, bt2 v (D.β v 0) u₁ u₂ j ≠ 0 := fun j => by
      fin_cases j <;> simp [bt2, i' 0, Complex.cpow_eq_zero_iff, (residueCard_pos₃ v).ne']
    have q1 := one_lt_residueCard₇ v
    have key : ∀ (a : ℂ) (u : ℂ), ‖a‖ ≤ qv v ^ D.C → |u.re| ≤ |u₁.re| + |u₂.re| → ‖a * (qv v : ℂ) ^ (-u)‖ < qv v ^ s.re := by
      intro a u ha hu
      rw [norm_mul, nq]
      calc _ ≤ qv v ^ D.C * qv v ^ (-u.re) := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = qv v ^ (D.C + -u.re) := (Real.rpow_add (residueCard_pos₃ v) _ _).symm
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt q1 (by linarith [neg_abs_le u.re, le_abs_self u.re])
    have lt : ∀ i j, ‖D.α v i * bt2 v (D.β v 0) u₁ u₂ j‖ < qv v ^ s.re := fun a j => by
      fin_cases j
      · simpa [bt2, mul_assoc] using key _ u₁ (D.b v hv a 0) (by linarith [abs_nonneg u₂.re])
      · simpa [bt2, mul_assoc] using key _ u₂ (D.b v hv a 0) (by linarith [abs_nonneg u₁.re])
    have lt' : ∀ i j, ‖(D.α v)⁻¹ i * (bt2 v (D.β v 0) u₁ u₂)⁻¹ j‖ < qv v ^ s.re := fun a j => by
      have e : ∀ u : ℂ, ((qv v : ℂ) ^ (-u))⁻¹ = (qv v : ℂ) ^ (-(-u)) := fun u => by rw [Complex.cpow_neg, inv_inv, neg_neg]
      fin_cases j
      · refine lt_of_eq_of_lt ?_ (key _ (-u₁) (D.b' v hv a 0) (by simp only [Complex.neg_re, abs_neg]; linarith [abs_nonneg u₂.re]))
        congr 1
        show (D.α v a)⁻¹ * (D.β v 0 * (qv v : ℂ) ^ (-u₁))⁻¹ = _
        simp only [Pi.inv_apply, neg_neg]; rw [mul_inv, Complex.cpow_neg, inv_inv]; ring
      · refine lt_of_eq_of_lt ?_ (key _ (-u₂) (D.b' v hv a 0) (by simp only [Complex.neg_re, abs_neg]; linarith [abs_nonneg u₁.re]))
        congr 1
        show (D.α v a)⁻¹ * (D.β v 0 * (qv v : ℂ) ^ (-u₂))⁻¹ = _
        simp only [Pi.inv_apply, neg_neg]; rw [mul_inv, Complex.cpow_neg, inv_inv]; ring
    have un := D.unr hn hm J v hv
    refine ⟨?_, ?_⟩
    · rw [psiJ_eq_inv_eulerFactor (selfDualVolume_of_unramified (D.u v hv)) (D.u v hv) (D.w v hv).2 (hunr v hv).1 (by omega) i ib lt, P2_eval, un.1,
        rankinSelbergEulerPolynomial_eval, rankinSelbergEulerPolynomial_eval]
      rw [← eulerFactor_pair_shift v (D.α v) (D.β v) u₁ u₂ s]
      exact inv_mul_cancel₀ (eul_ne lt)
    · rw [isCasselmanShalika_rightTranslate (cs_tilde (D.w v hv).2 i) (blockWeylElement_mem_integralGL (by omega)), psiJ_eq_inv_eulerFactor (selfDualVolume_of_unramified (D.u v hv)) (unram_inv (D.u v hv))
        (cs_tilde (D.w v hv).2 i) (cs_tilde (hunr v hv).1 ib) (by omega) (fun a => inv_ne_zero (i a))
        (fun a => inv_ne_zero (ib a)) lt', P2_eval, un.2.1, rankinSelbergEulerPolynomial_eval, rankinSelbergEulerPolynomial_eval, ← eulerFactor_inv_pair_shift v (D.α v) (D.β v) u₁ u₂ s]
      exact inv_mul_cancel₀ (eul_ne lt')
  refine pack_abs (X := fun v => GLv (Fin N) v → ℂ) (ok := fun v W => W = W1 v ∨ (v ∉ D.S ∧ W = D.W v))
    (Z := fun v W => PsiJ (psi v) 0 W (W' v))
    (Zd := fun v W => PsiJ (psi v) (N - 2 - 1) (rt (partialLongWeylElement₂ N 2 v) (tilde W)) (tilde (W' v))) (S := D.S) (x0 := D.W)
    (Q1 := 1) (eulerProduct_mul_shift e u₁ u₂) (eulerProduct_mul_shift e' (-u₁) (-u₂)) (hQ.comp (by fun_prop) |>.mul (hQ.comp (by fun_prop)))
    (differentiable_const 1) (mul_ne (hQ.comp (by fun_prop)) (hQ.comp (by fun_prop)) (shift_ne Q0 u₁) (shift_ne Q0 u₂))
    one_ne_zero ((hf.comp (by fun_prop)).mul (hf.comp (by fun_prop))) (isFinitePart_mul_shift lf u₁ u₂)
    (fun v => mono_sh (D.mono hn hm J v) u₁ u₂) h0 (fun v x o => ?_) (fun v => ⟨W1 v, .inl rfl, a2 v⟩)
    (fun v hv => ⟨.inr ⟨hv, rfl⟩, (hunr v hv).2, by
      have := (D.unr hn hm J v hv).2.2; funext s; simp [this]⟩) c fun W p q => hd W (D.adm (fun v => ?_) q)
  · rcases o with rfl | ⟨hv, rfl⟩
    · obtain ⟨e1, q1, r1⟩ := a3 v
      refine ⟨fun s => (P2 P₁ u₁ u₂ v).eval (Xs v s), e1, quot_iff.2 ⟨isLaurent_polynomial_eval _, .of_forall fun s => by rw [a2 v s, one_mul]⟩,
        q1, r1⟩
    · refine ⟨fun _ => 1, fun _ => 1, quot_iff.2 ⟨isLaurent_one, c.mono fun s h => (h v hv).1.symm⟩,
        quot_iff.2 ⟨isLaurent_one, c.mono fun s h => (h v hv).2.symm⟩, fun s => ?_⟩
      rw [(hunr v hv).2, (D.unr hn hm J v hv).2.2]; simp
  · rcases p v with e | ⟨hv, e⟩ <;> rw [e]
    exacts [a1 v, (D.w v hv).1]
end RankinSelbergTheory.GlobalIntegralRelations
end
end

import Gln.ArtinConjecture.AllFields.EveryField.Operators.CurvedCycle.SummationByParts
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CurvedCycle.LatticeMean
noncomputable section
open Matrix MeasureTheory NumberField Filter Topology
namespace ArtinAllFields.EF.Op.CurvedCycle.Cv
open ArtinSoluble.L.Op ArtinSoluble.L.Op.Th
variable {k L I D : Type} [Field k] [NumberField k] [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {σ : k →+* ℂ} (q : D ≃ I ⊕ I) (o : L ⊕ I ⊕ I ≃ D ⊕ L)

def ord : L ⊕ I ⊕ I ≃ D ⊕ L := (Equiv.sumComm _ _).trans (q.symm.sumCongr (.refl L))
def sgn : ℤˣ := Equiv.Perm.sign (o.trans (ord q).symm)

section
variable {δ : D → I → k} (G : Data L σ δ) (a b : L) (c : ℝ) (s : L → ℝ) (x : L → ℂ) (y : I → ℂ)

theorem lin_eq : lin (wt a b c s) (Sum.elim x (Sum.elim y 0)) = Sum.elim (fun i => s i * star (x i)) (Sum.elim (fun i => s a * star (y i)) 0) := by
  ext (j | j | j) <;> simp [lin, wt]

theorem det_jac : (of fun j => jac G a b c s (Sum.elim x (Sum.elim y 0)) (o j)).det = sgn q o * (realCoordMatrix σ q δ).det * (2 * Complex.I * s a) ^ Fintype.card I *
    (∏ i, star (x i)) * star (of fun i => (G.α i).map σ *ᵥ x).det * (of fun i => (fun i => s i * star (x i)) ᵥ* (G.β i).map σ).det := by
  set A := of fun i => (G.α i).map σ *ᵥ x
  set B := of fun i => (fun i => s i * star (x i)) ᵥ* (G.β i).map σ
  let C : Matrix (I ⊕ I) (I ⊕ I) ℂ := of fun j => Sum.elim (fun i => star (σ (δ (q.symm j) i))) fun i => σ (δ (q.symm j) i)
  have hC : C = Complex.ofRealHom.mapMatrix ((realCoordMatrix σ q δ)ᵀ.submatrix q.symm q.symm) * fromBlocks 1 1 (-(Complex.I • 1)) (Complex.I • 1) := by
    ext j (i | i) <;> simp [C, mul_apply, one_apply, realCoordMatrix, co] <;> apply Complex.ext <;> simp
  have e : (of fun j => jac G a b c s (Sum.elim x (Sum.elim y 0)) (ord q j)) = fromBlocks 1 0 0 (-C) * reindex (Equiv.sumAssoc L I I) (Equiv.sumAssoc L I I)
      (fromBlocks (fromBlocks (diagonal (star x)) (of fun i j => ((Pi.single i 1 : L → ℝ) a) * star (y j)) 0 ((s a : ℂ) • Aᴴᵀ)) 0
        (fromCols (of fun i => (fun i => s a * star (y i)) ᵥ* (G.α i).map σ) 0) B) := by
    have n (d) : nu G d *ᵥ Sum.elim x (Sum.elim y 0) = Sum.elim (0 : L → ℂ) (Sum.elim (∑ i, σ (δ d i) • A i) 0) := by
      simp [nu_eq, fromBlocks_mulVec, sum_mulVec, smul_mulVec]; rfl
    ext (i | i) j
    · obtain j | j | j := j <;> simp [jac, ord, lin_eq, mul_apply, one_apply]
      by_cases h : i = j <;> simp [h]
    · simp only [of_apply, show ord (L := L) q (.inr i) = .inl (q.symm i) from rfl, jac, Sum.elim_inl, n, lin_eq]
      obtain j | j | j := j <;> simp [nu_eq, vecMul_fromBlocks, mul_apply, C, B, vecMul_sum, vecMul_smul, Finset.mul_sum, mul_left_comm]
  have := det_permute (o.trans (ord q).symm) (of fun j => jac G a b c s (Sum.elim x (Sum.elim y 0)) (ord q j))
  simp only [submatrix, id, of_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at this
  rw [this, e, det_mul, det_reindex_self]
  simp only [det_fromBlocks_zero₁₂, det_neg, det_smul, det_transpose, det_conjTranspose, det_diagonal]
  rw [hC, det_mul, ← RingHom.map_det, det_submatrix_equiv_self, det_fromBlocks_one₁₁, Matrix.mul_one, sub_neg_eq_add, ← add_smul, det_smul]
  simp [sgn]; ring

def fn (z : L ⊕ I ⊕ I → ℂ) : ℂ := poly G o a b c s z * Real.exp (-qf (wt a b c s) z)

theorem exp_neg_quadraticForm_eq_mul_prod : Real.exp (-qf (wt a b c s) (Sum.elim x (Sum.elim y 0))) = Real.exp (-∑ i, s i * ‖x i‖ ^ 2) * ∏ i, Real.exp (-s a * ‖y i‖ ^ 2) := by
  simp [← Real.exp_sum, ← Real.exp_add, qf, wt, add_comm]

def lev : ℂ := G.P'.eval (fun i => s i * star (x i)) * (G.R'.eval (star x) * ∏ i, star (x i)) * Real.exp (-∑ i, s i * ‖x i‖ ^ 2)

theorem hasInt_fn (h : 0 < s a) :
    HasInt (fun y => fn o G a b c s (Sum.elim x (Sum.elim y 0))) (sgn q o * (realCoordMatrix σ q δ).det * (2 * Real.pi * Complex.I) ^ Fintype.card I * lev G s x) := by
  have ex (P : MvPolynomial (L ⊕ I ⊕ I) ℂ) (u : L → ℂ) (r : ℂ) : ∃ Q : MvPolynomial I ℂ, ∀ y, Q.eval y = P.eval (Sum.elim u (Sum.elim (fun i => r * y i) 0)) := by
    refine ⟨P.eval₂ MvPolynomial.C (Sum.elim (fun i => .C (u i)) (Sum.elim (fun i => .C r * .X i) 0)), fun y => ?_⟩
    rw [← MvPolynomial.eval_assoc]; congr 2; ext (j | j | j) <;> simp
  obtain ⟨P, hP⟩ := ex G.P (fun i => s i * star (x i)) (s a)
  obtain ⟨R, hR⟩ := ex G.R (star x) 1
  convert hasIntegral_antiholomorphic_mul_gaussian_via_fock h (P * R * .C ((of fun j => jac G a b c s (Sum.elim x (Sum.elim 0 0)) (o j)).det * Real.exp (-∑ i, s i * ‖x i‖ ^ 2))) using 1
  · ext y
    simp only [fn, poly, det_jac q, MvPolynomial.eval_mul, MvPolynomial.eval_C, hP, hR, exp_neg_quadraticForm_eq_mul_prod, lin_eq, Function.star_sumElim, star_zero, one_mul]
    simp only [Pi.star_apply, Complex.ofReal_mul, Complex.ofReal_prod, Pi.star_def]; ring
  · have := Complex.ofReal_ne_zero.2 h.ne'
    simp only [lev, G.evalP, G.evalR, det_jac q, MvPolynomial.eval_mul, MvPolynomial.eval_C, hP, hR, Pi.zero_apply, mul_zero, mul_pow, div_pow,
      show Sum.elim (fun _ : I => (0 : ℂ)) (0 : I → ℂ) = 0 from Sum.elim_zero_zero]
    field_simp

theorem gaussAt_eq : ArtinSoluble.Z.K.gaussAt (fun i => .single i i 1) (frac σ G.term G.P' G.R') s = ∑' l, G.term l * lev G s (σ ∘ l) := by
  have h (z : L → ℂ) : (of fun i => Matrix.single i i (1 : ℂ) *ᵥ z) = diagonal z := by
    ext i j; simp [single_mulVec, Function.update_apply, diagonal_apply, eq_comm]
  have v (z : L → ℂ) : Th.vec (fun i => .single i i 1) s z = fun i => s i * star (z i) := by
    ext; simp [Th.vec, sum_mulVec, single_mulVec, Function.update_apply]
  rw [gaussAt_frac]; refine tsum_congr fun l => ?_
  simp only [Th.term, h, v, lev]; simp [dotProduct, mul_left_comm (σ _), Complex.mul_conj', mul_assoc]

theorem nu_slice (m) (x : L → k) (y : I → k) : G.ν m *ᵥ Sum.elim x (Sum.elim y 0) = Sum.elim (0 : L → k) (Sum.elim (m ᵥ* of fun i => G.α i *ᵥ x) 0) := by
  ext (j | j | j) <;> simp [Rad.ν, sum_mulVec, smul_mulVec, fromBlocks_mulVec, vecMul, dotProduct]

theorem mv_slice (τ) (x : L → k) (y : I → k) : mv G τ *ᵥ σ ∘ Sum.elim x (Sum.elim y 0) =
    Sum.elim (σ ∘ x) (Sum.elim (fun i => σ (y i) - ∑ d, τ d * σ ((δ d ᵥ* of fun i => G.α i *ᵥ x) i)) 0) := by
  ext j
  simp only [mv, sub_mulVec, one_mulVec, sum_mulVec, smul_mulVec, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, nu, ← RingHom.map_mulVec, nu_slice]
  obtain j | j | j := j <;> simp

theorem cut_zero {l} (h : cut G {0} l ≠ 0) : ∃ p : (L → k) × (I → k), Sum.elim p.1 (Sum.elim p.2 0) = l := by
  rw [cut_ne] at h
  exact ⟨(l ∘ .inl, l ∘ .inr ∘ .inl), by ext (j | j | j); exacts [rfl, rfl, (congrFun h.1 j).symm]⟩

end

variable (hk : Module.finrank ℚ k = 2) (hσ : ¬ ComplexEmbedding.IsReal σ) (δ : Module.Basis D ℚ (I → k)) (G : Data L σ δ)
include hk hσ

theorem integral_main {a b c s} (h : Dom a b c (0 : D → ℝ) s) : ∫ τ in Set.Icc 0 1, ∑' l, cut G {0} l * fn o G a b c s (mv G τ *ᵥ σ ∘ l) =
    sgn q o * ((realCoordMatrix σ q δ).det / |(realCoordMatrix σ q δ).det| : ℝ) * (2 * Real.pi * Complex.I) ^ Fintype.card I * ∑' l, G.term l * lev G s (σ ∘ l) := by
  have := Th.countable (k := k)
  obtain ⟨w, sw, hw⟩ := dominated G hk hσ {0} a b (pol_poly G o a b) h
  replace hw : ∀ l, ∀ τ ∈ Set.Icc 0 1, ‖cut G {0} l * fn o G a b c s (mv G τ *ᵥ σ ∘ l)‖ ≤ w l := by simp only [mul_assoc] at hw; exact hw
  have cl (w : L ⊕ I ⊕ I → ℝ) : Continuous (lin w) := by unfold lin; fun_prop
  have cf : Continuous (fn o G a b c s) := by
    refine (((G.P.continuous_eval.comp (cl _)).mul (G.R.continuous_eval.comp continuous_star)).mul (Continuous.matrix_det (continuous_pi fun j => ?_))).mul (by unfold qf; fun_prop)
    change Continuous fun z => jac G a b c s z (o j)
    obtain d | i := o j <;> simp only [jac, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have S := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Icc (0 : D → ℝ) 1)) (F := fun l τ => cut G {0} l * fn o G a b c s (mv G τ *ᵥ σ ∘ l)) (fun l _ => w l)
    (fun l => Continuous.aestronglyMeasurable (by unfold mv; fun_prop)) (fun l => ae_restrict_of_forall_mem measurableSet_Icc (hw l)) (.of_forall fun _ => sw)
    continuous_const.integrableOn_Icc (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => (sw.of_norm_bounded (hw · τ hτ)).hasSum)
  have inj : Function.Injective fun p : (L → k) × (I → k) => Sum.elim p.1 (Sum.elim p.2 (0 : I → k)) := fun p p' e =>
    Prod.ext (congrArg (· ∘ Sum.inl) e) (congrArg (· ∘ Sum.inr ∘ Sum.inl) e)
  rw [← inj.hasSum_iff fun l hl => by simp [not_not.1 (mt (cut_zero G) hl)], Function.comp_def] at S
  simp only [mv_slice, integral_const_mul, show ∀ x y, cut G {0} (Sum.elim x (Sum.elim y 0)) = G.ϕ (Sum.elim x (Sum.elim y 0)) from fun _ _ => if_pos rfl] at S
  rw [← S.tsum_eq, S.summable.tsum_prod, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  replace S := S.summable.prod_factor x
  dsimp only at S ⊢
  by_cases z : (of fun i => G.α i *ᵥ x).det = 0
  · have : (of fun i => (G.α i).map σ *ᵥ σ ∘ x).det = 0 := by rw [← σ.map_zero, ← z, σ.map_det]; congr 1; ext; simp [RingHom.map_mulVec]
    simp only [fn, poly, det_jac q, lev, G.evalR, this]; simp
  obtain ⟨Λ, hΛ, supp⟩ := (fair_one_sub_singleton G a).tame.supp
  have add (y y' : I → k) : Sum.elim x (Sum.elim (y + y') (0 : I → k)) = Sum.elim x (Sum.elim y 0) + Sum.elim (0 : L → k) (Sum.elim y' 0) := by ext (j | j | j) <;> simp
  refine (mean q hσ (δ.map ((LinearEquiv.ofInjectiveEndo (of fun i => G.α i *ᵥ x).vecMulLinear
    (vecMul_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (Ne.isUnit z)))).restrictScalars ℚ)) δ (φ := fun y => G.ϕ (Sum.elim x (Sum.elim y 0)))
    ⟨_, Tm.lat_map hΛ (.mk' (· ∘ Sum.inr ∘ Sum.inl) fun _ _ => rfl) fun y => ⟨Sum.elim x (Sum.elim y 0), rfl⟩,
      fun y hy => ⟨Sum.elim x (Sum.elim y 0), (supp _ hy).elim fun n hn => by simpa using hn, rfl⟩⟩
    (fun d y => ?_) (fun d y => ?_) (hasInt_fn q o G a b c s (σ ∘ x) h.pos) S).trans (by rw [Data.term, Complex.ofReal_div]; ring)
  · refine Eq.trans ?_ (G.inv d _); rw [nu_slice, ← add]; rfl
  · simp only [add]; exact G.per d _

theorem tendsto_basis : Tendsto (G.curveThetaIntegral · o) atTop (𝓝 (sgn q o * ((realCoordMatrix σ q δ).det / |(realCoordMatrix σ q δ).det| : ℝ) * G.value)) := by
  choose g ig hg using fun S (p : L × L) => bound G hk hσ S p.1 p.2 (pol_poly G o p.1 p.2)
  have ae : ∀ᵐ s ∂orth L, s.Injective ∧ ∃ a b, Dom a b 1 (0 : D → ℝ) s := by
    refine .and ?_ (ae_orth.mono fun s hs => (Finite.exists_min s).imp fun a ha => (Finite.exists_max s).imp fun b hb => ⟨le_rfl, ⟨le_rfl, zero_le_one⟩, hs a, ha, hb⟩)
    rw [← orth_eq]
    refine ae_restrict_of_ae (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    by_cases e : i = j
    · simp [e]
    refine (measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_submodule volume (LinearMap.ker (.proj i - .proj j : (L → ℝ) →ₗ[ℝ] ℝ)) fun h => ?_)).mono (by simp +contextual [sub_eq_zero])
    simpa [e] using h.ge (Submodule.mem_top (x := Pi.single j 1))
  have key {a b c τ s} (inj : s.Injective) (h : Dom a b c τ s) : ‖G.theta c o (Sum.elim τ s)‖ ≤ ∑ p, (|g {0} p s| + |g {0}ᶜ p s|) ∧
      ‖G.theta c o (Sum.elim τ s) - ∑' l, cut G {0} l * fn o G a b 1 s (mv G τ *ᵥ σ ∘ l)‖ ≤ g {0}ᶜ (a, b) s / c := by
    obtain ⟨x, hx, lx⟩ := hg {0} (a, b) 1 τ s {h with one := le_rfl} fun _ => rfl
    obtain ⟨y, hy, ly⟩ := hg {0}ᶜ (a, b) c τ s h (by simp)
    simp only [mul_assoc] at hx hy
    change HasSum (fun l => cut G _ l * fn o G a b 1 s (mv G τ *ᵥ σ ∘ l)) _ at hx
    change HasSum (fun l => cut G _ l * fn o G a b c s (mv G τ *ᵥ σ ∘ l)) _ at hy
    have : G.theta c o (Sum.elim τ s) = x + y := by
      rw [theta_eq G o c τ inj h.lo h.hi, ← (hx.add hy).tsum_eq]
      refine tsum_congr fun l => ?_
      rw [mul_assoc, show G.ϕ l = cut G {0} l + cut G {0}ᶜ l by by_cases z : (fun i => l (.inr (.inr i))) = 0 <;> simp [cut, z], add_mul]
      refine congrArg (· + _) (mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun n => ?_))
      obtain ⟨p, rfl⟩ := cut_zero G n
      simp only [mv_slice, fn, poly, det_jac q, exp_neg_quadraticForm_eq_mul_prod, lin_eq]
    rw [this, hx.tsum_eq, add_sub_cancel_left]
    exact ⟨(norm_add_le_of_le (lx.trans ((div_one _).trans_le (le_abs_self _))) (ly.trans ((div_le_div_of_nonneg_right (le_abs_self _) (zero_le_one.trans h.one)).trans (div_le_self (abs_nonneg _) h.one)))).trans
      (Finset.single_le_sum (f := fun p => |g {0} p s| + |g {0}ᶜ p s|) (fun _ _ => by positivity) (Finset.mem_univ (a, b))), ly⟩
  have m (c) : Measurable fun p : (D → ℝ) × (L → ℝ) => G.theta c o (Sum.elim p.1 p.2) :=
    (measurable_theta G o c).comp (MeasurableEquiv.sumPiEquivProdPi fun _ : D ⊕ L => ℝ).symm.measurable
  rw [Data.value, ← mul_assoc, ArtinSoluble.Z.K.gauss, ← integral_const_mul]; simp only [Data.curveThetaIntegral, orth_eq, gaussAt_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ∑ p, (|g {0} p s| + |g {0}ᶜ p s|))
    (.of_forall fun c => (m c).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) ((eventually_ge_atTop 1).mono fun c hc => ae.mono fun s ⟨inj, a, b, h⟩ => ?_)
    (integrable_finsetSum _ fun p _ => (ig _ p).abs.add (ig _ p).abs) (ae.mono fun s ⟨inj, a, b, h⟩ => ?_)
  · exact (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun τ hτ => (key (a := a) (b := b) inj {h with one := hc, box := hτ}).1).trans (by simp [Measure.real, Real.volume_Icc_pi])
  rw [← integral_main q o hk hσ δ G h]
  exact tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun c => ((m c).comp (measurable_prodMk_right (y := s))).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun c hc => ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => (key (a := a) (b := b) inj {h with one := hc, box := hτ}).1) continuous_const.integrableOn_Icc
    (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm'
      ((eventually_ge_atTop 1).mono fun c hc => (key inj {h with one := hc, box := hτ}).2) (tendsto_const_nhds.div_atTop tendsto_id)))

theorem tendsto_curveThetaIntegral : ∃ e : ℤˣ, ∀ n : ℕ, n ≠ 0 → ∀ G : Data L σ (n • δ ·), Tendsto (G.curveThetaIntegral · o) atTop (𝓝 (e • G.value)) := by
  have q : D ≃ I ⊕ I := Fintype.equivOfCardEq (by have := Fintype.card_congr o; simp only [Fintype.card_sum] at this ⊢; omega)
  have d0 := det_rmat_ne_zero q hσ δ
  obtain ⟨e, he⟩ : ∃ e : ℤˣ, (realCoordMatrix σ q δ).det / |(realCoordMatrix σ q δ).det| = (e : ℤ) := by
    obtain h | h := abs_choice (realCoordMatrix σ q δ).det
    exacts [⟨1, by simp [h, d0]⟩, ⟨-1, by simp [h, d0]⟩]
  refine ⟨sgn q o * e, fun n n0 => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis D ℚ (I → k), ⇑b = (n • δ ·) := ⟨δ.unitsSMul fun _ => .mk0 n (by simpa), funext (by simp [Module.Basis.unitsSMul_apply, Nat.cast_smul_eq_nsmul])⟩
  rw [← hb]; intro G
  convert tendsto_basis q o hk hσ b G using 2
  rw [show realCoordMatrix σ q b = (n : ℝ) • realCoordMatrix σ q δ by ext; simp only [realCoordMatrix, hb, map_nsmul]; simp, det_smul, abs_mul, abs_pow, Nat.abs_cast, mul_div_mul_left _ _ (by positivity), he]
  simp [Units.smul_def]

end ArtinAllFields.EF.Op.CurvedCycle.Cv

import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.ArchimedeanWhittakerUnfolding
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open scoped Classical ComplexConjugate ComplexOrder ENNReal NNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open Function (update)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb Xs)
open Polynomial
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {N j : ℕ}
instance : (ηC.prod ηR).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
instance : SigmaFinite (ηC.prod ηR) := inferInstance
def ex (l τ : ℝ) : ℝ := Real.exp (-(l * τ))
def BesselTorusFunction (μ : ℝ) (t : ℂˣ) : ℂ := (LC t : ℂ) ^ (((1 - μ) / 2 : ℝ) : ℂ) * GammaWeightedTransform μ (ex 1) (LC t)
theorem Bf_eq_besselTorusFunction (μ : ℝ) (t) : NormMulScaledBesselK μ t = BesselTorusFunction μ t := by
  have p := norm_pos_iff.2 t.ne_zero
  rw [NormMulScaledBesselK, BesselTorusFunction, scaledBesselK_eq_gammaWeightedTransform p, ← Complex.ofReal_cpow (zero_lt_LC t).le, LC, ← Real.rpow_natCast, ← Real.rpow_mul p.le,
    show ((2 : ℕ) : ℝ) * ((1 - μ) / 2) = 1 + -μ by push_cast; ring, Real.rpow_add p, Real.rpow_one,
    show ex 1 = fun τ => Real.exp (-τ) from funext fun τ => by simp [ex]]
  push_cast; ring
theorem GB_ex_one_mul (μ l ε : ℝ) : GammaWeightedTransform μ (ex 1) (l * ε) = GammaWeightedTransform μ (ex l) ε := by
  simp only [GammaWeightedTransform, ex]; congr 1; funext ρ; congr 3; ring
theorem ex_cont (l) : Continuous (ex l) := by unfold ex; fun_prop
def IsBesselWhittaker (μ : ℝ) (w : ArchimedeanGL₃ K 2 → ℂ) : Prop := Continuous w ∧ (∀ u, IsArchimedeanUnitriangular u → ∀ g, w (u * g) = cb false u * w g) ∧
  ∀ g : ArchimedeanGL₃ K 2, (∀ v, Nrm (g.2 v)) → w g = ∏ v, BesselTorusFunction μ (tt (g.2 v))
theorem isBesselWhittaker_of_isSphericalWhittakerComplex {u₁ u₂ : ℂ} {μ : ℝ} {w : ArchimedeanGL₃ K 2 → ℂ} (h : IsSphericalWhittakerComplex u₁ u₂ w) (e : u₁ + u₂ = 0) (b : ∀ t, NormMulScaledBesselK (u₁ - u₂) t = NormMulScaledBesselK μ t) :
    IsBesselWhittaker μ w := ⟨h.1, sphericalWhittaker_unipotent_mul h e, fun g hg => by
  have i : IsArchimedeanUnitriangular (1 : ArchimedeanGL₃ K 2) := L1.mem_archimedeanUnipotent_iff.1 (one_mem _)
  simpa [b, Bf_eq_besselTorusFunction, cb, genericUnipotentCharacter, superdiagSum_one₂] using sphericalWhittaker_unipotent_mul_eq_prod_Bf h e i hg⟩
def om2 (h : 1 ≤ N) (μ l : ℝ) (F : LF N) (t : ℂˣ) : ℂ := om h F t * GammaWeightedTransform μ (ex l) (LC t)
theorem ofReal_mul_cpow_of_pos₂ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) : ((a * b : ℝ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le hb.le]
theorem int2 {π : Cusp K (Fin N)} {w W0} (B : Base π w W0) (h2 : 2 ≤ N) {ν c}
    (P : Push ν (p2 (K := K)) w2 (Measure.pi fun _ => ηC.prod ηR) c) {F F' : CP K → LF N} (fc : ∀ v, Continuous (F v))
    (lv : ∀ v, IsAdmissibleOperatorImage π w v (F' v)) {φ : ℝ → ℝ} (φc : Continuous φ) {l : CP K → ℂˣ}
    (e : ∀ v (h : G2), F' v (emb h2 h) = φ (r2 (SymplecticTransfer.eA 2 ℂ ᵥ* h.val)) *
      F v (emb h2 (h * (toGL (sM (l v) (SymplecticTransfer.eA 2 ℂ ᵥ* h.val)))⁻¹))) {μ : ℝ} {w'} (b : IsBesselWhittaker μ w') (s z : ℂ)
    (hz : z = s - ((N : ℂ) - (2 : ℕ)) / 2 - 1 + ((1 - μ) / 2 : ℝ)) :
    ∫ x, ArchimedeanIntegrand h2 (pr F') w' s x ∂ν = c * ∏ v, ((LC (l v) : ℂ) ^ z * MellinIntegral ηC LC (om2 (by omega) μ (LC (l v)) (F v)) z *
      MellinIntegral ηR LR (fun r => φ r.val) (s - ((N : ℂ) - (2 : ℕ)) / 2)) := by
  have h1 : 1 ≤ N := by omega
  generalize hy : s - ((N : ℂ) - (2 : ℕ)) / 2 = y at hz ⊢
  let A : CP K → ℂˣ → ℂ := fun v t => om h1 (F v) (t * (l v)⁻¹) * GammaWeightedTransform μ (ex 1) (LC t) * (LC t : ℂ) ^ z
  let R : ℝ≥0ˣ → ℂ := fun r => (φ r.val : ℂ) * (LR r : ℂ) ^ y
  have mA : ∀ v, Measurable (A v) := fun v => (((continuous_om₂ h1 (fc v)).comp (by fun_prop)).measurable.mul
    (Complex.measurable_ofReal.comp ((measurable_GB (ex_cont 1)).comp continuous_LC.measurable))).mul (continuous_ofReal_cpow_of_pos continuous_LC zero_lt_LC z).measurable
  have mR : Measurable R := ((Complex.continuous_ofReal.comp (φc.comp (by fun_prop))).mul (continuous_ofReal_cpow_of_pos LR_cont LR_pos y)).measurable
  obtain ⟨ψ, p, q⟩ := B.all lv W0 B.adm
  have aN := (continuous_equivariant_comp_archimedeanEmbedding p q h2 ⟨1, by simp [B.one']⟩).2
  have k : ∀ g, ArchimedeanIntegrand h2 (pr F') w' s g = (w2 (p2 g) : ℂ) * ∏ v, A v (p2 g v).1 * R (p2 g v).2 := fun g => by
    obtain ⟨u, g, hu, hg, rfl⟩ := exists_eq_unipotent_mul_nrm g
    rw [show p2 (u * g) = p2 g from funext fun v => Prod.ext (tt_N (hu.2 v) _).1 (tt_N (hu.2 v) _).2, ArchimedeanIntegrand, aN u hu,
      b.2.1 u hu, archimedeanAbsDet_unipotent_mul hu, mul_mul_mul_comm, archimedeanCharacter_true_mul_false, one_mul, b.2.2 g hg, hy, adI_cpow_eq_prod_norm_det_sq_cpow, pr]
    simp only [w2, MonoidHom.coe_mk, OneHom.coe_mk, NNReal.coe_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have r : SymplecticTransfer.eA 2 ℂ ᵥ* (g.2 v).val = (g.2 v).val 1 := funext fun b => LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂ (k := 1) _ b
    have d : ‖(g.2 v).val.det‖ ^ 2 = LC (tt (g.2 v)) * LR (rho (g.2 v)) := by
      rw [tt_rho, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
    have n0 : (LC (tt (g.2 v)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zero_lt_LC _).ne'
    rw [archimedeanEmbedding_snd, e, nrm_div (hg v), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb, r, d, ofReal_mul_cpow_of_pos₂ (zero_lt_LC _) (LR_pos _)]
    simp only [A, R, p2, BesselTorusFunction, hz, Complex.cpow_add _ _ n0, Complex.cpow_sub _ _ n0, Complex.cpow_one]
    rw [show ((‖(tt (g.2 v)).val‖₊ ^ 2 : ℝ≥0) : ℝ) = LC (tt (g.2 v)) from rfl,
      show ((rho (g.2 v)).val : ℝ) = r2 ((g.2 v).val 1) from rfl, om]
    field_simp
  simp only [k]
  rw [(P (fun q => ∏ v, A v (q v).1 * R (q v).2) (Finset.measurable_prod _ fun v _ =>
    ((mA v).comp (measurable_pi_apply v).fst).mul (mR.comp (measurable_pi_apply v).snd))).1,
    integral_fintype_prod_eq_prod fun v (q : Q1) => A v q.1 * R q.2]
  refine congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
  rw [integral_prod_mul, ← integral_mul_left_eq_self (A v) (l v)]
  refine congrArg₂ (· * ·) ?_ rfl
  rw [MellinIntegral, ← integral_const_mul]
  congr 1; funext t
  have : LC (l v * t) = LC (l v) * LC t := by simp [LC, mul_pow]
  simp only [A, om2, this, GB_ex_one_mul, ofReal_mul_cpow_of_pos₂ (zero_lt_LC _) (zero_lt_LC _), mul_inv_cancel_comm]; ring
open C4 in
theorem sum_abs {X : Pl K → Type} {ok : ∀ v, X v → Prop} {Z : ∀ v, X v → ℂ → ℂ} {P : Pl K → ℂ[X]} {E Ψ : ℂ → ℂ}
    {S : Finset (Pl K)} {x0 : ∀ v, X v} (hE : IsInverseEulerProduct P E)
    (a : ∀ v, ∃ (ι : Type) (_ : Fintype ι) (x : ι → X v), (∀ i, ok v (x i)) ∧
      ∀ᶠ s in lR, (∑ i, Z v (x i) s) * (P v).eval (Xs v s) = 1)
    (b : ∀ v ∉ S, ok v (x0 v)) (c : ∀ᶠ s in lR, ∀ v ∉ S, Z v (x0 v) s * (P v).eval (Xs v s) = 1)
    (d : ∀ W : ∀ v, X v, (∀ v, ok v (W v)) → (∀ v ∉ S, W v = x0 v) → ∃ I, Differentiable ℂ I ∧
      ∀ᶠ s in lR, ∀ a, HasProd (fun v => Z v (W v) s) a → I s = Ψ s * a) :
    ∃ I, Differentiable ℂ I ∧ ∀ᶠ s in lR, I s = Ψ s * (E s)⁻¹ := by
  choose ι _ x a1 a2 using a
  obtain ⟨x₁, e1, e2⟩ := hE
  let W : (∀ v : S, ι v) → ∀ v, X v := fun i v => if h : v ∈ S then x v (i ⟨v, h⟩) else x0 v
  choose I d1 d3 using fun i => d (W i) (fun v => by
    simp only [W]; split_ifs with h
    exacts [a1 _ _, b v h]) fun v h => dif_neg h
  refine ⟨fun s => ∑ i, I i s, by fun_prop, ?_⟩
  filter_upwards [eventually_all.2 d3, ev_lR.2 ⟨_, e2⟩, c, (eventually_all_finset S).2 fun v _ => a2 v] with s h1 h2 h3 h4
  have : ∀ i, I i s = Ψ s * ((E s)⁻¹ * ∏ v : S, Z v (x v (i v)) s * (P v).eval (Xs v.1 s)) := fun i => by
    rw [h1 i _ (hp_mod (S := S) (e := fun v => Z v (W i v) s * (P v).eval (Xs v s)) h2.2.2
      (fun v _ => by have := h2.2.1 v; field_simp) fun v hv => by
        simp only [W, dif_neg hv]; exact eq_inv_of_mul_eq_one_left (h3 v hv)), ← Finset.prod_coe_sort]
    simp [W]
  simp only [this, ← Finset.mul_sum]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    fun (v : S) i => Z v (x v i) s * (P v).eval (Xs v.1 s), Finset.prod_eq_one fun v _ => by
      rw [← Finset.sum_mul]; exact h4 v v.2, mul_one]
variable {ρ : Cusp K (Fin (1 + 1 + j))} {w : CP K → LF (1 + 1 + j)} {W0 : ∀ p : Pl K, GLv (Fin (1 + 1 + j)) p → ℂ}
theorem others (S : KirillovOneComplexPlace) (B : Base ρ w W0) (z : ℂ) {v F} (h : IsAdmissibleOperatorImage ρ w v F) : ∃ (W : CP K → LF _) (f : CP K → LF 1) (Ω : Set _),
    W v = F ∧ (∀ u, IsAdmissibleOperatorImage ρ w u (W u)) ∧ Nar z Ω ∧ ∀ u, u ≠ v → Bump Ω (f u) ∧ om (by omega) (W u) = fun t => f u (sc t) := by
  obtain ⟨Ω, a, b⟩ := exists_mem_nhds_one_nar z
  choose W f p q r using fun u => B.exists_kirillov_bump_of_oneComplexPlace S u a
  refine ⟨update W v F, f, Ω, by simp, fun u => ?_, b, fun u hu => ⟨q u, funext fun t => by simp [hu, om, r]⟩⟩
  by_cases e : u = v
  · subst e; simpa using h
  · simpa [e] using p u
theorem eventually_mellinIntegrable_om (hI : GlobalIntegralEntire) (hE : Euler) (hU : CuspidalUnfolding) (S : KirillovOneComplexPlace) (B : Base ρ w W0) {χ : Cusp K (Fin 1)} (D : C4.Dat ρ χ)
    (f1 : SmoothWhittakerFactorisation false χ 1) {v F} (h : IsAdmissibleOperatorImage ρ w v F) : ∀ᶠ s in lR, MellinIntegrable ηC LC (om (by omega) F) s := by
  have l : 1 < 1 + 1 + j := by omega
  obtain ⟨W, f, Ω, rfl, a, -, b⟩ := others S B 0 h
  obtain ⟨ν, hν, c, -, P⟩ := ms1 (K := K) (Measure.pi fun _ => ηC)
  obtain ⟨c', -, g⟩ := global_integral_eq_arch_mul_euler hI hE one_pos l D.g hν
  obtain ⟨Q, Qd, ε, J⟩ := C4.exJ D (by omega) one_pos
  have : ∀ p, ∃ x : C4.LocalWhittakerPair _ 1 p, C4.okJ ρ χ p x ∧ ∀ s, PsiJ (psi p) 0 x.1 x.2 s = 1 := fun p => by
    obtain ⟨W', a, b⟩ := (D.g' p).inv.one
    obtain ⟨W, c, d⟩ := exists_whittaker_integral_one_of_lt (j := 0) (D.g p) (D.g' p).inv l (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont p) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne p) a b
    exact ⟨(W, W'), ⟨c, a⟩, fun s => (d.zt _ s).2⟩
  choose x x1 x2 using this
  let Y : ∀ p : Pl K, C4.LocalWhittakerPair (1 + 1 + j) 1 p := fun p => if p ∈ D.S then x p else (D.W p, D.W' p)
  have o : ∀ p, C4.okJ ρ χ p (Y p) := fun p => by
    simp only [Y]; split_ifs with h; exacts [x1 p, ⟨(D.w p h).1, (D.w' p h).1⟩]
  obtain ⟨φ', A⟩ := aut_of (m := 1 + 1 + j) hU one_pos (fun p => (D.g' p).inv) f1
    (D.adm' (W := fun p => (Y p).2) (fun p => (o p).2) fun p hp => by simp [Y, hp])
  obtain ⟨I, -, k⟩ := g _ 1 (B.all a) continuous_const (fun u hu g => by
    rw [show u = 1 from Prod.ext (Subsingleton.elim _ _) (funext fun v => unitriangular_fin_one_eq_one (hu.2 v))]; simp [cb, genericUnipotentCharacter, superdiagSum_one₂]) _ _ _
    (D.adm (W := fun p => (Y p).1) (fun p => (o p).1) fun p hp => by simp [Y, hp]) A
  filter_upwards [(lR_add ((((1 + 1 + j : ℕ) : ℂ) - (1 : ℕ)) / 2)).eventually (k.and (D.valJ (by omega) one_pos J l))] with s z
  have := (int1 P (fun u => continuous_om₂ l.le (B.cont (a u))) _ (af1 l.le W _)).2 (z.1.2 fun p => by
    by_cases hp : p ∈ D.S
    · simp [Y, hp, x2]
    · simp only [Y, if_neg hp]; exact left_ne_zero_of_mul_eq_one (z.2 p hp).1) v fun u hu e => by
      simpa [(b u hu).2, sc, (b u hu).1.2.1] using congrFun e 1
  rwa [add_sub_cancel_right] at this
theorem claimA (hI : GlobalIntegralEntire) (hE : Euler) (hU : CuspidalUnfolding) (S : KirillovOneComplexPlace) (St : WhittakerColumnStepAtComplexPlace) (B : Base ρ w W0) {π : Cusp K (Fin 2)}
    (D : C4.Dat ρ π) (l2 : 2 < 1 + 1 + j) {μ : ℝ} (hμ : 0 < μ) {w'} (b : IsBesselWhittaker μ w') (f2 : SmoothWhittakerFactorisation false π w') {P Pd ε}
    (J : IsLocalFactorData ρ π P Pd ε) {f : ℂ → ℂ} (df : Differentiable ℂ f) (lf : LfK P 1 f) {x : ℂ}
    (f0 : f (x + ((((1 + 1 + j : ℕ) : ℂ) - (2 : ℕ)) / 2 + 1 - ((1 - μ) / 2 : ℝ))) ≠ 0) {v F} (h : IsAdmissibleOperatorImage ρ w v F)
    (i : ∀ᶠ s in lR, MellinIntegrable ηC LC (om (by omega) F) s) : Hol x (MellinIntegral ηC LC (om (by omega) F)) := by
  refine hol_mellin_of_hol_mellin_mul_besselKernel continuous_LC zero_lt_LC (continuous_om₂ _ (B.cont h)).measurable i hμ fun κ κ0 => ?_
  generalize he : (((1 + 1 + j : ℕ) : ℂ) - (2 : ℕ)) / 2 = e at f0
  generalize ha : e + 1 - ((1 - μ) / 2 : ℝ) = a at f0
  obtain ⟨W, g, Ω, rfl, p, q, r⟩ := others S B x h
  obtain ⟨φ, a1, a2, a3, a4, a5, a6⟩ := ex_phi (x + a - e)
  let l : CP K → ℂˣ := update 1 v (Units.mk0 (√κ : ℝ) (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 κ0).ne'))
  choose F' p' q' using fun u => B.step St (p u) l2 a1 a2 (contDiff_sM (l u)) fun y hy => by
    rw [det_auxMatrix]; exact mul_ne_zero (l u).ne_zero (Complex.ofReal_ne_zero.2 (a3 y hy))
  obtain ⟨ν, hν, c, c0, Q⟩ := ms2 (K := K) (Measure.pi fun _ => ηC.prod ηR)
  obtain ⟨c', c0', k⟩ := global_integral_eq_arch_mul_euler hI hE two_pos l2 D.g hν
  obtain ⟨E, hE⟩ := (D.ep (by omega) two_pos J).1
  obtain ⟨I, dI, eI⟩ := sum_abs (ok := C4.okJ ρ π) (Z := fun v x => PsiJ (psi v) 0 x.1 x.2) (S := D.S)
    (x0 := fun v => (D.W v, D.W' v)) (Ψ := fun s => c' * ∫ x, ArchimedeanIntegrand l2.le (pr F') w' s x ∂ν) hE (fun v => by
      obtain ⟨ι, _, W, W', a, b⟩ := sum_zetaIntegral_lFactor_of_lt (D.g v) l2 (C4.le_lt l2 (J v))
      exact ⟨ι, inferInstance, fun i => (W i, W' i), a, b.mono fun s h => h.1⟩) (fun v hv => ⟨(D.w v hv).1, (D.w' v hv).1⟩)
    ((D.valJ (by omega) two_pos J l2).mono fun s h v hv => (h v hv).1) fun X o z => by
      obtain ⟨φ', A⟩ := aut_of (m := 1 + 1 + j) hU two_pos (fun p => (D.g' p).inv) f2
        (D.adm' (fun v => (o v).2) fun v hv => congrArg Prod.snd (z v hv))
      obtain ⟨I, d, y⟩ := k _ _ (B.all p') b.1 b.2.1 _ _ _ (D.adm (fun v => (o v).1) fun v hv => congrArg Prod.fst (z v hv)) A
      exact ⟨I, d, y.mono fun s h => h.1⟩
  have lv : LC (l v) = κ := by simp [l, LC, abs_of_nonneg, Real.sq_sqrt κ0.le]
  have lu : ∀ u, u ≠ v → LC (l u) = 1 := fun u hu => by simp [l, LC, hu]
  have bm := fun u hu => differentiable_mellin_mul_and_ne_zero q (r u hu).1 (g := fun t => GammaWeightedTransform μ (ex 1) (LC t))
    ((measurable_GB (ex_cont 1)).comp continuous_LC.measurable) (C := GammaWeightedTransform μ 1 0 * 1) fun t =>
      have bd : ∀ τ, 0 ≤ τ → |ex 1 τ| ≤ 1 := fun τ t => by
        rw [ex, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by linarith)
      ⟨GB_pos_of_pos hμ (ex_cont 1) bd (fun _ => Real.exp_pos _) (zero_lt_LC t).le, (le_abs_self _).trans (abs_GB_le hμ bd (zero_lt_LC t).le)⟩
  let T : CP K → ℂ → ℂ := fun u => MellinIntegral ηC LC fun t => g u (sc t) * GammaWeightedTransform μ (ex 1) (LC t)
  let m : ℂ → ℂ := fun s => MellinIntegral ηR LR (fun r => φ r.val) (s + a - e)
  have dm : Differentiable ℂ m := a5.comp (by fun_prop)
  have κ1 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 κ0.ne'
  refine hol_div (p := fun s => I (s + a)) (q := fun s => c' * c * ((κ : ℂ) ^ s * m s) *
    (∏ u ∈ Finset.univ.erase v, T u s * m s) * f (s + a)) (dI.comp (by fun_prop))
    ((((differentiable_id.const_cpow (.inl κ1)).mul dm).const_mul _).mul (Differentiable.fun_finsetProd fun u hu =>
      (bm u (Finset.ne_of_mem_erase hu)).1.mul dm) |>.mul (df.comp (by fun_prop)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast (mul_pos c0' c0).ne') (mul_ne_zero (by simp [κ1]) a6))
      (Finset.prod_ne_zero_iff.2 fun u hu => mul_ne_zero (bm u (Finset.ne_of_mem_erase hu)).2 a6)) f0) ?_
  filter_upwards [(lR_add a).eventually (eI.and (C4.eventually_eq_of_isFinitePart hE lf))] with s z
  have e3 : ∏ u ∈ Finset.univ.erase v, ((LC (l u) : ℂ) ^ s * MellinIntegral ηC LC (om2 (N := 1 + 1 + j) (by omega) μ (LC (l u)) (W u)) s *
      MellinIntegral ηR LR (fun r => φ r.val) (s + a - e)) = ∏ u ∈ Finset.univ.erase v, T u s * m s := Finset.prod_congr rfl fun u hu => by
    have := Finset.ne_of_mem_erase hu
    simp only [lu u this, T, m, MellinIntegral, om2, (r u this).2]; simp
  rw [z.1, z.2, int2 B l2.le Q (fun u => B.cont (p u)) p' a4 q' b (s + a) s (by rw [he, ← ha]; ring), he,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), lv, e3]
  simp only [Pi.one_apply, one_mul, m]
  change MellinIntegral ηC LC (om2 _ μ κ (W v)) s * _ = _
  ring
end RankinSelbergTheory.ArchimedeanUnfolding₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open scoped Classical ComplexConjugate ComplexOrder ENNReal NNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open Polynomial C4
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem gam_rel {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} {Ψ Ψd a₁ b₁ : ℂ → ℂ} {σ P Pd} {ε : Pl K → ℂ → ℂ}
    (h : Pack Ψ Ψd σ P Pd fun s => ∏ᶠ v, ε v s) (d : Differentiable ℂ Ψd) (d0 : Ψd ≠ 0) (s0 : σ ≠ 0) (G : GammaFactorFunctionalEquation π π' a₁ b₁)
    (J : IsLocalFactorData π π' P Pd ε) : ∃ a : ℂ → ℂ, Differentiable ℂ a ∧ a ≠ 0 ∧
      ∀ᶠ s in lR, a s * a₁ s * Ψ s = σ * Ψd (1 - s) * (a s * b₁ s) := by
  obtain ⟨a, b, da, db, a0, -, r⟩ := pack_ab h d d0 s0
  obtain ⟨f, g, Q, df, dg, dQ, Q0, lf, lg, e⟩ := pack_gam h d d0 da db r
  obtain ⟨da₁, db₁, -, -, G⟩ := G
  obtain ⟨f₁, g₁, Q₁, df₁, dg₁, dQ₁, Q1, lf₁, lg₁, e₁⟩ := G P Pd ε J
  obtain ⟨-, -, -, -, -, -, E, Ed, -, -, c1, c2, -⟩ := h
  have u1 := ext_lR (df.mul dQ₁) (df₁.mul dQ) (((eventually_eq_of_isFinitePart c1 lf).and (eventually_eq_of_isFinitePart c1 lf₁)).mono fun s z => by
    simp only [Pi.mul_apply, z.1, z.2]; ring)
  have u2 := ext_lR (dg.mul (refl_d dQ₁)) (dg₁.mul (refl_d dQ)) (((eventually_eq_of_isFinitePart c2 lg).and (eventually_eq_of_isFinitePart c2 lg₁)).mono fun s z => by
    simp only [Pi.mul_apply, z.1, z.2]; ring)
  have f0 : f₁ ≠ 0 := ne_of_fr (((fr_ne dQ₁ Q1).and_eventually ((eventually_eq_of_isFinitePart c1 lf₁).and c1.ne)).mono fun s z => by
    rw [z.2.1]; exact mul_ne_zero z.1 (inv_ne_zero z.2.2))
  have k : (fun s => a₁ s * b s - a s * b₁ s) = 0 := by_contra fun z =>
    mul_ne (by fun_prop) (df₁.mul dQ) z (mul_ne df₁ dQ f0 Q0) (funext fun s => by
      have p := congrFun u1 s
      have q := congrFun u2 (1 - s)
      simp only [Pi.mul_apply, sub_sub_cancel, Pi.zero_apply] at p q ⊢
      linear_combination (-a₁ s * b s) * p + a₁ s * Q₁ s * e s + a₁ s * a s * (∏ᶠ v, ε v s) * q - a s * Q s * e₁ s)
  exact ⟨a, da, a0, r.mono fun s z => by
    have := congrFun k s
    simp only [Pi.zero_apply] at this
    linear_combination (-a₁ s) * z + σ * Ψd (1 - s) * this⟩
theorem theta_cpt [IsTotallyComplex K] {j} {Θ : CP K → (Fin j → Fin 1 → ℂ) → ℝ} (h : ∀ v, HasCompactSupport (Θ v)) :
    HasCompactSupport fun x : Fin j → Fin 1 → ArchimedeanCompletionProduct K => ∏ v, Θ v fun a b => (x a b).2 v := by
  obtain ⟨R, hR⟩ := (isCompact_iUnion fun v => (h v).isCompact).isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall 0 |R|) fun x hx => by_contra fun z => hx ?_
  refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun a =>
    (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun b => max_le (by
      rw [Subsingleton.elim (x a b).1 0, norm_zero]; exact abs_nonneg R) ((pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun v => ?_))
  have := mem_closedBall_zero_iff.1 (hR (mem_iUnion.2 ⟨v, subset_tsupport _
    (Finset.prod_ne_zero_iff.1 z v (Finset.mem_univ v))⟩))
  exact (((norm_le_pi_norm (fun b => (x a b).2 v) b).trans (norm_le_pi_norm (fun a b => (x a b).2 v) a)).trans this).trans (le_abs_self R)
theorem claimB [IsTotallyComplex K] {j} (hI : GlobalIntegralEntire) (hE : Euler) (hU : CuspidalUnfolding) (hX : RootExchange₃) (En : ConjugateRankinSelbergEntire) (F : FacEx) (S : KirillovOneComplexPlace)
    {ρ : Cusp K (Fin (1 + 1 + j))} {w W0} (B : Base ρ w W0) {χ : Cusp K (Fin 1)} (D : Dat ρ χ) (u : ρ.Unitary) (u' : χ.Unitary)
    (f1 : SmoothWhittakerFactorisation false χ 1) {a₁ b₁} (G : GammaFactorFunctionalEquation ρ χ a₁ b₁) {x : ℂ}
    (H : ∀ v F, IsAdmissibleOperatorImage ρ w v F → Hol (x + -((((1 + 1 + j : ℕ) : ℂ) - (1 : ℕ)) / 2)) (MellinIntegral ηC LC (om (by omega) F))) :
    ¬ 0 < meromorphicOrderAt (a₁ / b₁) x := by
  have l : 1 < 1 + 1 + j := by omega
  obtain ⟨Ω, o1, o2⟩ := exists_mem_nhds_one_nar (1 - x - (((1 + 1 + j : ℕ) : ℂ) - (1 : ℕ)) / 2)
  choose W g Θ p q t1 t2 t3 t4 r using fun v => B.exists_dual_kirillov_local_vector S v o1
  obtain ⟨ν, hν, c, c0, P⟩ := ms1 (K := K) (Measure.pi fun _ => ηC)
  have u1 : ∀ u : ArchimedeanGL₃ K 1, IsArchimedeanUnitriangular u → u = 1 := fun u hu => Prod.ext (Subsingleton.elim _ _) (funext fun v => unitriangular_fin_one_eq_one (hu.2 v))
  obtain ⟨c₁, c₂, -, c2, k⟩ := dual_global_integral_unfolding hI hX hE one_pos D.g hν (B.all p) (w' := 1) continuous_const
    (fun u hu g => by simp [u1 u hu, cb, genericUnipotentCharacter, superdiagSum_one₂]) one_ne_zero (f := pr g)
    (Θ := fun x => ∏ v, Θ v fun a b => (x a b).2 v)
    (continuous_finsetProd _ fun v _ => (q v).1.comp ((continuous_apply v).comp continuous_snd))
    (by simp [pr, (q _).2.1]) (fun u hu g => by simp [u1 u hu, cb, genericUnipotentCharacter, superdiagSum_one₂])
    (continuous_finsetProd _ fun v _ => (t1 v).comp (by fun_prop)) (theta_cpt t2)
    (fun x => Finset.prod_nonneg fun v _ => t3 v _) (Finset.prod_eq_one fun v _ => t4 v) fun h y => by
      simp only [pr, tI_snd_apply, Prod.snd_mul, Pi.mul_apply, ratG_wm_complex_component l.le, archimedeanBlockElement_snd_apply l.le, r, Finset.prod_mul_distrib,
        Complex.ofReal_prod]
  obtain ⟨Q, Qd, ε, J⟩ := exJ D (by omega) one_pos
  have pk := pack_lt En D one_pos l u u' J fun W W' a b =>
    let ⟨_, A⟩ := aut_of (m := 1 + 1 + j) hU one_pos (fun p => (D.g' p).inv) f1 b; k W _ W' a A
  generalize he : (((1 + 1 + j : ℕ) : ℂ) - (1 : ℕ)) / 2 = e at H o2 pk
  have bm := fun v => differentiable_mellin_mul_and_ne_zero o2 (q v) (g := fun _ => 1) measurable_const (C := 1) fun _ => ⟨one_pos, le_rfl⟩
  simp only [Complex.ofReal_one, mul_one] at bm
  rw [show (fun s => c₂ * ∫ x, pr g x * (1 : ArchimedeanGL₃ K 1 → ℂ) (tI x) * ((adI x : ℝ) : ℂ) ^ (s - e) ∂ν) =
      fun s => c₂ * (c * ∏ v, MellinIntegral ηC LC (fun t => g v (sc t)) (s - e)) from funext fun s => by
    rw [(int1 P (fun v => (q v).1.comp sc_cont) (s - e) fun x => by simp [pr, p1, sc_det]).1]; rfl] at pk
  have dd : Differentiable ℂ fun s => c₂ * (c * ∏ v, MellinIntegral ηC LC (fun t => g v (sc t)) (s - e)) :=
    ((Differentiable.fun_finsetProd fun v _ => (bm v).1.comp (by fun_prop)).const_mul _).const_mul _
  have d0 : c₂ * (c * ∏ v, MellinIntegral ηC LC (fun t => g v (sc t)) (1 - x - e)) ≠ 0 :=
    mul_ne_zero c2 (mul_ne_zero (by exact_mod_cast c0.ne') (Finset.prod_ne_zero_iff.2 fun v _ => (bm v).2))
  obtain ⟨-, i', w', -, w1, -, hw⟩ := F K 1 χ false one_pos u'
  have sg := D.sgn w1 (hw χ u' i') (1 + 1 + j - 1)
  have s0 : ∏ᶠ v, centralCharacterNegOne (χ.loc v) ^ (1 + 1 + j - 1) ≠ 0 := sg.1 ▸ pow_ne_zero _ (inv_ne_zero sg.2)
  obtain ⟨a, da, a0, z⟩ := gam_rel pk dd (fun z => d0 (congrFun z (1 - x))) s0 G J
  have hol : Hol x fun s => c₁ * ∫ y, ArchimedeanIntegrand l.le (pr W) 1 s y ∂ν :=
    ((hol_const c₁).mul ((hol_const c).mul (Hol.prod (S := Finset.univ) fun v _ => (H v _ (p v)).shift _))).congr
      (.of_forall fun s => by rw [(int1 P (fun v => continuous_om₂ l.le (B.cont (p v))) _ (af1 l.le W s)).1, he]; rfl)
  have := hol_end hol (da.mul G.1) (da.mul G.2.1) ((refl_d dd).const_mul _) (mul_ne da G.2.1 a0 G.2.2.2.1)
    (mul_ne_zero s0 d0) z
  rwa [meromorphicOrderAt_congr (f₁ := a * a₁ / (a * b₁)) (f₂ := a₁ / b₁) ((ev_ne da a0 x).mono fun s z => mul_div_mul_left _ _ z)] at this
theorem pole (hI : GlobalIntegralEntire) (hE : Euler) (hU : CuspidalUnfolding) (hX : RootExchange₃) (En : ConjugateRankinSelbergEntire) (F : FacEx) (Cr : CrudeSatakeBound) (FP : FactorizableArchWhittaker₂) (S : KirillovOneComplexPlace)
    (St : WhittakerColumnStepAtComplexPlace) (BF : MaassFixedVectorBesselFactorisation) : Pole' := by
  intro k _ _ n ρ π χ e ν x a₁ b₁ P Pd ε f hn u u₂ u₁ M ν0 ν1 sg G o _ _ J df lf
  obtain ⟨j, rfl⟩ : ∃ j, n = 1 + 1 + j := ⟨n - 2, by omega⟩
  by_contra f0
  obtain ⟨w, W0, B⟩ := ex_base F FP (by omega) u
  obtain ⟨D₁⟩ := exDat F Cr (by omega) one_pos u u₁
  obtain ⟨D₂⟩ := exDat F Cr (by omega) two_pos u u₂
  have f1 := fac_one F u₁ sg
  obtain ⟨w', b, f2⟩ : ∃ w', IsBesselWhittaker (2 * ν) w' ∧ Fac false π w' := by
    rcases M with M | M
    · obtain ⟨w', a, b⟩ := BF k π e _ _ u₂ M (by simp; rw [abs_lt]; constructor <;> linarith)
      exact ⟨w', isBesselWhittaker_of_isSphericalWhittakerComplex a (by simp) fun t => by congr 1; push_cast; ring, b⟩
    · obtain ⟨w', a, b⟩ := BF k π e _ _ u₂ M (by simp; rw [abs_lt]; constructor <;> linarith)
      exact ⟨w', isBesselWhittaker_of_isSphericalWhittakerComplex a (by simp) fun t => by
        rw [NormMulScaledBesselK, NormMulScaledBesselK, ← RankinSelbergArchimedeanGL2.KB_neg_index]; congr 2; push_cast; ring, b⟩
  refine claimB hI hE hU hX En F S B D₁ u u₁ f1 (gam_iff.1 G) (fun v F h => claimA hI hE hU S St B D₂ (by omega)
    (by positivity) b (smoothWhittakerFactorisation_of_fac f2) (areFiniteLocalFactors_iff_isLocalFactorData.1 J) df lf (fun z => f0 ?_) h (eventually_mellinIntegrable_om hI hE hU S B D₁ f1 h)) o
  rw [← z]; congr 1; push_cast; ring
end RankinSelbergTheory.ArchimedeanUnfolding₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleEstimates
open scoped Classical ComplexConjugate ComplexOrder ENNReal NNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct ArchimedeanUnfolding₂
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR emb Xs)
open Function (update)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {j : ℕ}
variable {ρ : Cusp K (Fin (1 + 1 + j))} {w : CP K → LF (1 + 1 + j)} {W0 : ∀ p : Pl K, GLv (Fin (1 + 1 + j)) p → ℂ}
def ee (j : ℕ) : ℂ := (((1 + 1 + j : ℕ) : ℂ) - (1 : ℕ)) / 2
theorem setup (hE : Euler) (hU : CuspidalUnfolding) (S : KirillovOneComplexPlace) (B : Base ρ w W0) {χ : Cusp K (Fin 1)} (D : C4.Dat ρ χ)
    (f1 : SmoothWhittakerFactorisation false χ 1) (l : 1 < 1 + 1 + j) (v : CP K) (y : ℂ) {F} (h : IsAdmissibleOperatorImage ρ w v F) :
    ∃ (μ : Measure (G K 1)) (Df : Set (G K 1)) (φ' : G K 1 → ℂ) (Wf : ∀ p : Pl K, GLv (Fin (1 + 1 + j)) p → ℂ)
      (W : CP K → LF (1 + 1 + j)) (Ξ : ℂ → ℂ),
      μ.IsHaarMeasure ∧ IsRationalFundamentalDomain 1 μ Df ∧ Au φ' ∧ (∃ r B, HasModerateGrowth₃ r B φ') ∧ Adm true ρ Wf ∧ (∀ u, IsAdmissibleOperatorImage ρ w u (W u)) ∧ W v = F ∧
      (∀ G' : ℂ → ℂ, Differentiable ℂ G' → G' ≠ 0 → ∃ᶠ s in lR, G' s * Ξ s ≠ 0) ∧
      ∀ F' φ, Continuous F' → IsSmoothBoundedCuspidal φ → PartialWhittakerCoefficient (χb K true) 1 φ = pW (pr (update W v F')) Wf →
        ∀ᶠ s in lR, GlobalRankinSelbergIntegral₂ l.le (χb K true) μ Df φ φ' (s + ee j) = MellinIntegral ηC LC (om l.le F') s * Ξ s := by
  obtain ⟨W, f, Ω, rfl, a, b, r⟩ := others S B y h
  obtain ⟨ν, hν, c, c0, P⟩ := ms1 (K := K) (Measure.pi fun _ => ηC)
  obtain ⟨c', μ, Df, c'0, hμ, hD, g⟩ := global_integral_eq_arch_mul_hasProd hE one_pos l D.g hν
  obtain ⟨Q, Qd, ε, J⟩ := C4.exJ D (by omega) one_pos
  have : ∀ p, ∃ x : C4.LocalWhittakerPair _ 1 p, C4.okJ ρ χ p x ∧ ∀ s, PsiJ (psi p) 0 x.1 x.2 s = 1 := fun p => by
    obtain ⟨W', a, b⟩ := (D.g' p).inv.one
    obtain ⟨W, c, d⟩ := exists_whittaker_integral_one_of_lt (j := 0) (D.g p) (D.g' p).inv l (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont p) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne p) a b
    exact ⟨(W, W'), ⟨c, a⟩, fun s => (d.zt _ s).2⟩
  choose x x1 x2 using this
  let Y : ∀ p : Pl K, C4.LocalWhittakerPair (1 + 1 + j) 1 p := fun p => if p ∈ D.S then x p else (D.W p, D.W' p)
  have o : ∀ p, C4.okJ ρ χ p (Y p) := fun p => by
    simp only [Y]; split_ifs with h; exacts [x1 p, ⟨(D.w p h).1, (D.w' p h).1⟩]
  obtain ⟨φ', A⟩ := aut_of (m := 1 + 1 + j) hU one_pos (fun p => (D.g' p).inv) f1
    (D.adm' (W := fun p => (Y p).2) (fun p => (o p).2) fun p hp => by simp [Y, hp])
  have adm : Adm true ρ fun p => (Y p).1 := D.adm (W := fun p => (Y p).1) (fun p => (o p).1) fun p hp => by simp [Y, hp]
  obtain ⟨E, x₁, -, e2⟩ := (D.ep (by omega) one_pos J).1
  let a₀ : ℂ → ℂ := fun s => (E s)⁻¹ * ∏ p ∈ D.S, (Q p).eval (Xs p s)
  have hprod : ∀ᶠ s in lR, a₀ s ≠ 0 ∧ HasProd (fun p => PsiJ (psi p) 0 (Y p).1 (Y p).2 s) (a₀ s) := by
    filter_upwards [ev_lR.2 ⟨x₁, e2⟩, D.valJ (by omega) one_pos J l] with s h2 h3
    refine ⟨mul_ne_zero (inv_ne_zero h2.1) (Finset.prod_ne_zero_iff.2 fun p _ => h2.2.1 p),
      C4.hp_mod h2.2.2 (fun p hp => ?_) fun p hp => ?_⟩
    · have := h2.2.1 p
      simp only [Y, if_pos hp, x2]
      field_simp
    · simp only [Y, if_neg hp]
      exact eq_inv_of_mul_eq_one_left (h3 p hp).1
  let T : ℂ → ℂ := fun s => ∏ u ∈ Finset.univ.erase v, MellinIntegral ηC LC (om l.le (W u)) s
  have bm := fun u hu => differentiable_mellin_mul_and_ne_zero b (r u hu).1 (g := fun _ => 1) measurable_const (C := 1) fun _ => ⟨one_pos, le_rfl⟩
  simp only [Complex.ofReal_one, mul_one] at bm
  have dT : Differentiable ℂ T := Differentiable.fun_finsetProd fun u hu => by
    rw [(r u (Finset.ne_of_mem_erase hu)).2]; exact (bm u (Finset.ne_of_mem_erase hu)).1
  have T0 : T ≠ 0 := fun e => by
    have := congrFun e y
    obtain ⟨u, hu, z⟩ := Finset.prod_eq_zero_iff.1 this
    rw [(r u (Finset.ne_of_mem_erase hu)).2] at z
    exact (bm u (Finset.ne_of_mem_erase hu)).2 z
  refine ⟨μ, Df, φ', fun p => (Y p).1, W, fun s => c' * (c * T s) * a₀ (s + ee j), hμ, hD, A.au, A.mg, adm, a, rfl,
    fun G' dG G0 => ?_, fun F' φ cF hφ e => ?_⟩
  · refine (((C4.fr_ne (dG.mul dT) (C4.mul_ne dG dT G0 T0)).and_eventually
      ((lR_add (ee j)).eventually hprod)).mono fun s z => ?_)
    have h1 : G' s * T s ≠ 0 := z.1
    have h2 := z.2.1
    have h3 : (c' : ℂ) ≠ 0 := by exact_mod_cast c'0.ne'
    have h4 : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
    have : G' s * (c' * (c * T s) * a₀ (s + ee j)) = c' * c * (G' s * T s) * a₀ (s + ee j) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h4) h1) h2
  · have cu : ∀ u, Continuous (update W v F' u) := fun u => by
      by_cases e : u = v
      · subst e; simpa using cF
      · simpa [e] using B.cont (a u)
    have k := g (pr (update W v F')) 1 φ hφ continuous_const (fun u hu g => by
      rw [show u = 1 from Prod.ext (Subsingleton.elim _ _) (funext fun v => unitriangular_fin_one_eq_one (hu.2 v))]; simp [cb, genericUnipotentCharacter, superdiagSum_one₂])
      _ _ _ adm A e
    filter_upwards [(lR_add (ee j)).eventually (k.and hprod)] with s z
    rw [z.1 _ z.2.2, (int1 P (fun u => continuous_om₂ l.le (cu u)) _ (af1 l.le (update W v F') _)).1,
      show s + ee j - (((1 + 1 + j : ℕ) : ℂ) - (1 : ℕ)) / 2 = s from add_sub_cancel_right _ _,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    have e3 : ∏ u ∈ Finset.univ.erase v, MellinIntegral ηC LC (om l.le (update W v F' u)) s = T s :=
      Finset.prod_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
    rw [e3, Function.update_self]
    ring
end RankinSelbergTheory.PoleAnalysis.PoleEstimates
end
end

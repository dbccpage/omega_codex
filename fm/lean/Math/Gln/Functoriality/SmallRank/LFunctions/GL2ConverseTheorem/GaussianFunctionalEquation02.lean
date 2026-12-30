import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.MellinTransforms
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.FourierUniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.CongruenceSubgroupGenerators
section
open MeasureTheory Filter Topology Complex Set NumberField Matrix Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.GL2ConverseAnalysis
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.Cp RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR)
open AutomorphicRepresentationsGL.Loc (cp)
variable {k : Fld} [NumberField k]
theorem Side.side_almost_everywhere_condition {S ψ W} {χ : Hecke k} {P e E} (D : Side S ψ W χ P e E) (m) : AeS (HS S m W) := by
  obtain ⟨b, -, h⟩ := D.cs
  filter_upwards [h, S.eventually_cofinite_notMem] with v ⟨α, c, _⟩ n
  exact ⟨by simp [HS, n, cs_one c], fun k hk g => by simp only [HS, if_neg n, map_mul, cs_K c (emb_K _ hk)]⟩
theorem Side.cont {S ψ W} {χ : Hecke k} {P e E} (D : Side S ψ W χ P e E) (m v) : Continuous (HS S m W v) := by
  unfold HS; split_ifs with h
  · exact ind_cont _
  · exact (D.cv v h).1.comp (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_cont _)
theorem co_cont (ω : Hecke k) (w) : Continuous (ω.co w) :=
  ω.cont.comp (f := fun y : ℂˣ => ((1, Pi.mulSingle (M := fun _ => ℂˣ) w y), 1)) ((Continuous.prodMk continuous_const
    (continuous_pi fun w' => by
      by_cases e : w' = w
      · subst e; simpa using continuous_id'
      · simpa [e] using continuous_const)).prodMk continuous_const)
def PolyBoundedInVerticalStrips (α : ℝ) (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f {s | α < s.re} ∧
  ∀ a b : ℝ, α < a → ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * (1 + |s.im|) ^ N
theorem PolyBoundedInVerticalStrips.mul {α f g} (h : PolyBoundedInVerticalStrips α f) (h' : PolyBoundedInVerticalStrips α g) : PolyBoundedInVerticalStrips α fun s => f s * g s := ⟨h.1.mul h'.1, fun a b p => by
  obtain ⟨C, N, x⟩ := h.2 a b p
  obtain ⟨C', N', y⟩ := h'.2 a b p
  exact ⟨C * C', N + N', fun s u v => by
    rw [norm_mul, pow_add, mul_mul_mul_comm]; exact mul_le_mul (x s u v) (y s u v) (norm_nonneg _) ((norm_nonneg _).trans (x s u v))⟩⟩
theorem PolyBoundedInVerticalStrips.of {α f} (d : Differentiable ℂ f) (p : Poly f) : PolyBoundedInVerticalStrips α f := ⟨d.differentiableOn, fun a b _ => p a b⟩
theorem PolyBoundedInVerticalStrips.const (α) (c : ℂ) : PolyBoundedInVerticalStrips α fun _ => c := ⟨differentiableOn_const _, fun _ _ _ => ⟨‖c‖, 0, by simp⟩⟩
theorem PolyBoundedInVerticalStrips.prod {α} {I : Type} (T : Finset I) {f : I → ℂ → ℂ} (h : ∀ i ∈ T, PolyBoundedInVerticalStrips α (f i)) : PolyBoundedInVerticalStrips α fun s => ∏ i ∈ T, f i s := by
  induction T using Finset.induction_on with
  | empty => simpa using PolyBoundedInVerticalStrips.const α 1
  | insert i T n ih =>
    simp only [Finset.prod_insert n]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j m => h j (Finset.mem_insert_of_mem m))
theorem polyBoundedInVerticalStrips_monomial_zpow (α) (v : AutomorphicTensorProduct.Pl k) (c : ℂ) (m : ℤ) : PolyBoundedInVerticalStrips α fun s => (c * (SymplecticTransfer.qv v : ℂ) ^ (-(s - 1 / 2))) ^ m := by
  have e : ∀ s : ℂ, (c * (SymplecticTransfer.qv v : ℂ) ^ (-(s - 1 / 2))) ^ m = c ^ m * (SymplecticTransfer.qv v : ℂ) ^ (m * -(s - 1 / 2)) := fun s => by
    rw [mul_zpow, cpow_int_mul]
  simp only [e]
  refine (PolyBoundedInVerticalStrips.const α _).mul ⟨(Differentiable.const_cpow (by fun_prop) (.inl LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0)).differentiableOn, fun a b _ =>
    ⟨SymplecticTransfer.qv v ^ (|(m : ℝ)| * (|a| + |b| + 1)), 0, fun s x y => ?_⟩⟩
  rw [norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v), pow_zero, mul_one]
  refine Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ v).le ((le_abs_self _).trans ?_)
  have : ((m : ℂ) * -(s - 1 / 2)).re = m * -(s.re - 1 / 2) := by simp
  rw [this, abs_mul]; gcongr
  rw [abs_le]; constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b, abs_nonneg a, abs_nonneg b]
theorem zeta_integral_one_side {S ψ W} {χ : Hecke k} {P e E} (D : Side S ψ W χ P e E) (m) {α : ℝ} {F : RP k → ℝ → ℂ} {F' : CP k → ℂ → ℂ}
    (f : ∀ w, IsKirillovFunction α (F w)) (f' : ∀ w, IsKirillovFunction α (F' w)) {μ : RP k → ℝ → ℂ} {μ' : CP k → ℂ → ℂ}
    (h : ∀ w x, (χ.re w x : ℂ) = μ w x) (h' : ∀ w x, (χ.co w x : ℂ) = μ' w x) {η : Measure (G k 1)} {ν c} (C : IsEulerConstant η univ ν c)
    (N : ∀ (F : RP k → ℝ → ℂ) (F' : CP k → ℂ → ℂ), (∀ w, Integrable fun x => F w x * (‖x‖ ^ (-dk ℝ) : ℝ)) →
      (∀ w, Integrable fun x => F' w x * (‖x‖ ^ (-dk ℂ) : ℝ)) →
      Integrable (fun g : ArchimedeanGL₃ k 1 => (∏ w, F w (en (g.1 w))) * ∏ w, F' w (en (g.2 w))) ν ∧
      ∫ g : ArchimedeanGL₃ k 1, (∏ w, F w (en (g.1 w))) * ∏ w, F' w (en (g.2 w)) ∂ν =
        (∏ w, ∫ x, F w x * (‖x‖ ^ (-dk ℝ) : ℝ)) * ∏ w, ∫ x, F' w x * (‖x‖ ^ (-dk ℂ) : ℝ)) :
    PolyBoundedInVerticalStrips α (fun s => (∏ w, Zk (F w) (μ w) s) * ∏ w, Zk (F' w) (μ' w) s) ∧
    ∃ T : Finset (AutomorphicTensorProduct.Pl k), Disjoint S T ∧ (∀ v ∉ S, v ∉ T → e v = 1) ∧ ∀ᶠ s in lR,
      Integrable (fun g => pW (fA F F') (HS S m W) g * χ.χ (adelicDet g) * (ad g : ℂ) ^ (s - 1 / 2)) η ∧
      ∫ g, pW (fA F F') (HS S m W) g * χ.χ (adelicDet g) * (ad g : ℂ) ^ (s - 1 / 2) ∂η =
        c * ((∏ w, Zk (F w) (μ w) s) * ∏ w, Zk (F' w) (μ' w) s) * (E s * (∏ v ∈ T, e v s) *
          ∏ u ∈ S, ((χ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(s - 1 / 2))) ^ m u) := by
  have d : ∀ {𝕜 : Type} [RCLike 𝕜] (x : GL (Fin 1) 𝕜), en x = (GeneralLinearGroup.det x).val := fun x => by simp [en]
  have z := fun w => integrable_and_integral_eq_localZeta (μ := μ w) (f w) (by
    simp only [d, ← h]; exact Units.continuous_val.comp ((χ.re_cont w).comp GeneralLinearGroup.continuous_det))
    fun x x0 => by rw [← Units.val_mk0 x0, ← h]; exact D.u _
  have z' := fun w => integrable_and_integral_eq_localZeta (μ := μ' w) (f' w) (by
    simp only [d, ← h']; exact Units.continuous_val.comp ((co_cont χ w).comp GeneralLinearGroup.continuous_det))
    fun x x0 => by rw [← Units.val_mk0 x0, ← h']; exact D.u _
  refine ⟨(PolyBoundedInVerticalStrips.prod _ fun w _ => ⟨(z w).1, fun a b p => ((z w).2.1 a b p).imp fun C x => ⟨0, by simpa using x⟩⟩).mul
    (PolyBoundedInVerticalStrips.prod _ fun w _ => ⟨(z' w).1, fun a b p => ((z' w).2.1 a b p).imp fun C x => ⟨0, by simpa using x⟩⟩), ?_⟩
  obtain ⟨T, t1, t2, t3⟩ := D.main m
  refine ⟨T, t1, t2, ?_⟩
  filter_upwards [t3, (tendsto_comap.eventually_gt_atTop α : ∀ᶠ s in lR, α < s.re)] with s a b
  obtain ⟨n1, n2⟩ := N _ _ (fun w => ((z w).2.2 s b).1) fun w => ((z' w).2.2 s b).1
  simp only [← fI_eq_prod_archimedean_places F F' χ h h', ((z _).2.2 s b).2, ((z' _).2.2 s b).2] at n1 n2
  rw [← n2]
  exact zeta C ((continuous_finsetProd _ fun w _ => (f w).1.comp (by fun_prop)).mul
    (continuous_finsetProd _ fun w _ => (f' w).1.comp (by fun_prop))) (D.cont m) (D.side_almost_everywhere_condition m) χ s n1 a.1 a.2.1 a.2.2
theorem neg_one (χ : Hecke k) (T : Finset (AutomorphicTensorProduct.Pl k)) (h : ∀ v ∉ T, χ.loc v (-1) = 1) :
    (∏ w, (χ.re w (-1) : ℂ)) * (∏ w, (χ.co w (-1) : ℂ)) * ∏ v ∈ T, (χ.loc v (-1) : ℂ) = 1 := by
  have e : ∀ v, evI v (principalIdele₂ k (-1)) = -1 := fun v => Units.ext (by
    show ev v (algebraMap k (FiniteAdeles₄ k) ((-1 : kˣ) : k)) = _; simp)
  have := χ.triv (-1)
  rw [LocalCoefficients.BaseChangeRankOne.split, LocalCoefficients.BaseChangeRankOne.fin_prod χ T _ fun v hv => by rw [e, h v hv]] at this
  simp only [e] at this
  simp only [Hecke.re, Hecke.co, MonoidHom.comp_apply, ← Units.coe_prod, ← map_prod, ← Units.val_mul, ← map_mul,
    MonoidHom.mulSingle_apply, Finset.univ_prod_mulSingle]
  simp only [MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul]
  have q : (principalIdele₂ k (-1)).1 = (fun _ => -1, fun _ => -1) := by ext <;> simp [principalIdele₂]
  rw [q] at this
  exact congrArg Units.val this
variable (D : Dat k) (W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2) (A : RP k → GL (Fin 2) ℝ → ℂ) (B : CP k → GL (Fin 2) ℂ → ℂ) (f : AutomorphicTensorProduct.Pl k → ℤ)
def TorusWhittakerFunction : G k 1 → ℂ := pW (fA (fun w x => A w (d1 x)) fun w x => B w (d1 x)) (HS D.S 0 (extendByZeroWhittaker W))
def Pd : G k 1 → ℂ := pW (fA (fun w x => A w (SymplecticTransfer.Jn 2 ℝ * d1 x⁻¹)) fun w x => B w (SymplecticTransfer.Jn 2 ℂ * d1 x⁻¹))
  (HS D.S (-f) fun v => tilde (extendByZeroWhittaker W v))
def lg (g : G k 1) : ℝ := Real.log (ad g)
theorem ad_exp (g : G k 1) (s : ℂ) : (ad g : ℂ) ^ s = cexp (s * lg g) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (ad_pos g).ne'), lg, ofReal_log (ad_pos g).le, mul_comm]
theorem logAbsDet_inv (g : G k 1) : lg g⁻¹ = -lg g := by rw [lg, ad, adelicDet_inv, ideleNorm_inv, Real.log_inv]; rfl
theorem continuous_logAbsDet₃ : Continuous (lg : G k 1 → ℝ) := (continuous_ideleNorm₃.comp continuous_adelicDet).log fun g => (ad_pos g).ne'
theorem gauss_int {η : Measure (G k 1)} {Φ : G k 1 → ℂ} {b : ℝ} (h : Integrable (fun x => Φ x * cexp (b * lg x)) η) :
    Integrable (fun x => Φ x * cexp (-(lg x : ℂ) ^ 2)) η := by
  have := h.bdd_mul (f := fun x => cexp ((-lg x ^ 2 - b * lg x : ℝ))) (c := Real.exp (b ^ 2))
    (by have := continuous_logAbsDet₃ (k := k); fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun x => by
      rw [norm_exp_ofReal, Real.exp_le_exp]; nlinarith [sq_nonneg (lg x + b), sq_nonneg (lg x), sq_nonneg b])
  refine this.congr (.of_forall fun x => ?_)
  simp only []; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
theorem glue {η : Measure (G k 1)} [SFinite η] {Φ Φ' : G k 1 → ℂ} {α b : ℝ} {L1 L2 : ℂ → ℂ} (a1 : α < 1 / 2)
    (b0 : 1 ≤ b) (b1 : PolyBoundedInVerticalStrips α L1) (b2 : PolyBoundedInVerticalStrips α L2) (eq : ∀ s : ℂ, α < s.re → s.re < 1 - α → L1 s = L2 (1 - s))
    (i1 : Integrable (fun x => Φ x * cexp (b * lg x)) η) (i2 : Integrable (fun x => Φ' x * cexp ((-b : ℝ) * lg x)) η)
    (y1 : ∀ s : ℂ, s.re = b → ∫ x, Φ x * cexp (s * lg x) ∂η = L1 (s + 1 / 2))
    (y2 : ∀ s : ℂ, s.re = -b → ∫ x, Φ' x * cexp (s * lg x) ∂η = L2 (1 - (s + 1 / 2))) :
    ∫ x, Φ x * cexp (-(lg x : ℂ) ^ 2) ∂η = ∫ x, Φ' x * cexp (-(lg x : ℂ) ^ 2) ∂η := by
  let Λ : ℂ → ℂ := fun s => if 0 ≤ s.re then L1 (s + 1 / 2) else L2 (1 - (s + 1 / 2))
  have e1 : ∀ s : ℂ, α - 1 / 2 < s.re → Λ s = L1 (s + 1 / 2) := fun s p => by
    simp only [Λ]; split_ifs with h
    · rfl
    · exact (eq _ (by simp; linarith) (by simp; linarith)).symm
  have e2 : ∀ s : ℂ, s.re < 0 → Λ s = L2 (1 - (s + 1 / 2)) := fun s p => if_neg (not_le.2 p)
  obtain ⟨C1, N1, c1⟩ := b1.2 (1 / 2) (b + 1 / 2) a1
  obtain ⟨C2, N2, c2⟩ := b2.2 (1 / 2) (b + 1 / 2) a1
  refine am2 continuous_logAbsDet₃.measurable (a := -b) (b := b) (Λ := Λ)
    (C := |C1| + |C2|) (N := N1 + N2) (by linarith) (fun s => ?_) (fun s p q => ?_) i1 i2
    (fun s p => by rw [e1 s (by linarith), y1 s p]) fun s p => by rw [e2 s (by linarith), y2 s p]
  · by_cases h : α - 1 / 2 < s.re
    · refine DifferentiableAt.congr_of_eventuallyEq (((b1.1.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
        (by simp; linarith))).comp s (differentiableAt_id.add_const (1 / 2)))) ?_
      exact ((isOpen_lt continuous_const continuous_re).eventually_mem h).mono e1
    · refine DifferentiableAt.congr_of_eventuallyEq (((b2.1.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
        (by simp; linarith))).comp s ((differentiableAt_id.add_const (1 / 2)).const_sub 1))) ?_
      exact ((isOpen_lt continuous_re continuous_const).eventually_mem (show s.re < 0 by linarith)).mono e2
  · have o : 1 ≤ 1 + |s.im| := by simp
    simp only [Λ]; split_ifs with h
    · refine (c1 _ (by simp; linarith) (by simp; linarith)).trans ?_
      simp only [add_im, div_ofNat_im, one_im, zero_div, add_zero]
      exact mul_le_mul ((le_abs_self _).trans (by simp)) (pow_le_pow_right₀ o (by simp)) (by positivity) (by positivity)
    · refine (c2 _ (by simp; linarith) (by simp; linarith)).trans ?_
      simp only [sub_im, add_im, div_ofNat_im, one_im, zero_div, add_zero, zero_sub, abs_neg]
      exact mul_le_mul ((le_abs_self _).trans (by simp)) (pow_le_pow_right₀ o (by simp)) (by positivity) (by positivity)
set_option maxHeartbeats 400000 in
theorem functionalEquation_gaussian (tg : ∀ χ : Hecke k, UH χ → ∃ e t l r, AtInf χ e t l r) (η : Measure (G k 1)) [η.IsHaarMeasure]
    [η.IsInvInvariant] [SFinite η] : ∃ (c : ℂ) (f : AutomorphicTensorProduct.Pl k → ℤ), ∀ W, UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W → ∀ A B, (∀ w, A w ∈ D.𝒲R w) →
    (∀ w, B w ∈ D.𝒲C w) → ∀ χ : Hecke k, UH χ → (∀ v ∈ D.S, χ.Unr v) →
    Integrable (fun x => TorusWhittakerFunction D W A B x * χ.χ (adelicDet x) * cexp (-(lg x : ℂ) ^ 2)) η ∧
    Integrable (fun x => Pd D W A B f x⁻¹ * χ.χ (adelicDet x) * cexp (-(lg x : ℂ) ^ 2)) η ∧
    ∫ x, TorusWhittakerFunction D W A B x * χ.χ (adelicDet x) * cexp (-(lg x : ℂ) ^ 2) ∂η =
      ∫ x, c * (Pd D W A B f x⁻¹ * χ.χ (adelicDet x)) * cexp (-(lg x : ℂ) ^ 2) ∂η := by
  obtain ⟨c₀, f, nice⟩ := D.nice
  obtain ⟨ν, hν, N⟩ := ex_nu k giMeas
  obtain ⟨c, -, C⟩ := euler_ex RankinSelbergTheory.Eu.euler inferInstance (fd_univ η) (sec_of ν)
  refine ⟨c₀ * ∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (-(1 / 2 : ℂ))) ^ f u, f, fun W hW A B hA hB χ u ur => ?_⟩
  generalize hc' : c₀ * ∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (-(1 / 2 : ℂ))) ^ f u = c'
  obtain ⟨e₀, t, l, r, ai⟩ := tg χ u
  obtain ⟨E, Ed, dE, pE, dEd, pEd, H⟩ := nice χ e₀ t l r u ur ai
  obtain ⟨P, Pd', ε, le, e, e', loc, ε1, s1, s2⟩ := sides D hW u ur
  obtain ⟨H1, H2⟩ := H P Pd' ε le
  have big : ∀ᶠ s in lR, D.x₀ ≤ s.re := tendsto_comap.eventually_ge_atTop _
  have ir : ∀ w x, ((χ.pow (-1)).re w x : ℂ) = chR (e₀ w) (-(t w * I)) x := fun w x => by
    rw [← Loc.realChar_inv _ _ x.ne_zero, ← Units.val_inv_eq_inv_val, ← ai.1, map_inv]; simp [Hecke.re, Hecke.pow]
  have ic : ∀ w x, ((χ.pow (-1)).co w x : ℂ) = chC (-l w) (-(r w * I)) x := fun w x => by
    rw [← Loc.chC_inv _ _ x.ne_zero, ← Units.val_inv_eq_inv_val, ← ai.2, map_inv]; simp [Hecke.co, Hecke.pow]
  obtain ⟨h1, T, d1', o1, z1⟩ := zeta_integral_one_side (s1 E (big.mono fun s a => (H1 s a).1)) 0 (fun w => kf1 (D.re w).1 (hA w))
    (fun w => kf1 (D.co w).1 (hB w)) ai.1 ai.2 C N
  obtain ⟨h2, T', d2', o2, z2⟩ := zeta_integral_one_side (s2 Ed (big.mono fun s a => (H1 s a).2)) (-f)
    (fun w => kf2 (D.re w).1 (fun _ => D.uh _) (hA w)) (fun w => kf2 (D.co w).1 (fun _ => D.uh _) (hB w)) ir ic C N
  have nS : ∀ {T : Finset (AutomorphicTensorProduct.Pl k)}, Disjoint D.S T → ∀ v ∈ T, v ∉ D.S := fun d v m => Finset.disjoint_right.1 d m
  obtain ⟨L1, hL1⟩ : ∃ L : ℂ → ℂ, L = fun s => c * ((∏ w, Zk (fun x => A w (d1 x)) (chR (e₀ w) (t w * I)) s) *
    ∏ w, Zk (fun x => B w (d1 x)) (chC (l w) (r w * I)) s) * (E s * ∏ v ∈ T, e v s) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L : ℂ → ℂ, L = fun s => c' * (c * ((∏ w, Zk (fun x => A w (SymplecticTransfer.Jn 2 ℝ * d1 x⁻¹)) (chR (e₀ w) (-(t w * I))) s) *
    ∏ w, Zk (fun x => B w (SymplecticTransfer.Jn 2 ℂ * d1 x⁻¹)) (chC (-l w) (-(r w * I))) s) * (Ed s * (∏ v ∈ T', e' v s) *
      ∏ u ∈ D.S, (((χ.pow (-1)).loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(s - 1 / 2))) ^ (-f) u)) := ⟨_, rfl⟩
  have b1 : PolyBoundedInVerticalStrips D.α L1 := hL1 ▸ ((PolyBoundedInVerticalStrips.const _ _).mul h1).mul ((PolyBoundedInVerticalStrips.of dE pE).mul
    (PolyBoundedInVerticalStrips.prod _ fun v m => .of (loc v (nS d1' v m)).1 (loc v (nS d1' v m)).2.1))
  have b2 : PolyBoundedInVerticalStrips D.α L2 := hL2 ▸ (PolyBoundedInVerticalStrips.const _ _).mul (((PolyBoundedInVerticalStrips.const _ _).mul h2).mul (((PolyBoundedInVerticalStrips.of dEd pEd).mul
    (PolyBoundedInVerticalStrips.prod _ fun v m => .of (loc v (nS d2' v m)).2.2.1 (loc v (nS d2' v m)).2.2.2.1)).mul (PolyBoundedInVerticalStrips.prod _ fun u _ => polyBoundedInVerticalStrips_monomial_zpow _ _ _ _)))
  have eq : ∀ s : ℂ, D.α < s.re → s.re < 1 - D.α → L1 s = L2 (1 - s) := fun s p q => by
    have fin := eventually_cofinite.1 (ε1.and (LocalCoefficients.BaseChangeRankOne.unr_ae χ))
    let U := (T ∪ T' ∪ fin.toFinset) \ D.S
    have g : ∀ v, v ∉ T ∪ T' ∪ fin.toFinset → (∀ s, ((D.φ.D v).map fun a => ε v a s).prod = 1) ∧ LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc v) :=
      fun v m => by_contra fun k => m (Finset.mem_union_right _ (fin.mem_toFinset.2 k))
    have x1 : ∏ v ∈ T, e v s = ∏ v ∈ U, e v s := Finset.prod_subset (fun v m => by simp [U, m, nS d1' v m]) fun v m n => by
      rw [o1 v (Finset.mem_sdiff.1 m).2 n]; rfl
    have x2 : ∏ v ∈ T', e' v (1 - s) = ∏ v ∈ U, e' v (1 - s) := Finset.prod_subset (fun v m => by simp [U, m, nS d2' v m])
      fun v m n => by rw [o2 v (Finset.mem_sdiff.1 m).2 n]; rfl
    have x3 := Ai.fpS (S := D.S) (fun v => ((D.φ.D v).map fun a => ε v a s).prod) _ fun v m _ => (g v m).1 s
    have x4 := neg_one χ U fun v m => by
      by_cases h : v ∈ D.S
      · exact ur v h _ (by simp)
      · exact (g v fun k => m (Finset.mem_sdiff.2 ⟨k, h⟩)).2 _ (by simp)
    have x5 : ∏ u ∈ D.S, ((χ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u =
        (∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (-(1 / 2 : ℂ))) ^ f u) *
        ∏ u ∈ D.S, (((χ.pow (-1)).loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(1 - s - 1 / 2))) ^ (-f) u := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Pi.neg_apply, _root_.zpow_neg, ← _root_.inv_zpow, ← mul_zpow, mul_inv, ← cpow_neg, mul_left_comm, ← cpow_add _ _ LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0]
      congr 3
      · simp [Hecke.loc_apply, Hecke.pow]
      · ring
    simp only [hL1, hL2, ← hc', (D.re _).2 _ _ _ (hA _) s p q, (D.co _).2 _ _ _ (hB _) s p q, x1, x2, Finset.prod_mul_distrib]
    rw [H2 s p q, x3, x5, Finset.prod_congr rfl fun v m => (loc v (Finset.mem_sdiff.1 m).2).2.2.2.2 s]
    simp only [Finset.prod_mul_distrib]
    simp only [ai.1, ai.2, Units.val_neg, Units.val_one] at x4
    linear_combination (-(c * c₀ * (∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (-(1 / 2 : ℂ))) ^ f u) *
      (∏ u ∈ D.S, (((χ.pow (-1)).loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(1 - s - 1 / 2))) ^ (-f) u) *
      (∏ w, Zk (fun x => A w (d1 x)) (chR (e₀ w) (t w * I)) s) * (∏ w, Zk (fun x => B w (d1 x)) (chC (l w) (r w * I)) s) *
      (∏ w, D.γR w (e₀ w) (t w) s) * (∏ w, D.γC w (l w) (r w) s) * (∏ v ∈ U, ((D.φ.D v).map fun a => ε v a s).prod) *
      Ed (1 - s) * ∏ v ∈ U, e v s)) * x4
  obtain ⟨x, hx⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.1 (z1.and z2)
  let b := max x 0 + 1
  have hb : ∀ s : ℂ, s.re = b → x < (s + 1 / 2).re := fun s p => by simp [p, b]; linarith [le_max_left x 0]
  have b0 : 1 ≤ b := by simp [b]
  have y1 : ∀ s : ℂ, s.re = b → Integrable (fun g => TorusWhittakerFunction D W A B g * χ.χ (adelicDet g) * cexp (s * lg g)) η ∧
      ∫ g, TorusWhittakerFunction D W A B g * χ.χ (adelicDet g) * cexp (s * lg g) ∂η = L1 (s + 1 / 2) := fun s p => by
    have := (hx _ (hb s p)).1
    simp only [add_sub_cancel_right, ad_exp, Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at this
    rw [hL1]; exact this
  have y2 : ∀ s : ℂ, s.re = -b → Integrable (fun g => Pd D W A B f g⁻¹ * χ.χ (adelicDet g) * cexp (s * lg g)) η ∧
      ∫ g, c' * (Pd D W A B f g⁻¹ * χ.χ (adelicDet g)) * cexp (s * lg g) ∂η = L2 (1 - (s + 1 / 2)) := fun s p => by
    obtain ⟨i, j⟩ := (hx (-s + 1 / 2) (hb _ (by simp [p]))).2
    have k : ∀ g : G k 1, Pd D W A B f g⁻¹ * (χ.pow (-1)).χ (adelicDet g⁻¹) * (ad g⁻¹ : ℂ) ^ (-s + 1 / 2 - 1 / 2) =
        Pd D W A B f g⁻¹ * χ.χ (adelicDet g) * cexp (s * lg g) := fun g => by simp [ad_exp, logAbsDet_inv, adelicDet_inv, Hecke.pow]
    refine ⟨i.comp_inv.congr (.of_forall k), ?_⟩
    simp only [mul_assoc c', ← k]
    rw [integral_const_mul, integral_inv_eq_self fun g => Pd D W A B f g * (χ.pow (-1)).χ (adelicDet g) * (ad g : ℂ) ^ (-s + 1 / 2 - 1 / 2),
      show 1 - (s + 1 / 2) = -s + 1 / 2 by ring]
    rw [hL2]; exact congrArg (c' * ·) j
  exact ⟨gauss_int (y1 b rfl).1, gauss_int (b := -b) (y2 (-b : ℝ) rfl).1, glue D.a1 b0 b1 b2 eq (y1 b rfl).1
    (by simpa only [mul_assoc] using (y2 (-b : ℝ) rfl).1.const_mul c') (fun s p => (y1 s p).2) fun s p => (y2 s p).2⟩
end BaseChangeAndInduction.GL2ConverseAnalysis
end
end
section
open MeasureTheory Filter Topology Complex Set NumberField Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.GL2ConverseAnalysis
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.Cp RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
variable {k : Fld} [NumberField k]
section emb
variable {A A' : Type} [CommRing A] [CommRing A']
theorem emb2 (g : GL (Fin 1) A) : (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two g).val = !![g.val 0 0, 0; 0, 1] := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val]; ext i j; rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]; fin_cases i <;> fin_cases j <;> simp
theorem emb_map (f : A →+* A') (g : GL (Fin 1) A) : GeneralLinearGroup.map f (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two g) =
    LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two (GeneralLinearGroup.map f g) := Units.ext (by
  show (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two g).val.map f = _
  rw [emb2, emb2]; ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem J_map (f : A →+* A') : GeneralLinearGroup.map f (SymplecticTransfer.Jn 2 A) = SymplecticTransfer.Jn 2 A' := Units.ext (by
  show (SymplecticTransfer.Jn 2 A).val.map f = _
  rw [antidiagonal_two_val, antidiagonal_two_val]; ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem emb_c [TopologicalSpace A] [IsTopologicalRing A] : Continuous (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two : GL (Fin 1) A → GL (Fin 2) A) := by
  have c : Continuous fun g : GL (Fin 1) A => (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two g).val := by
    simp only [emb2]
    exact continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> first | exact Units.continuous_val.matrix_elem 0 0 | exact continuous_const
  exact Units.continuous_iff.2 ⟨c, by simp only [← map_inv]; exact c.comp continuous_inv⟩
end emb
def e2 (x : G k 1) : G2 k := ((fun w => LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two (x.1.1 w), fun w => LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two (x.1.2 w)), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two x.2)
theorem e2_mul (x y : G k 1) : e2 (x * y) = e2 x * e2 y :=
  Prod.ext (Prod.ext (funext fun w => map_mul _ _ _) (funext fun w => map_mul _ _ _)) (map_mul _ _ _)
theorem e2_one : e2 (1 : G k 1) = 1 := Prod.ext (Prod.ext (funext fun w => map_one _) (funext fun w => map_one _)) (map_one _)
theorem e2_cont : Continuous (e2 : G k 1 → G2 k) :=
  ((continuous_pi fun w => emb_c.comp (by fun_prop)).prodMk (continuous_pi fun w => emb_c.comp (by fun_prop))).prodMk
    (emb_c.comp continuous_snd)
def sc (a : kˣ) : G k 1 := rationalToAdelicGL₄ k _ (GeneralLinearGroup.scalar _ a)
theorem e2_sc (a : kˣ) : e2 (sc a) = rationalToAdelicGL₄ k _ (dk1 (a : k)) := by
  have : dk1 (a : k) = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two (GeneralLinearGroup.scalar _ a) := Units.ext (by rw [diagOne_val a.ne_zero, emb2]; simp)
  rw [this]
  exact Prod.ext (Prod.ext (funext fun w => (emb_map _ _).symm) (funext fun w => (emb_map _ _).symm)) (emb_map _ _).symm
theorem split {S : Finset (AutomorphicTensorProduct.Pl k)} {F : AutomorphicTensorProduct.Pl k → ℂ} (h : (Function.mulSupport F).Finite) :
    ∏ᶠ v, F v = (∏ u ∈ S, F u) * ∏ᶠ v : {v // v ∉ S}, F v := by
  rw [Ai.fpS F h.toFinset fun v m _ => by simpa using m, finprod_eq_prod_of_mulSupport_subset (s := S ∪ h.toFinset) _ (by simp),
    ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
variable (D : Dat k) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (g : G2 k) (f : AutomorphicTensorProduct.Pl k → ℤ)
def iS (S : Finset (AutomorphicTensorProduct.Pl k)) (m : AutomorphicTensorProduct.Pl k → ℤ) (x : G k 1) : ℂ := ∏ u ∈ S, ind (m u) (cp u x.2)
theorem hs_eq {S : Finset (AutomorphicTensorProduct.Pl k)} {m} {V : ∀ v : AutomorphicTensorProduct.Pl k, GLv (Fin 2) v → ℂ} (x : G k 1)
    (h : ∀ᶠ v in cofinite, V v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two (cp v x.2)) = 1) :
    ∏ᶠ v, HS S m V v (cp v x.2) = iS S m x * ∏ᶠ v : {v // v ∉ S}, V v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two (cp v.1 x.2)) := by
  rw [split (S := S) (eventually_cofinite.1 ((h.and S.eventually_cofinite_notMem).mono fun v a => by simp [HS, a.1, a.2]))]
  exact congrArg₂ _ (Finset.prod_congr rfl fun u m => if_pos m) (finprod_congr fun v => if_neg v.2)
theorem spherical_eventually_eq_one {S : Finset (AutomorphicTensorProduct.Pl k)} {V : UnitaryConverseTheorem.LocalFunctionFamily₃ S 2} (h : ∀ᶠ v in cofinite, SymplecticTransfer.IsNormalizedSphericalGL (V v)) (a : UnitaryConverseTheorem.GLFiniteAdeles k 2) :
    ∀ᶠ v in cofinite, extendByZeroWhittaker V v (cp v a) = 1 := by
  refine eventually_cofinite.2 ((((eventually_cofinite.1 (UnitaryConverseTheorem.eventually_local_factor_eq_one h a)).image Subtype.val).union S.finite_toSet).subset fun v m => ?_)
  by_cases n : v ∈ S
  · exact .inr n
  · exact .inl ⟨⟨v, n⟩, by simpa [extendByZeroWhittaker, n] using m, rfl⟩
theorem zetaIntegrand_translate_eq (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (x : G k 1) :
    TorusWhittakerFunction D (fun v => SymplecticTransfer.rt (cp v.1 g.2) (W v)) (fun w => SymplecticTransfer.rt (g.1.1 w) (D.WR w)) (fun w => SymplecticTransfer.rt (g.1.2 w) (D.WC w)) x =
      iS D.S 0 x * GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (e2 x * g) := by
  have e : ∀ v, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two (cp v x.2) = cp v (e2 x).2 := fun v => (emb_map _ _).symm
  rw [TorusWhittakerFunction, pW, hs_eq x (by simp only [e]; exact spherical_eventually_eq_one (hW.rt hF g.2).2 _), GlobalWhittakerFunction, UnitaryConverseTheorem.productOutside_def, fA]
  simp only [diagOne_glOneEntry, e, SymplecticTransfer.rightTranslate_apply₂, Prod.snd_mul, map_mul]
  rw [mul_left_comm]; congr 2
  exact finprod_congr fun v => by rw [extendByZeroWhittaker, dif_neg v.2]; rfl
theorem dualZetaIntegrand_translate_eq (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (x : G k 1) :
    Pd D (fun v => SymplecticTransfer.rt (cp v.1 g.2) (W v)) (fun w => SymplecticTransfer.rt (g.1.1 w) (D.WR w)) (fun w => SymplecticTransfer.rt (g.1.2 w) (D.WC w)) f x⁻¹ =
      iS D.S (-f) x⁻¹ * GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 x * g) := by
  have e : ∀ v, SymplecticTransfer.Jn 2 _ * SymplecticTransfer.invTranspose (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two (cp v (x⁻¹).2)) = cp v (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 x).2 := fun v => by
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_embed, Prod.snd_mul, map_mul, localComponent_rationalPoint, J_map]; congr 1
    refine Eq.trans (congrArg _ ?_) (emb_map _ _).symm
    rw [Prod.snd_inv, map_inv]; ext i j; rw [Subsingleton.elim i j]; simp [SymplecticTransfer.invTranspose]
  rw [Pd, pW, hs_eq x⁻¹ (by simp only [RankinSelbergTheory.tilde_eq, e]; exact spherical_eventually_eq_one (hW.rt hF g.2).2 _), GlobalWhittakerFunction, UnitaryConverseTheorem.productOutside_def, fA]
  simp only [RankinSelbergTheory.tilde_eq, e]
  simp only [← glOneEntry_inv, diagOne_glOneEntry, SymplecticTransfer.rightTranslate_apply₂, Prod.fst_inv, Prod.snd_inv, Pi.inv_apply, inv_inv]
  rw [mul_left_comm]; congr 2
  · congr 1 <;> refine Finset.prod_congr rfl fun w _ => ?_ <;> congr 1 <;>
      exact congrArg (· * _ * _) (J_map _).symm
  · exact finprod_congr fun v => by rw [extendByZeroWhittaker, dif_neg v.2, Prod.snd_mul (_ * _), map_mul]; rfl
theorem cen (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (a : kˣ) (h : G2 k) :
    ‖GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (GeneralLinearGroup.scalar _ a) * h)‖ = ‖GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) h‖ := by
  rw [← adelicScalar_principalIdele]
  simp only [GlobalWhittakerFunction, norm_mul, norm_prod, UnitaryConverseTheorem.productOutside_def]
  rw [show ∀ z, ‖z‖ = normHom (α := ℂ) z from fun _ => rfl, show ∀ z, ‖z‖ = normHom (α := ℂ) z from fun _ => rfl,
    map_finprod _ (UnitaryConverseTheorem.finite_mulSupport_local_factors hW.2 _), map_finprod _ (UnitaryConverseTheorem.finite_mulSupport_local_factors hW.2 _)]
  congr 1
  · congr 1 <;> refine Finset.prod_congr rfl fun w _ => ?_
    · exact (congrArg _ ((D.re w).1.cen _ (D.hWR w).1 _ _)).trans ((norm_mul _ _).trans ((congrArg (· * _) (D.uh _)).trans (one_mul _)))
    · exact (congrArg _ ((D.co w).1.cen _ (D.hWC w).1 _ _)).trans ((norm_mul _ _).trans ((congrArg (· * _) (D.uh _)).trans (one_mul _)))
  · refine finprod_congr fun v => ?_
    obtain ⟨g, w, sp⟩ := LocalWhittakerBounds₃.rho_spec D.φ v.2
    obtain ⟨Λ, S⟩ := RankinSelbergTheory.isIrreducibleGeneric_of_generic g (CuspFormLocalComponents₂.psi_good v.1).1 (CuspFormLocalComponents₂.psi_good v.1).2 w
    obtain ⟨y, e⟩ := LocalWhittakerBounds₃.wf_of_mem S (hW.1 v)
    have c := cc_spec (x := ptV k v.1) g
    rw [← multisetCentralChar_support (by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simp), sp, (D.loc v v.2).2] at c
    rw [e, Prod.snd_mul, map_mul, show cp v.1 (scA (principalIdele₂ k a) : G2 k).2 = GeneralLinearGroup.scalar _ _ from (scalar_map' (ev v.1) _).symm]
    have c' : ∀ z y, (rho D.φ v.1).π (GeneralLinearGroup.scalar _ z) y = (D.ω.loc v.1 z : ℂ) • y := fun z y =>
      LinearMap.congr_fun (c z) y
    simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_mul, Module.End.mul_apply, c', map_smul, smul_eq_mul, normHom_apply, Hecke.loc_apply, D.uh _, one_mul]
theorem diagOne_unit_val (a : kˣ) : (dk1 (a : k)).val = !![(a : k), 0; 0, 1] := diagOne_val a.ne_zero
def PrescribedNormElements₂ : Set kˣ := {a | ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u (a : k)‖ = SymplecticTransfer.qv u ^ (-f u)}
def tV (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (a : PrescribedNormElements₂ D f) (h : G2 k) : ℂ := GlobalWhittakerFunction D ξ (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k * dk1 ((a : kˣ) : k)) * h)
theorem v_bd (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) :
    (∀ h, Summable fun a => tV D f (UnitaryConverseTheorem.productOutside W) a h) ∧ Continuous fun h => ∑' a, tV D f (UnitaryConverseTheorem.productOutside W) a h := by
  rcases isEmpty_or_nonempty (PrescribedNormElements₂ D f) with n | ⟨⟨β⟩⟩
  · exact ⟨fun _ => .of_finite, by simpa using continuous_const⟩
  let i : PrescribedNormElements₂ D f → SU D.S := fun a => ⟨β * a.1⁻¹, fun u m => by
    simp [β.2 u m, a.2 u m, (zpow_pos (SymplecticTransfer.residueCard_pos₃ u) _).ne']⟩
  have inj : Function.Injective i := fun a b e => Subtype.ext (by simpa [i] using e)
  let γ := rationalToAdelicGL₄ k _ (dk1 ((β.1⁻¹ : kˣ) : k) * SymplecticTransfer.Jn 2 k)
  have e : ∀ a h, ‖tV D f (UnitaryConverseTheorem.productOutside W) a h‖ = ‖GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (dk1 ((i a : kˣ) : k)) * (γ * h))‖ := fun a h => by
    rw [tV, ← cen D hW a.1 (_ * (γ * h)), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 4; ext1
    simp only [Units.val_mul, antidiagonal_two_val, diagOne_unit_val]
    ext p q; fin_cases p <;> fin_cases q <;> simp [mul_apply, i]
    field_simp
  refine ⟨fun h => .of_norm (by simp only [e]; exact (LocalWhittakerBounds₃.sum_pure D hF hW (γ * h)).comp_injective inj),
    continuous_iff_continuousAt.2 fun h₀ => ?_⟩
  obtain ⟨Ω, c, n⟩ := exists_compact_mem_nhds (γ * h₀)
  obtain ⟨t, C, B, ts, t0, c0, hb⟩ := LocalWhittakerBounds₃.whittaker_bound_sUnits D hF hW (c.image continuous_snd)
  obtain ⟨M, hM⟩ := c.exists_bound_of_continuousOn LocalWhittakerBounds₃.hI_cont.continuousOn
  refine (continuousOn_tsum (s := (γ * ·) ⁻¹' Ω) (u := fun a => C * M ^ B * t (i a)) (fun a =>
    ((LocalWhittakerBounds₃.continuous_globalWhittaker₂ D hF hW.mem).comp (continuous_const.mul continuous_id)).continuousOn)
    ((ts.comp_injective inj).mul_left _) fun a h m => ?_).continuousAt ((continuous_const.mul continuous_id).continuousAt n)
  refine (e a h).trans_le ((hb _ _ ⟨_, m, rfl⟩).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ c0) (t0 _)))
  exact pow_le_pow_left₀ (zero_le_one.trans (LocalWhittakerBounds₃.hI_one_le _)) ((le_abs_self _).trans (hM _ m)) _
@[reducible] def cg1 : CommGroup (G k 1) := { (inferInstance : Group (G k 1)) with
  mul_comm := fun a b => by rw [← adelicScalar_adelicDet a, adelicScalar_comm] }
theorem lat : @Lat _ cg1 _ (rationalToAdelicGL₄ k (Fin 1)).range (fun t => scA (aI t)) lg := letI := cg1 (k := k); {
  fin Q q := ((rat_finite q).image (rationalToAdelicGL₄ k _)).subset (by rintro _ ⟨a, γ, rfl⟩; exact ⟨γ, a, rfl⟩)
  cpt := by
    obtain ⟨C, c, h⟩ := idele_cpt (K := k)
    refine ⟨_, c.image continuous_adelicScalar, fun x => ?_⟩
    obtain ⟨q, t, e⟩ := h (adelicDet x)
    exact ⟨_, ⟨_, (adelicScalar_principalIdele q).symm⟩, t, _, e, by rw [adelicScalar_mul, adelicScalar_mul, adelicScalar_adelicDet]⟩
  ac := continuous_adelicScalar.comp continuous_archimedeanScalarIdele
  am s t := by rw [archimedeanScalarIdele_add, adelicScalar_mul]
  lc := continuous_logAbsDet₃
  lm x y := by rw [lg, ad, adelicDet_mul, ideleNorm_mul₃, Real.log_mul (ideleNorm_pos₂ _).ne' (ideleNorm_pos₂ _).ne']; rfl
  lg := by rintro _ ⟨γ, rfl⟩; rw [lg, ad, adelicDet_rational, ideleNorm_principal_eq_one, Real.log_one]
  la := ⟨dK k, by exact_mod_cast dK_pos (K := k), fun t => by rw [lg, ad, adelicDet_adelicScalar_fin_one, ideleNorm_archimedeanScalar, Real.log_exp]⟩ }
theorem haar_ex (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] : ∃ η : Measure G, η.IsHaarMeasure ∧ η.IsInvInvariant ∧ SFinite η :=
  ⟨Measure.haar, inferInstance, inferInstance, inferInstance⟩
theorem exists_invInvariant_haar_glOne : ∃ η : Measure (G k 1), η.IsHaarMeasure ∧ η.IsInvInvariant ∧ SFinite η :=
  @haar_ex _ cg1 _ (inferInstance : IsTopologicalGroup (G k 1)) _ _ _ _ _
theorem tsum_eq_zero_of_char_integrals_vanish {η : Measure (G k 1)} [i : η.IsHaarMeasure] {Ψ T : G k 1 → ℂ} (hΨ : Integrable Ψ η)
    (h : ∀ χ : G k 1 →* ℂ, Continuous χ ∧ (∀ g, ‖χ g‖ = 1) → (∀ γ ∈ (rationalToAdelicGL₄ k (Fin 1)).range, χ γ = 1) → ∫ x, χ x * Ψ x ∂η = 0)
    (cT : Continuous T) (e : ∀ᶠ x in 𝓝 1, T x = ∑' γ : (rationalToAdelicGL₄ k (Fin 1)).range, Ψ (γ * x)) : T 1 = 0 :=
  @Lat.am1 _ cg1 _ (inferInstance : IsTopologicalGroup (G k 1)) _ _ _ _ _ _ _ _ _ _ lat (Set.countable_range _).to_subtype i hΨ h _ cT e
theorem logAbsDet_mul₂ (x y : G k 1) : lg (x * y) = lg x + lg y := @Lat.lm _ cg1 _ _ _ _ lat x y
theorem comm1 (x y : G k 1) : x * y = y * x := @mul_comm _ cg1.toCommMonoid.toCommSemigroup.toCommMagma x y
theorem sc_inj : Function.Injective (sc : kˣ → G k 1) := fun a b e => by
  obtain ⟨v⟩ : Nonempty (AutomorphicTensorProduct.Pl k) := ⟨Classical.arbitrary _⟩
  have := congrArg (fun x : G k 1 => (cp v x.2).val 0 0) e
  exact Units.ext ((AdelicSymplecticBasics.toV v).injective (by simpa [sc, rationalToAdelicGL₄, cp, ev_alg] using this))
theorem sum_sc (F : G k 1 → ℂ) : ∑' γ : (rationalToAdelicGL₄ k (Fin 1)).range, F γ = ∑' a : kˣ, F (sc a) :=
  ((Equiv.ofBijective (fun a : kˣ => (⟨sc a, _, rfl⟩ : (rationalToAdelicGL₄ k (Fin 1)).range)) ⟨fun a b e => by
    exact sc_inj (Subtype.ext_iff.1 e), by
    rintro ⟨_, γ, rfl⟩
    exact ⟨GeneralLinearGroup.det γ, Subtype.ext (by simp only [sc, ← adelicScalar_principalIdele, ← adelicDet_rational, adelicScalar_adelicDet])⟩⟩).tsum_eq fun γ => F γ).symm
theorem iS_eq {S : Finset (AutomorphicTensorProduct.Pl k)} (m) (x : G k 1) : iS S m x = if ∀ u ∈ S, ‖(cp u x.2).val.det‖ = SymplecticTransfer.qv u ^ (-m u) then 1 else 0 := by
  simp only [iS, ind, Finset.prod_ite_zero, Finset.prod_const_one]
theorem norm_det_scalar_mul (u : AutomorphicTensorProduct.Pl k) (a : kˣ) (x : G k 1) : ‖(cp u (sc a * x).2).val.det‖ = ‖AdelicSymplecticBasics.toV u (a : k)‖ * ‖(cp u x.2).val.det‖ := by
  rw [Prod.snd_mul, map_mul, Units.val_mul, det_mul, norm_mul]; congr 2; simp [sc, rationalToAdelicGL₄, cp]; rfl
theorem norm_det_inv₂ (u : AutomorphicTensorProduct.Pl k) (x : G k 1) : ‖(cp u (x⁻¹).2).val.det‖ = ‖(cp u x.2).val.det‖⁻¹ := by
  rw [Prod.snd_inv, map_inv, ← norm_inv]; simp
theorem uv (tg : ∀ χ : Hecke k, UH χ → ∃ e t l r, AtInf χ e t l r) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) : ∃ (c : ℂ) (f : AutomorphicTensorProduct.Pl k → ℤ),
    ∀ W, UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W → ∀ g, U D (UnitaryConverseTheorem.productOutside W) g = c * ∑' a, tV D f (UnitaryConverseTheorem.productOutside W) a g := by
  obtain ⟨η, η1, η2, η3⟩ := exists_invInvariant_haar_glOne (k := k)
  obtain ⟨c, f, H⟩ := functionalEquation_gaussian D tg η
  refine ⟨c, f, fun W hW g => ?_⟩
  replace H := H _ (hW.rt hF g.2) _ _ (fun w => (D.re w).1.rt _ (D.hWR w).1 (g.1.1 w)) fun w => (D.co w).1.rt _ (D.hWC w).1 (g.1.2 w)
  simp only [zetaIntegrand_translate_eq D g hF hW, dualZetaIntegrand_translate_eq D g f hF hW] at H
  let Ψ : G k 1 → ℂ := fun x => (iS D.S 0 x * GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (e2 x * g) -
    c * (iS D.S (-f) x⁻¹ * GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 x * g))) * cexp (-(lg x : ℂ) ^ 2)
  obtain ⟨i1, i2, -⟩ := H (Hecke.one k) (fun _ => by simp [Hecke.one]) fun v _ x _ => by simp [Hecke.loc_apply, Hecke.one]
  have z := tsum_eq_zero_of_char_integrals_vanish (η := η) (Ψ := Ψ) (T := fun x => (U D (UnitaryConverseTheorem.productOutside W) (e2 x * g) - c * ∑' a, tV D f (UnitaryConverseTheorem.productOutside W) a (e2 x * g)) *
      cexp (-(lg x : ℂ) ^ 2)) ((i1.sub (i2.const_mul c)).congr (.of_forall fun x => by simp [Ψ, Hecke.one]; ring))
    (fun χ u t => ?_) ((((LocalWhittakerBounds₃.cont_pure D hF hW).comp (e2_cont.mul continuous_const)).sub (continuous_const.mul
      ((v_bd D f hF hW).2.comp (e2_cont.mul continuous_const)))).mul (by have := continuous_logAbsDet₃ (k := k); fun_prop)) ?_
  · simpa [e2_one, sub_eq_zero] using z
  · let χ' : Hecke k := ⟨(χ.comp scH).toHomUnits, Units.isEmbedding_val₀.continuous_iff.2 (u.1.comp continuous_adelicScalar), fun a =>
      Units.ext (t _ ⟨_, (adelicScalar_principalIdele a).symm⟩)⟩
    have e : ∀ x, (χ'.χ (adelicDet x) : ℂ) = χ x := fun x => congrArg χ (adelicScalar_adelicDet x)
    by_cases ur : ∀ v ∈ D.S, χ'.Unr v
    · obtain ⟨j1, j2, j3⟩ := H χ' (fun a => u.2 _) ur
      simp only [e, mul_assoc c] at j1 j2 j3
      rw [← sub_eq_zero, ← integral_sub j1 (j2.const_mul c)] at j3
      rw [← j3]; exact integral_congr_ae (.of_forall fun x => by simp only [Ψ]; ring)
    · simp only [Hecke.Unr, not_forall] at ur
      obtain ⟨v, m, y, n, ne⟩ := ur
      let j : G k 1 := scA (localIdeleEmbedding₂ v y)
      have j2 : ∀ u, cp u j.2 = GeneralLinearGroup.scalar _ (evI u (localIdeleEmbedding₂ v y)) := fun u => (scalar_map' (ev u) _).symm
      have j3 : ∀ u, ‖(cp u j.2).val.det‖ = 1 := fun u => by
        rw [j2]; by_cases h : u = v
        · subst h; simp [coe_ideleComponent₃, localIdeleEmbedding₂]; exact (congrArg _ (ev_update_self u 1 y.val)).trans n
        · simp [coe_ideleComponent₃, localIdeleEmbedding₂]; exact (congrArg Norm.norm (ev_update_ne h 1 y.val)).trans (by simp)
      have j4 : ∀ m x, iS D.S m (j * x) = iS D.S m x := fun m x => by
        simp only [iS_eq, Prod.snd_mul, map_mul, Units.val_mul, det_mul, norm_mul, j3, one_mul]
      have j5 : ∀ γ x, GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (γ * e2 (j * x) * g) = GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (γ * e2 x * g) := fun γ x => by
        have a : (e2 j).1 = 1 := by simp [e2, j, scA, localIdeleEmbedding₂]; exact ⟨rfl, rfl⟩
        simp only [GlobalWhittakerFunction, e2_mul, Prod.fst_mul, a, one_mul]; congr 1
        refine UnitaryConverseTheorem.apply_congr hW.mem fun u hu => ?_
        have : cp u (e2 j).2 = 1 := (emb_map _ _).trans (by
          rw [show GeneralLinearGroup.map (ev u) j.2 = _ from j2 u, show evI u (localIdeleEmbedding₂ v y) = 1 from
            Units.ext (ev_update_ne (fun h : u = v => hu (by rw [h]; exact m)) 1 y.val), map_one, map_one])
        simp only [Prod.snd_mul, map_mul, this, one_mul]
      have j6 : ∀ x, Ψ (j * x) = Ψ x := fun x => by
        have l : lg j = 0 := by rw [lg, ad, adelicDet_adelicScalar_fin_one, ideleNorm_localIdeleInclusion, n, Real.log_one]
        have := j5 1 x
        simp only [one_mul] at this
        have k : iS D.S (-f) (j * x)⁻¹ = iS D.S (-f) x⁻¹ := by rw [← j4 _ (j * x)⁻¹]; congr 1; rw [comm1 j x, _root_.mul_inv_rev, mul_inv_cancel_left]
        simp only [Ψ, j4, j5, this, k, logAbsDet_mul₂, l, zero_add]
      have := integral_mul_left_eq_self (μ := η) (fun x => χ x * Ψ x) j
      simp only [map_mul, j6, mul_assoc, integral_const_mul] at this
      exact (mul_eq_zero.1 (show (χ j - 1) * _ = 0 by rw [sub_mul, this, one_mul, sub_self])).resolve_left fun h => ne (Units.ext ((congrArg _ (χ'.loc_apply v y)).trans (sub_eq_zero.1 h)))
  · have o : ∀ᶠ x : G k 1 in 𝓝 1, ∀ u ∈ D.S, ‖(cp u x.2).val.det‖ = 1 := (eventually_all_finset _).2 fun u _ =>
      ((SymplecticTransfer.integralGLSubgroup_open.preimage ((SymplecticTransfer.glMap_cont (ev_cont u)).comp continuous_snd)).eventually_mem
        (show cp u (1 : G k 1).2 ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 1) by simp [one_mem])).mono fun x m => SymplecticTransfer.norm_det_K m
    filter_upwards [o] with x hx
    rw [sum_sc fun γ => Ψ (γ * x)]
    have a1 : ∀ a : kˣ, iS D.S 0 (sc a * x) * GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (e2 (sc a * x) * g) =
        (SU D.S).indicator (fun a : kˣ => GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (dk1 (a : k)) * (e2 x * g))) a := fun a => by
      rw [iS_eq, e2_mul, e2_sc, mul_assoc, indicator, ite_mul, one_mul, zero_mul]
      exact if_congr (forall₂_congr fun u m => by rw [norm_det_scalar_mul, hx u m, mul_one]; simp) rfl rfl
    have a2 : ∀ a : kˣ, iS D.S (-f) (sc a * x)⁻¹ * GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 (sc a * x) * g) =
        (PrescribedNormElements₂ D f).indicator (fun a : kˣ => GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k * dk1 (a : k)) * (e2 x * g))) a := fun a => by
      rw [iS_eq, e2_mul, e2_sc, indicator, ite_mul, one_mul, zero_mul]
      exact if_congr (forall₂_congr fun u m => by rw [norm_det_inv₂, norm_det_scalar_mul, hx u m, mul_one, inv_eq_iff_eq_inv]; simp)
        (by simp only [map_mul, mul_assoc]) rfl
    have l : ∀ a, lg (sc a * x) = lg x := fun a => by rw [logAbsDet_mul₂, @Lat.lg _ cg1 _ _ _ _ lat (sc a) ⟨_, rfl⟩, zero_add]
    simp only [Ψ, a1, a2, l]
    have s1 := (summable_subtype_iff_indicator (s := SU D.S) (f := fun a : kˣ =>
      GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (dk1 (a : k)) * (e2 x * g)))).1 (LocalWhittakerBounds₃.sum_pure D hF hW (e2 x * g)).of_norm
    have s2 := (summable_subtype_iff_indicator (s := PrescribedNormElements₂ D f) (f := fun a : kˣ =>
      GlobalWhittakerFunction D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k * dk1 (a : k)) * (e2 x * g)))).1 ((v_bd D f hF hW).1 (e2 x * g))
    rw [tsum_mul_right, s1.tsum_sub (s2.mul_left c), tsum_mul_left, ← tsum_subtype, ← tsum_subtype]
    rfl
end BaseChangeAndInduction.GL2ConverseAnalysis
namespace BaseChangeAndInduction.Cp
open BaseChangeAndInduction.GL2ConverseAnalysis AutomorphicRepresentationsGL
theorem lowB (tg : TateG) (hF : WhittakerSpanIsLocalFamily) : WhittakerSeriesLowerUnipotentInvariant := fun k _ D => by
  obtain ⟨c, f, H⟩ := uv D (fun χ u => (tg k χ u).1) (hF k D)
  refine ⟨D.S.sup fun u => (f u).toNat, fun r hr ξ hξ q hq => ?_⟩
  refine UnitaryConverseTheorem.Pif_ind (p := fun ξ => ∀ g, U D ξ (rationalToAdelicGL₄ k _ (lowerUnipotentGL2₂ q) * g) = U D ξ g) (fun W hW g => ?_) (fun g => by simp [U, LocalWhittakerBounds₃.globalWhittaker_zero])
    (fun x a y b p p' g => ?_) (fun s x a p g => by simp only [U, LocalWhittakerBounds₃.globalWhittaker_smul, tsum_mul_left] at p ⊢; rw [p]) hξ
  · rw [H W hW, H W hW]
    refine congrArg _ (tsum_congr fun a => ?_)
    rw [tV, tV, ← globalWhittakerFunction_upperUnipotent D hW.mem (q / a.1) (fun u m => ?_) (_ * g), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    · congr 3; ext1
      simp only [Units.val_mul, antidiagonal_two_val, diagOne_unit_val, upperUnipotent_val₅, lowerUnipotent_val₄]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · rw [map_div₀, norm_div, a.2 u m, div_le_one (zpow_pos (SymplecticTransfer.residueCard_pos₃ u) _)]
      refine ((vle_iff _ r).1 (hq u m)).trans (zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ u).le ?_)
      have := (Finset.le_sup (f := fun u => (f u).toNat) m).trans hr
      omega
  · have s := fun ξ h g => ((LocalWhittakerBounds₃.conv_of D (hF k D) (ξ := ξ) h).1 g).of_norm
    simp only [U, LocalWhittakerBounds₃.globalWhittaker_add] at p p' ⊢
    rw [(s x a _).tsum_add (s y b _), (s x a _).tsum_add (s y b _), p, p']
end BaseChangeAndInduction.Cp
end
end

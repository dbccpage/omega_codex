import Gln.Functoriality.SmallRank.Parts.Part04
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
namespace PairAlgebraIrreducibility
variable {n : ℕ}
theorem rightTranslate_one₇ (f : Fn n) : rt 1 f = f := by funext g; simp [rt]
theorem rightTranslate_rightTranslate₆ (x y : Gc n) (f : Fn n) : rt x (rt y f) = rt (x * y) f := by funext g; simp [rt, mul_assoc]
theorem rightTranslate_smul₃ (x : Gc n) (c : ℂ) (f : Fn n) : rt x (c • f) = c • rt x f := rfl
theorem lowerSection_rightTranslate {χ : Fin n → ℂ → ℂ} {f : Fn n} (h : IsLowerBorelSection χ f) (x : Gc n) : IsLowerBorelSection χ (rt x f) :=
  ⟨h.1.comp (continuous_id.mul continuous_const), fun b g hb => by
    show f (b * g * x) = _ * f (g * x)
    rw [mul_assoc]; exact h.2 b (g * x) hb⟩
theorem integrable_mul_on_KK {f h : Fn n} (hf : Continuous f) (hh : Continuous h) :
    Integrable (fun k : MaximalCompactGL ℂ n => f k * h k) (hm (MaximalCompactGL ℂ n)) := by
  have c : Continuous fun k : MaximalCompactGL ℂ n => f k * h k :=
    (hf.comp continuous_subtype_val).mul (hh.comp continuous_subtype_val)
  exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem compactPairing_zero_right (f : Fn n) : pr f 0 = 0 := by simp [pr]
theorem pr_zero_left₂ (f : Fn n) : pr 0 f = 0 := by simp [pr]
theorem compactPairing_sum_right {R : ℕ} (f : Fn n) (hf : Continuous f) (h : Fin R → Fn n) (hh : ∀ a, Continuous (h a)) (c : Fin R → ℂ) :
    pr f (∑ a, c a • h a) = ∑ a, c a * pr f (h a) := by
  unfold pr
  have e : ∀ k : MaximalCompactGL ℂ n, f k * (∑ a, c a • h a) k = ∑ a, c a * (f k * h a k) := fun k => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun a _ => (integrable_mul_on_KK hf (hh a)).const_mul _]
  exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
theorem whittakerPairing_zero_left (W' : Fn n) : bt 0 W' = 0 := by cases n <;> simp [bt]
theorem whittakerPairing_smul_right (W W' : Fn n) (c : ℂ) : bt W (c • W') = c * bt W W' := by
  cases n with
  | zero => simp only [bt, Pi.smul_apply, smul_eq_mul]; ring
  | succ n =>
    simp only [bt, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun h => by ring)
theorem weakWhittaker_of_whittaker {b : Bool} {α : ℝ} {W : Fn n} (h : WhittakerWithSharpGauge b α W) : Wh0 b α W :=
  ⟨h.cont, h.ne, fun ε e => h.bd ε e 0⟩
theorem whittaker_gauge_neg {b : Bool} {α : ℝ} {W : Fn n} (h : WhittakerWithSharpGauge b α W) : WhittakerWithSharpGauge b α (-W) :=
  ⟨h.cont.neg, fun u hu g => by simp [h.ne u hu g], fun ε e N => by
    obtain ⟨C, hC⟩ := h.bd ε e N
    exact ⟨C, fun g => by simpa using hC g⟩⟩
theorem small_exponents_neg {α : ℝ} {μ : ℕ → ℂ} (h : Sm α μ n) : Sm α (-μ) n := by simpa [Sm] using h
theorem lsec_sum_smul {χ : Fin n → ℂ → ℂ} {R : ℕ} (h : Fin R → Fn n) (c : Fin R → ℂ) (hh : ∀ a, IsLowerBorelSection χ (h a)) :
    IsLowerBorelSection χ (∑ a, c a • h a) := by
  refine ⟨?_, fun b g hb => ?_⟩
  · have e : (∑ a, c a • h a) = fun g => ∑ a, c a * h a g := by funext g; simp
    rw [e]; exact continuous_finsetSum _ fun a _ => continuous_const.mul (hh a).1
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hh a).2 b g hb]; ring
theorem polynomialOnCompact_sum_smul {R d : ℕ} (h : Fin R → Fn n) (c : Fin R → ℂ) (hh : ∀ a, PK d (h a)) : PK d (∑ a, c a • h a) := by
  choose p hp hq using hh
  refine ⟨∑ a, c a • p a, ?_, fun k hk => ?_⟩
  · exact MvPolynomial.totalDegree_finsetSum_le fun a _ => (MvPolynomial.totalDegree_smul_le _ _).trans (hp a)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hq _ k hk, ev, map_sum, MvPolynomial.smul_eval]
theorem pk_of_le_degree {d e : ℕ} (h : d ≤ e) {f : Fn n} (hf : PK d f) : PK e f := by
  obtain ⟨p, hp, hq⟩ := hf; exact ⟨p, hp.trans h, hq⟩
def ph (j : ℤ) (z : ℂ) : ℂ := if 0 ≤ j then z ^ j.toNat else conj z ^ (-j).toNat
theorem continuous_phase₂ (j : ℤ) : Continuous (ph j) := by
  unfold ph; split_ifs
  · fun_prop
  · exact (Complex.continuous_conj).pow _
theorem phase_one (j : ℤ) : ph j 1 = 1 := by unfold ph; split_ifs <;> simp
theorem phase_mul_of_norm_eq_one (j : ℤ) {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) : ph j (z * w) = z ^ j * ph j w := by
  have z0 : z ≠ 0 := by intro h; simp [h] at hz
  unfold ph; split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [mul_pow]
  · have hc : conj z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩
    subst hm
    simp [mul_pow, hc, _root_.zpow_neg]
theorem ent_cont (a c : Fin n) : Continuous fun g : Gc n => g.val a c :=
  (continuous_id.matrix_elem a c).comp Units.continuous_val
theorem ex_nz (hK : KP) (l : ℕ → ℤ) (μ : ℕ → ℂ) (n : ℕ) : ∃ h : Fn n, E l μ h ∧ h ≠ 0 := by
  obtain ⟨-, -, -, hk⟩ := hK n
  obtain ⟨-, -, c3, c4, -, -⟩ := hk (-l) (-μ)
  let F : Fn n := fun g => ∏ a : Fin n, ph (-(l a)) (g.val a a)
  have Fc : Continuous F := continuous_finsetProd _ fun a _ => (continuous_phase₂ _).comp (ent_cont a a)
  have Fe : ∀ t ∈ MaximalCompactGL ℂ n, t.val.IsDiag → ∀ k ∈ MaximalCompactGL ℂ n, F (t * k) = (∏ a, chs (-l) (-μ) n a (t.val a a)) * F k := by
    intro t ht hd k hk
    have ht' : t.valᴴ * t.val = 1 := Loc.mem_unitaryMaximalCompact.1 ht
    have n1 : ∀ a, ‖t.val a a‖ = 1 := fun a => by
      have e := congrFun (congrFun ht' a) a
      rw [Matrix.mul_apply, Finset.sum_eq_single a (fun c _ hc => by
        simp [hd hc]) (by simp)] at e
      simp only [conjTranspose_apply, Matrix.one_apply_eq] at e
      have e2 : (‖t.val a a‖ : ℂ) ^ 2 = 1 := by
        rw [← Complex.conj_mul']
        simpa using e
      have e3 : ‖t.val a a‖ ^ 2 = 1 := by exact_mod_cast e2
      nlinarith [norm_nonneg (t.val a a), sq_nonneg (‖t.val a a‖ - 1)]
    have e1 : ∀ a, (t * k).val a a = t.val a a * k.val a a := fun a => by
      rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a (fun c _ hc => by simp [hd hc.symm]) (by simp)]
    simp only [F]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [e1, phase_mul_of_norm_eq_one _ (n1 a)]
    simp [chs, chC, n1 a]
  obtain ⟨f, hf, hfk⟩ := c4 F Fc Fe
  have f1 : f 1 = 1 := by
    rw [hfk 1 (one_mem _)]; simp [F, phase_one]
  by_contra hno
  push Not at hno
  have : f = 0 := c3 f hf fun h hh => by
    rw [neg_neg, neg_neg] at hh
    rw [hno h hh, compactPairing_zero_right]
  rw [this] at f1; simp at f1
variable {b : Bool} {l : ℕ → ℤ} {μ : ℕ → ℂ} {α : ℝ}
theorem c_a (hK : KP) (hP : PI) (hS : Span) (hs : Sm α μ n) {u : Fn n × Fn n} (hu : u ∈ S b l μ n) (hE : E l μ u.1)
    (h0 : u.2 = 0) : u.1 = 0 := by
  obtain ⟨c, hc, hp⟩ := hP n
  obtain ⟨-, -, -, hk⟩ := hK n
  refine (hk l μ).2.2.1 u.1 hE.1 fun h hh => ?_
  obtain ⟨W, hW⟩ := hS (!b) (-l) (-μ) α n (small_exponents_neg hs) h hh
  have := hp b l μ α hs u hu (h, W) hW 1 1
  simpa [rightTranslate_one₇, h0, whittakerPairing_zero_left] using this
theorem c_nz (hK : KP) (hP : PI) (hS : Span) (b : Bool) (l : ℕ → ℤ) (hs : Sm α μ n) : ∃ u ∈ S b l μ n, u.2 ≠ 0 := by
  obtain ⟨f, hf, h0⟩ := ex_nz hK l μ n
  obtain ⟨W, hW⟩ := hS b l μ α n hs f hf
  exact ⟨(f, W), hW, fun e => h0 (c_a hK hP hS hs hW hf e)⟩
theorem c_b (hK : KP) (hB : SB) (hP : PI) (hV : Van) (hS : Span) (hs : Sm α μ n) {u : Fn n × Fn n} (hu : u ∈ S b l μ n)
    (h0 : u.1 = 0) : u.2 = 0 := by
  obtain ⟨c, hc, hp⟩ := hP n
  obtain ⟨u', hu', hne⟩ := c_nz hK hP hS (!b) (-l) (small_exponents_neg hs)
  have w1 := (hB b l μ α n hs u hu).2.1
  have w2 := (hB (!b) (-l) (-μ) α n (small_exponents_neg hs) u' hu').2.1
  have hz : ∀ x y, ∑ i : Fin 1, bt (rt y ((fun _ => u.2) i)) (rt x ((fun _ => u'.2) i)) = 0 := fun x y => by
    have := hp b l μ α hs u hu u' hu' x y
    have e : pr (rt y u.1) (rt x u'.1) = 0 := by rw [h0]; exact pr_zero_left₂ _
    rw [e] at this
    simpa [hc] using this.symm
  have := hV n 1 b α (fun _ => u.2) (fun _ => u'.2) hs.1 hs.2.1 (fun _ => ⟨weakWhittaker_of_whittaker w1, w2⟩) hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  funext y
  have e : u.2 y * u'.2 x = 0 := by simpa using this x y
  exact (mul_eq_zero.1 e).resolve_right hx
theorem c_w (hK : KP) (hB : SB) (hP : PI) (hV : Van) (hS : Span) (hs : Sm α μ n) (F V : Fn n) (c : ℂ) (hF : E l μ F) (hW : Wh0 b α V)
    (hc : ∀ u ∈ S b l μ n, ∀ u' ∈ S (!b) (-l) (-μ) n, ∀ x y, pr (rt y u.1) (rt x u'.1) = c * bt (rt y u.2) (rt x u'.2)) (c0 : c ≠ 0)
    (hFV : ∀ u' ∈ S (!b) (-l) (-μ) n, ∀ x y, pr (rt y F) (rt x u'.1) = c * bt (rt y V) (rt x u'.2)) : (F, V) ∈ S b l μ n := by
  obtain ⟨V₁, h1⟩ := hS b l μ α n hs F hF
  obtain ⟨u', hu', hne⟩ := c_nz hK hP hS (!b) (-l) (small_exponents_neg hs)
  have w1 := (hB b l μ α n hs _ h1).2.1
  have w2 := (hB (!b) (-l) (-μ) α n (small_exponents_neg hs) u' hu').2.1
  have hz : ∀ x y, ∑ i : Fin 2, bt (rt y ((![V, V₁] : Fin 2 → Fn n) i)) (rt x ((![u'.2, -u'.2] : Fin 2 → Fn n) i)) = 0 := fun x y => by
    have a1 := hc _ h1 u' hu' x y
    have a2 := hFV u' hu' x y
    have e : rt x (-u'.2) = (-1 : ℂ) • rt x u'.2 := by funext g; simp [rt]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e, whittakerPairing_smul_right]
    have : c * bt (rt y V) (rt x u'.2) = c * bt (rt y V₁) (rt x u'.2) := a2.symm.trans a1
    rw [mul_left_cancel₀ c0 this]; ring
  have := hV n 2 b α _ _ hs.1 hs.2.1 (fun i => by
    refine ⟨?_, ?_⟩
    · fin_cases i
      · exact hW
      · exact weakWhittaker_of_whittaker w1
    · fin_cases i
      · exact w2
      · exact whittaker_gauge_neg w2) hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have eV : V = V₁ := by
    funext y
    have e := this x y
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply] at e
    have : (V y - V₁ y) * u'.2 x = 0 := by linear_combination e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hx)
  rw [eV]; exact h1
end PairAlgebraIrreducibility
end CyclicBaseChange.I
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
namespace PairAlgebraIrreducibility
variable {n : ℕ}
theorem em_c : Continuous (em : Gc n → Gc (n + 1)) :=
  have c : Continuous fun g : Matrix (Fin n) (Fin n) ℂ => LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (n + 1) g := by unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix; fun_prop
  Units.continuous_iff.2 ⟨c.comp Units.continuous_val, c.comp Units.continuous_coe_inv⟩
theorem continuous_hM : Continuous (hM : Gc n → ℝ) := by
  unfold hM
  exact (continuous_const.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (ent_cont i j).norm)).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ((ent_cont i j).comp continuous_inv).norm)
theorem gg_nonneg₂ (β : ℝ) (N : ℕ) (g : Gc n) : 0 ≤ gg β N g := ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals.gauge_nonneg_gl β N g
theorem k_bd {p : MaximalCompactGL ℂ n → ℂ} (h : Continuous p) : ∃ P : ℝ, 0 ≤ P ∧ ∀ k, ‖p k‖ ≤ P := by
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ h.continuousOn
  exact ⟨|B|, abs_nonneg _, fun k => (hB k (mem_univ _)).trans (le_abs_self _)⟩
theorem gauge_bound_right_translate (hG : GT2) {W : Fn n} {C β : ℝ} {N : ℕ} (hβ : 0 ≤ β) (hW : ∀ g, ‖W g‖ ≤ C * gg β N g)
    (τ : MaximalCompactGL ℂ n → Gc n) (hτ : Continuous τ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ g k, ‖W (g * τ k)‖ ≤ D * gg β N g := by
  obtain ⟨C1, r, h1⟩ := hG.1 n β N hβ
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
    (f := fun k => hM (τ k) ^ r) ((continuous_hM.comp hτ).pow r).continuousOn
  refine ⟨|C| * (|C1| * |B|), by positivity, fun g k => ?_⟩
  have g0 := gg_nonneg₂ β N g
  have g1 := gg_nonneg₂ β N (g * τ k)
  have hb : C1 * hM (τ k) ^ r ≤ |C1| * |B| := by
    have t := hB k (mem_univ _)
    rw [Real.norm_eq_abs] at t
    calc C1 * hM (τ k) ^ r ≤ |C1 * hM (τ k) ^ r| := le_abs_self _
      _ = |C1| * |hM (τ k) ^ r| := abs_mul _ _
      _ ≤ |C1| * |B| := mul_le_mul_of_nonneg_left (t.trans (le_abs_self _)) (abs_nonneg _)
  calc ‖W (g * τ k)‖ ≤ C * gg β N (g * τ k) := hW _
    _ ≤ |C| * gg β N (g * τ k) := by gcongr; exact le_abs_self _
    _ ≤ |C| * (C1 * hM (τ k) ^ r * gg β N g) := by gcongr; exact h1 g _
    _ ≤ |C| * (|C1| * |B| * gg β N g) := by gcongr
    _ = _ := by ring
theorem continuous_compactAverage {p f : Fn n} (hp : Continuous p) (hf : Continuous f) : Continuous (av p f) := by
  have c : Continuous (Function.uncurry fun (g : Gc n) (k : MaximalCompactGL ℂ n) => p k * f (g * k)) :=
    (hp.comp (continuous_subtype_val.comp continuous_snd)).mul
      (hf.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))
  have := continuous_parametric_integral_of_continuous (μ := hm (MaximalCompactGL ℂ n)) c (isCompact_univ)
  have e : av p f = fun x => ∫ y : MaximalCompactGL ℂ n, p y * f (x * y) ∂hm _ := rfl
  rw [e]; simpa using this
theorem lsec_av_of_continuous {χ : Fin n → ℂ → ℂ} {p f : Fn n} (hp : Continuous p) (hf : IsLowerBorelSection χ f) : IsLowerBorelSection χ (av p f) :=
  ⟨continuous_compactAverage hp hf.1, fun b g hb => by
    simp only [av]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only
    rw [mul_assoc, hf.2 b _ hb]; ring⟩
theorem unipotentEquivariant_rightTranslate {b : Bool} {W : Fn n} (h : IsUnipotentEquivariant b W) (x : Gc n) : IsUnipotentEquivariant b (rt x W) := fun u hu g => by
  show W (u * g * x) = _ * W (g * x)
  rw [mul_assoc]; exact h u hu _
theorem unipotentEquivariant_compactAverage {b : Bool} {p W : Fn n} (h : IsUnipotentEquivariant b W) : IsUnipotentEquivariant b (av p W) := fun u hu g => by
  simp only [av]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only
  rw [mul_assoc, h u hu]; ring
theorem weakWhittaker_compactAverage_rightTranslate (hG : GT2) {b : Bool} {α : ℝ} {W p : Fn n} (hW : WhittakerWithSharpGauge b α W) (hα : 0 ≤ α) (hp : Continuous p) (x : Gc n) :
    Wh0 b α (av p (rt x W)) := by
  refine ⟨continuous_compactAverage hp (hW.cont.comp (continuous_id.mul continuous_const)), unipotentEquivariant_compactAverage (unipotentEquivariant_rightTranslate hW.ne x), fun ε e => ?_⟩
  obtain ⟨C, hC⟩ := hW.bd ε e 0
  obtain ⟨D, hD0, hD⟩ := gauge_bound_right_translate hG (by linarith : 0 ≤ α + ε) hC (fun k => k.1 * x) (continuous_subtype_val.mul continuous_const)
  obtain ⟨P, hP0, hP⟩ := k_bd (hp.comp continuous_subtype_val)
  refine ⟨P * D, fun g => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := hm (MaximalCompactGL ℂ n)) (f := fun k : MaximalCompactGL ℂ n => p k * rt x W (g * k))
    (C := P * D * gg (α + ε) 0 g) (.of_forall fun k => by
      rw [norm_mul, mul_assoc]
      have t : ‖rt x W (g * k)‖ ≤ D * gg (α + ε) 0 g := by
        have := hD g k
        simpa [rt, mul_assoc] using this
      exact mul_le_mul (hP k) t (norm_nonneg _) hP0)
  simpa [av] using this
theorem pr_rt_av_eq_integral {p f h : Fn n} (hp : Continuous p) (hf : Continuous f) (hh : Continuous h) (x y : Gc n) :
    pr (rt y (av p (rt x f))) h = ∫ k : MaximalCompactGL ℂ n, p k * pr (rt (y * k.1 * x) f) h ∂hm _ := by
  unfold pr
  have e1 : ∀ k' : MaximalCompactGL ℂ n, rt y (av p (rt x f)) k' * h k' = ∫ k : MaximalCompactGL ℂ n, p k * f (k'.1 * (y * k.1 * x)) * h k' ∂hm _ := fun k' => by
    show (∫ k : MaximalCompactGL ℂ n, p k * f (k'.1 * y * k.1 * x) ∂hm _) * h k' = _
    rw [← integral_mul_const]
    simp only [mul_assoc]
  simp only [e1]
  rw [integral_integral_swap]
  · refine integral_congr_ae (.of_forall fun k => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun k' => ?_)
    simp only [rt, mul_assoc]
  · have c : Continuous (Function.uncurry fun (k' k : MaximalCompactGL ℂ n) => p k * f (k'.1 * (y * k.1 * x)) * h k') := by
      have s1 : Continuous fun q : MaximalCompactGL ℂ n × MaximalCompactGL ℂ n => (q.1 : Gc n) := continuous_subtype_val.comp continuous_fst
      have s2 : Continuous fun q : MaximalCompactGL ℂ n × MaximalCompactGL ℂ n => (q.2 : Gc n) := continuous_subtype_val.comp continuous_snd
      exact ((hp.comp s2).mul (hf.comp (s1.mul ((continuous_const.mul s2).mul continuous_const)))).mul (hh.comp s1)
    exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem bt_rt_av_eq_integral (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (hG : GT2) {b b' : Bool} {α : ℝ} {W w p : Fn n} (hW : WhittakerWithSharpGauge b α W) (hw : WhittakerWithSharpGauge b' α w) (h0 : 0 ≤ α) (h1 : α < 1 / 2)
    (hp : Continuous p) (x x' y : Gc n) :
    bt (rt y (av p (rt x W))) (rt x' w) = ∫ k : MaximalCompactGL ℂ n, p k * bt (rt (y * k.1 * x) W) (rt x' w) ∂hm _ := by
  cases n with
  | zero =>
    show (∫ k : MaximalCompactGL ℂ 0, p k * W (1 * y * k.1 * x) ∂hm _) * w (1 * x') = ∫ k : MaximalCompactGL ℂ 0, p k * (W (1 * (y * k.1 * x)) * w (1 * x')) ∂hm _
    rw [← integral_mul_const]
    simp only [mul_assoc]
  | succ n =>
    obtain ⟨ε, e, hε⟩ : ∃ ε > (0 : ℝ), 2 * (α + ε) < 1 := ⟨(1 / 2 - α) / 2, by linarith, by linarith⟩
    have hβ : 0 ≤ α + ε := by linarith
    obtain ⟨N, -, hi⟩ := hG.2 n (n + 1) (Nat.lt_succ_self n) (α + ε) (α + ε) 1 hβ hβ (by linarith)
    have ex : 2 * ((1 : ℝ) - (((n + 1 : ℕ) : ℝ) - n)) = 0 := by push_cast; ring
    simp only [ex, Real.rpow_zero, mul_one] at hi
    have hi' : Integrable (fun t : Gc n => gg (α + ε) N (em t) * gg (α + ε) 0 (em t)) (νS ℂ n) := hi
    obtain ⟨C1, c1⟩ := hW.bd ε e N
    obtain ⟨C2, c2⟩ := hw.bd ε e 0
    obtain ⟨D1, d10, d1⟩ := gauge_bound_right_translate hG hβ c1 (fun k => y * k.1 * x) ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    obtain ⟨D2, d20, d2⟩ := gauge_bound_right_translate hG hβ c2 (fun _ => x') continuous_const
    obtain ⟨P, hP0, hP⟩ := k_bd (hp.comp continuous_subtype_val)
    have : SFinite (νS ℂ n) := (hI ℂ n).1
    have e1 : ∀ h : Gc n, rt y (av p (rt x W)) (em h) * rt x' w (em h) =
        ∫ k : MaximalCompactGL ℂ (n + 1), p k * W (em h * (y * k.1 * x)) * w (em h * x') ∂hm _ := fun h => by
      show (∫ k : MaximalCompactGL ℂ (n + 1), p k * W (em h * y * k.1 * x) ∂hm _) * w (em h * x') = _
      rw [← integral_mul_const]
      simp only [mul_assoc]
    simp only [bt, e1]
    rw [integral_integral_swap]
    · refine integral_congr_ae (.of_forall fun k => ?_)
      simp only
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun h => ?_)
      simp only [rt, mul_assoc]
    · have s1 : Continuous fun q : Gc n × MaximalCompactGL ℂ (n + 1) => em q.1 := em_c.comp continuous_fst
      have s2 : Continuous fun q : Gc n × MaximalCompactGL ℂ (n + 1) => (q.2 : Gc (n + 1)) := continuous_subtype_val.comp continuous_snd
      have c : Continuous (Function.uncurry fun (h : Gc n) (k : MaximalCompactGL ℂ (n + 1)) => p k * W (em h * (y * k.1 * x)) * w (em h * x')) :=
        ((hp.comp s2).mul (hW.cont.comp (s1.mul ((continuous_const.mul s2).mul continuous_const)))).mul
          (hw.cont.comp (s1.mul continuous_const))
      refine Integrable.mono' ((hi'.const_mul (P * (D1 * D2))).comp_fst (hm (MaximalCompactGL ℂ (n + 1)))) c.aestronglyMeasurable (.of_forall fun q => ?_)
      simp only [Function.uncurry]
      rw [norm_mul, norm_mul]
      have a : ‖p q.2.1‖ ≤ P := hP q.2
      have b1 : ‖W (em q.1 * (y * q.2.1 * x))‖ ≤ D1 * gg (α + ε) N (em q.1) := d1 _ _
      have b2 : ‖w (em q.1 * x')‖ ≤ D2 * gg (α + ε) 0 (em q.1) := d2 _ q.2
      have g1 := gg_nonneg₂ (α + ε) N (em q.1)
      have g2 := gg_nonneg₂ (α + ε) 0 (em q.1)
      calc ‖p q.2‖ * ‖W (em q.1 * (y * q.2.1 * x))‖ * ‖w (em q.1 * x')‖
          ≤ P * (D1 * gg (α + ε) N (em q.1)) * (D2 * gg (α + ε) 0 (em q.1)) := by gcongr
        _ = _ := by ring
variable {b : Bool} {l : ℕ → ℤ} {μ : ℕ → ℂ} {α : ℝ}
theorem compactAverage_rightTranslate_mem_pairSpace (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (hK : KP) (hB : SB) (hG : GT2) (hP : PI) (hV : Van) (hS : Span) (hs : Sm α μ n)
    {u : Fn n × Fn n} (hu : u ∈ S b l μ n) {p : Fn n} {d : ℕ} (x : Gc n) (hpd : PK d p) (hp : Continuous p) :
    (av p (rt x u.1), av p (rt x u.2)) ∈ S b l μ n := by
  obtain ⟨c, hc, hpi⟩ := hP n
  have hE := hB b l μ α n hs u hu
  have hf := lowerSection_rightTranslate hE.1.1 x
  refine c_w hK hB hP hV hS hs _ _ c ⟨lsec_av_of_continuous hp hf, d, (hK n).2.2.1 d p _ hpd hf.1⟩ (weakWhittaker_compactAverage_rightTranslate hG hE.2.1 hs.1 hp x)
    (hpi b l μ α hs) hc fun u' hu' x' y => ?_
  have hE' := hB (!b) (-l) (-μ) α n (small_exponents_neg hs) u' hu'
  rw [pr_rt_av_eq_integral hp hE.1.1.1 (lowerSection_rightTranslate hE'.1.1 x').1, bt_rt_av_eq_integral hI hG hE.2.1 hE'.2.1 hs.1 hs.2.1 hp, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only
  rw [hpi b l μ α hs u hu u' hu' x' (y * k.1 * x)]; ring
end PairAlgebraIrreducibility
end CyclicBaseChange.I
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
namespace PairAlgebraIrreducibility
variable {n : ℕ} {b : Bool} {l : ℕ → ℤ} {μ : ℕ → ℂ} {α : ℝ}
theorem c_ind (b : Bool) (hK : KP) (hB : SB) (hP : PI) (hV : Van) (hS : Span) (hs : Sm α μ n) (r : ℕ) (f h : Fin r → Fn n)
    (hl : LinearIndependent ℂ f) (hE : ∀ i, E l μ (f i) ∧ E (-l) (-μ) (h i))
    (h0 : ∀ x, ∑ i, pr (rt x (f i)) (h i) = 0) : ∀ i, h i = 0 := by
  obtain ⟨c, hc, hpi⟩ := hP n
  have hk := ((hK n).2.2.2 l μ).2.1
  choose W hW using fun i => hS b l μ α n hs (f i) (hE i).1
  choose W' hW' using fun i => hS (!b) (-l) (-μ) α n (small_exponents_neg hs) (h i) (hE i).2
  have w1 := fun i => (hB b l μ α n hs _ (hW i)).2.1
  have w2 := fun i => (hB (!b) (-l) (-μ) α n (small_exponents_neg hs) _ (hW' i)).2.1
  have hz : ∀ x y, ∑ i, bt (rt y (W i)) (rt x (W' i)) = 0 := fun x y => by
    have e : ∀ i, pr (rt y (f i)) (rt x (h i)) = pr (rt (x⁻¹ * y) (f i)) (h i) := fun i => by
      have := hk (rt (x⁻¹ * y) (f i)) (h i) (lowerSection_rightTranslate (hE i).1.1 _) (hE i).2.1 x
      rw [rightTranslate_rightTranslate₆, mul_inv_cancel_left] at this; exact this
    have t : c * ∑ i, bt (rt y (W i)) (rt x (W' i)) = 0 := by
      rw [Finset.mul_sum, ← h0 (x⁻¹ * y)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e i]; exact (hpi b l μ α hs _ (hW i) _ (hW' i) x y).symm
    exact (mul_eq_zero.1 t).resolve_left hc
  have hv := hV n r b α W W' hs.1 hs.2.1 (fun i => ⟨weakWhittaker_of_whittaker (w1 i), w2 i⟩) hz
  have hWl : LinearIndependent ℂ W := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have m : (∑ i, a i • ((f i, W i) : Fn n × Fn n)) ∈ S b l μ n :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hW i)
    have e2 : (∑ i, a i • ((f i, W i) : Fn n × Fn n)).2 = 0 := by simpa [Prod.snd_sum] using ha
    have e1 := c_a hK hP hS hs m (hB b l μ α n hs _ m).1 e2
    have e1' : ∑ i, a i • f i = 0 := by simpa [Prod.fst_sum] using e1
    exact Fintype.linearIndependent_iff.1 hl a e1' i
  intro i
  have z : W' i = 0 := by
    funext x
    exact Fintype.linearIndependent_iff.1 hWl (fun j => W' j x) (by funext y; simpa [mul_comm] using hv x y) i
  exact c_a hK hP hS (small_exponents_neg hs) (hW' i) (hB (!b) (-l) (-μ) α n (small_exponents_neg hs) _ (hW' i)).1 z
theorem span_fin {ι V : Type} [AddCommGroup V] [Module ℂ V] (T : ι → V) {t : V} (h : t ∈ Submodule.span ℂ (range T)) :
    ∃ (q : ℕ) (c : Fin q → ℂ) (y : Fin q → ι), t = ∑ j, c j • T (y j) := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h
  let e := c.support.equivFin
  refine ⟨c.support.card, fun j => c (e.symm j).1, fun j => (e.symm j).1, ?_⟩
  rw [Equiv.sum_comp e.symm (fun i : c.support => c i.1 • T i.1), Finset.sum_coe_sort c.support (fun i => c i • T i)]
  rfl
theorem c_last (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (hK : KP) (hB : SB) (hG : GT2) (hP : PI) (hV : Van) (hS : Span) (hs : Sm α μ n) (r : ℕ)
    (u v : Fin r → Fn n × Fn n) (hl : LinearIndependent ℂ u) (hu : ∀ i, u i ∈ S b l μ n ∧ v i ∈ S b l μ n) :
    ∃ (p : Fn n) (d q : ℕ) (c : Fin q → ℂ) (x : Fin q → Gc n), PK d p ∧ Continuous p ∧
      ∀ i, (v i).2 = ∑ j, c j • av p (rt (x j) (u i).2) := by
  have hEu := fun i => (hB b l μ α n hs _ (hu i).1).1
  have hEv := fun i => (hB b l μ α n hs _ (hu i).2).1
  choose dv hdv using fun i => (hEv i).2
  obtain ⟨d, hd⟩ : ∃ d, ∀ i, dv i ≤ d := ⟨∑ i, dv i, fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  obtain ⟨p, hpd, hpc, -, hpr⟩ := (hK n).2.1 d
  obtain ⟨R, e, h, heh, hdec⟩ := ((hK n).2.2.2 l μ).2.2.2.2.1 d
  have hc : ∀ a, Continuous (h a) := fun a => (heh a).2.2.1.1.1
  let T : Gc n → (Fin r × Fin R → ℂ) := fun x ia => pr (rt x (u ia.1).1) (h ia.2)
  let t : Fin r × Fin R → ℂ := fun ia => pr (v ia.1).1 (h ia.2)
  have hl1 : LinearIndependent ℂ fun i => (u i).1 := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have m : (∑ i, a i • u i) ∈ S b l μ n := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i).1
    have e1 : (∑ i, a i • u i).1 = 0 := by simpa [Prod.fst_sum] using ha
    have e2 := c_b hK hB hP hV hS hs m e1
    exact Fintype.linearIndependent_iff.1 hl a (Prod.ext e1 e2) i
  have ht : t ∈ Submodule.span ℂ (range T) := by
    by_contra hn
    obtain ⟨φ, hφ2, hφ1⟩ := Submodule.exists_le_ker_of_notMem hn
    let la : Fin r × Fin R → ℂ := fun ia => φ (Pi.single ia 1)
    have hφ : ∀ z, φ z = ∑ ia, z ia * la ia := fun z => by
      have := LinearMap.pi_apply_eq_sum_univ φ z
      rw [this]
      refine Finset.sum_congr rfl fun ia _ => ?_
      simp only [la, smul_eq_mul]
      congr 2
      funext j; simp [Pi.single_apply, eq_comm]
    let h' : Fin r → Fn n := fun i => ∑ a, la (i, a) • h a
    have hE' : ∀ i, E (-l) (-μ) (h' i) := fun i =>
      ⟨lsec_sum_smul _ _ fun a => (heh a).2.2.1.1, d, polynomialOnCompact_sum_smul _ _ fun a => (heh a).2.2.2⟩
    have key : ∀ (f : Fin r → Fn n), (∀ i, Continuous (f i)) → ∑ i, pr (f i) (h' i) = φ fun ia => pr (f ia.1) (h ia.2) := fun f hf => by
      rw [hφ, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [h']
      rw [compactPairing_sum_right _ (hf i) _ hc]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have z := c_ind b hK hB hP hV hS hs r (fun i => (u i).1) h' hl1 (fun i => ⟨hEu i, hE' i⟩) fun x => by
      rw [key _ fun i => (lowerSection_rightTranslate (hEu i).1 x).1]
      exact LinearMap.mem_ker.1 (hφ1 (Submodule.subset_span ⟨x, rfl⟩))
    apply hφ2
    have := key (fun i => (v i).1) fun i => (hEv i).1.1
    rw [← show (φ fun ia => pr (v ia.1).1 (h ia.2)) = φ t from rfl, ← this]
    simp [z, compactPairing_zero_right]
  obtain ⟨q, c, x, hx⟩ := span_fin T ht
  refine ⟨p, d, q, c, x, hpd, hpc, fun i => ?_⟩
  have hA : ∀ j, av p (rt (x j) (u i).1) = ∑ a, T (x j) (i, a) • e a := fun j => by
    have f1 := lowerSection_rightTranslate (hEu i).1 (x j)
    have := hdec _ (lsec_av_of_continuous hpc f1) ((hK n).2.2.1 d p _ hpd f1.1)
    rw [this]
    exact Finset.sum_congr rfl fun a _ => by rw [hpr _ _ f1.1 (hc a) (heh a).2.2.2]
  have hv1 : (v i).1 = ∑ a, t (i, a) • e a := hdec _ (hEv i).1 (pk_of_le_degree (hd i) (hdv i))
  let w : Fn n × Fn n := ∑ j, c j • (av p (rt (x j) (u i).1), av p (rt (x j) (u i).2))
  have wm : w ∈ S b l μ n := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (compactAverage_rightTranslate_mem_pairSpace hI hK hB hG hP hV hS hs (hu i).1 (x j) hpd hpc)
  have w1 : w.1 = (v i).1 := by
    have e0 : w.1 = ∑ j, c j • av p (rt (x j) (u i).1) := by simp [w, Prod.fst_sum]
    rw [e0, hv1]
    simp only [hA, hx, Finset.smul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  have zm : v i - w ∈ S b l μ n := Submodule.sub_mem _ (hu i).2 wm
  have z2 := c_b hK hB hP hV hS hs zm (by simp [w1])
  have e0 : w.2 = ∑ j, c j • av p (rt (x j) (u i).2) := by simp [w, Prod.snd_sum]
  rw [← e0]
  simpa [sub_eq_zero] using z2
end PairAlgebraIrreducibility
end CyclicBaseChange.I
end
end
section
noncomputable section
namespace CyclicBaseChange.I
open PairAlgebraIrreducibility
theorem irr (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (hK : KP) (hB : SB) (hG : GT2) (hP : PI) (hV : Van) (hS : Span) : Irr :=
  fun b l μ α n hs => ⟨fun u hu => ⟨fun h => c_b hK hB hP hV hS hs hu h,
      fun h => c_a hK hP hS hs hu (hB b l μ α n hs u hu).1 h⟩,
    c_nz hK hP hS b l hs,
    fun F V c hF hW hc c0 h => c_w hK hB hP hV hS hs F V c hF hW hc c0 h,
    fun u hu p d x hpd hp => compactAverage_rightTranslate_mem_pairSpace hI hK hB hG hP hV hS hs hu x hpd hp,
    fun r f h hl hE h0 => c_ind b hK hB hP hV hS hs r f h hl hE h0,
    fun r u v hl hu => c_last hI hK hB hG hP hV hS hs r u v hl hu⟩
end CyclicBaseChange.I
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal FourierTransform
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I
namespace NRAIPg
open ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {ι : Type} [Fintype ι]
theorem dkC : dk ℂ = 2 := Complex.finrank_real_complex
def UnnormalisedFourierTransform (b : Bool) (f : (ι → ℂ) → ℂ) (η : ι → ℂ) : ℂ := ∫ y, f y * ps b (η ⬝ᵥ y)
theorem ft_eq_two_pow_mul_Fy (b : Bool) (f : (ι → ℂ) → ℂ) : ft b f = fun η => (2 : ℂ) ^ Fintype.card ι * UnnormalisedFourierTransform b f η := by
  funext η
  simp only [ft, UnnormalisedFourierTransform, dkC, Nat.cast_ofNat]
  congr 2
  funext y; rw [dotProduct_comm]
theorem continuous_of_polynomialGaussian {f : (ι → ℂ) → ℂ} (h : PG1 f) : Continuous f := (pg_cd 0 f h).continuous
theorem integrable_of_polynomialGaussian {f : (ι → ℂ) → ℂ} (h : PG1 f) : Integrable f := by
  obtain ⟨T, e⟩ := parts_lemma117 h
  exact e ▸ T.integrable
theorem norm_additiveCharacter_eq_one₂ (b : Bool) (z : ℂ) : ‖ps b z‖ = 1 := by
  rw [SchwartzFourierTransform.ps_eq]
  have : (2 * Real.pi * Complex.I * ((SchwartzFourierTransform.sg b * dk ℂ * RCLike.re z : ℝ) : ℂ)) = ((2 * Real.pi * (SchwartzFourierTransform.sg b * dk ℂ * RCLike.re z) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
theorem psc (b : Bool) : Continuous (ps b : ℂ → ℂ) := by
  have : (ps b : ℂ → ℂ) = fun z => Complex.exp (2 * Real.pi * Complex.I * ((SchwartzFourierTransform.sg b * dk ℂ * RCLike.re z : ℝ) : ℂ)) :=
    funext fun z => SchwartzFourierTransform.ps_eq b z
  rw [this]
  have : Continuous (RCLike.re : ℂ → ℝ) := RCLike.continuous_re
  fun_prop
theorem dot_cont (η : ι → ℂ) : Continuous fun y : ι → ℂ => η ⬝ᵥ y := by
  unfold dotProduct; fun_prop
theorem integrable_polynomialGaussian_mul_addChar (b : Bool) {f : (ι → ℂ) → ℂ} (h : PG1 f) (η : ι → ℂ) : Integrable fun y => f y * ps b (η ⬝ᵥ y) :=
  (integrable_of_polynomialGaussian h).mono ((continuous_of_polynomialGaussian h).mul ((psc b).comp (dot_cont η))).aestronglyMeasurable
    (.of_forall fun y => by rw [norm_mul, norm_additiveCharacter_eq_one₂, mul_one])
theorem Fy_add_of_pg1 (b : Bool) {f g : (ι → ℂ) → ℂ} (hf : PG1 f) (hg : PG1 g) (η) :
    UnnormalisedFourierTransform b (fun y => f y + g y) η = UnnormalisedFourierTransform b f η + UnnormalisedFourierTransform b g η := by
  simp only [UnnormalisedFourierTransform, add_mul]
  exact integral_add (integrable_polynomialGaussian_mul_addChar b hf η) (integrable_polynomialGaussian_mul_addChar b hg η)
theorem Fy_const_mul (b : Bool) (c : ℂ) (f : (ι → ℂ) → ℂ) (η) : UnnormalisedFourierTransform b (fun y => c * f y) η = c * UnnormalisedFourierTransform b f η := by
  simp only [UnnormalisedFourierTransform, mul_assoc]
  exact integral_const_mul _ _
theorem ft_ga_eq_ga (b : Bool) : ft b (ga : (ι → ℂ) → ℂ) = ga := by
  funext y
  rw [ft_eq_mul_fourierIntegral]
  have e : (ga ∘ toE.symm : EuclideanCoordinateSpace ℂ ι → ℂ) = fun v => Complex.exp (-(2 * Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) := funext fun v => by
    have : ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
    simp only [Function.comp, ga, Complex.ofReal_exp]
    congr 1
    have h2 : (((‖v‖ ^ 2 : ℝ)) : ℂ) = (‖v‖ : ℂ) ^ 2 := by push_cast; rfl
    rw [← h2, this]
    push_cast; simp [toE]
  have hb : 0 < (2 * Real.pi : ℂ).re := by simpa using Real.pi_pos
  have fr : Module.finrank ℝ (EuclideanCoordinateSpace ℂ ι) = 2 * Fintype.card ι := by
    rw [← (toE (𝕜 := ℂ) (ι := ι)).toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  have nw : ‖toE (cj ((-(SchwartzFourierTransform.sg b * dk ℂ) : ℝ) • y))‖ ^ 2 = 4 * ∑ i, ‖y i‖ ^ 2 := by
    have : ∀ w : ι → ℂ, ‖toE w‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := fun w => PiLp.norm_sq_eq_of_L2 _ _
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have s2 : (SchwartzFourierTransform.sg b) ^ 2 = 1 := by unfold SchwartzFourierTransform.sg; split_ifs <;> norm_num
    have dk2 : (dk ℂ : ℝ) = 2 := by exact_mod_cast dkC
    have c1 : ‖(cj ((-(SchwartzFourierTransform.sg b * dk ℂ) : ℝ) • y)) i‖ = ‖((-(SchwartzFourierTransform.sg b * dk ℂ) : ℝ) • y) i‖ := RCLike.norm_conj _
    rw [c1, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, dk2]
    congr 1
    nlinarith
  rw [e, fourier_gaussian_innerProductSpace hb, fr]
  have p0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have a1 : ((Real.pi : ℂ) / (2 * Real.pi)) = 1 / 2 := by field_simp
  have a2 : (((2 * Fintype.card ι : ℕ) : ℂ) / 2) = ((Fintype.card ι : ℕ) : ℂ) := by push_cast; ring
  have a3 : -(Real.pi : ℂ) ^ 2 * (‖toE (cj ((-(SchwartzFourierTransform.sg b * dk ℂ) : ℝ) • y))‖ : ℂ) ^ 2 / (2 * Real.pi) =
      ((-(2 * Real.pi * ∑ i, ‖y i‖ ^ 2) : ℝ) : ℂ) := by
    have h2 : (‖toE (cj ((-(SchwartzFourierTransform.sg b * dk ℂ) : ℝ) • y))‖ : ℂ) ^ 2 = ((4 * ∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← nw]; push_cast; rfl
    rw [h2]; push_cast; field_simp; ring
  have dC : ((dk ℂ : ℕ) : ℂ) = 2 := by rw [dkC]; norm_num
  rw [a1, a2, Complex.cpow_natCast, a3, ← Complex.ofReal_exp, ← mul_assoc, dC, ← mul_pow]
  norm_num [ga]
def RealDotProduct (v y : ι → ℂ) : ℂ := (((v ⬝ᵥ y).re : ℝ) : ℂ)
theorem realDotProduct_polynomialFunction (v : ι → ℂ) : Pf (RealDotProduct v) := by
  have : RealDotProduct v = fun y => (1 / 2 : ℂ) * (∑ i, (v i * co (i, false) y + conj (v i) * co (i, true) y)) := funext fun y => by
    rw [RealDotProduct, Complex.re_eq_add_conj, dotProduct, map_sum, Finset.sum_add_distrib.symm]
    simp only [co, map_mul, div_eq_inv_mul]
    norm_num
  rw [this]
  exact (Pf.const _).mul (Pf.sum _ fun i => ((Pf.const _).mul (Pf.co _)).add ((Pf.const _).mul (Pf.co _)))
def cb (b : Bool) : ℂ := 2 * Real.pi * Complex.I * ((SchwartzFourierTransform.sg b * dk ℂ : ℝ) : ℂ)
theorem cb_ne_zero (b : Bool) : cb b ≠ 0 := by
  have p0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have d : (SchwartzFourierTransform.sg b * dk ℂ : ℝ) ≠ 0 := mul_ne_zero (SchwartzFourierTransform.sign_ne_zero₂ b) (by rw [dkC]; norm_num)
  have : ((SchwartzFourierTransform.sg b * dk ℂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast d
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero p0) Complex.I_ne_zero) this
theorem ps_line (b : Bool) (η v y : ι → ℂ) (t : ℝ) :
    ps b ((η + t • v) ⬝ᵥ y) = ps b (η ⬝ᵥ y) * Complex.exp (cb b * ((t : ℂ) * RealDotProduct v y)) := by
  rw [SchwartzFourierTransform.ps_eq, SchwartzFourierTransform.ps_eq, ← Complex.exp_add]
  congr 1
  have : (η + t • v) ⬝ᵥ y = η ⬝ᵥ y + (t : ℂ) * (v ⬝ᵥ y) := by
    rw [add_dotProduct]; congr 1
    rw [show t • v = (t : ℂ) • v from by ext i; simp, smul_dotProduct, smul_eq_mul]
  rw [this]
  simp only [cb, RealDotProduct, RCLike.re_to_complex, Complex.add_re, Complex.re_ofReal_mul]
  push_cast; ring
theorem hasDerivAt_Fy_line (b : Bool) {g : (ι → ℂ) → ℂ} (hg : PG1 g) (η v : ι → ℂ) :
    HasDerivAt (fun t : ℝ => UnnormalisedFourierTransform b g (η + t • v)) (cb b * UnnormalisedFourierTransform b (fun y => RealDotProduct v y * g y) η) 0 := by
  have hR : PG1 fun y => RealDotProduct v y * g y := parts_lemma116 (realDotProduct_polynomialFunction v) hg
  have hm : ∀ t : ℝ, AEStronglyMeasurable (fun y => g y * ps b ((η + t • v) ⬝ᵥ y)) volume := fun t =>
    (integrable_polynomialGaussian_mul_addChar b hg _).aestronglyMeasurable
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0 : ℝ)) (s := univ)
    (F := fun (t : ℝ) y => g y * ps b ((η + t • v) ⬝ᵥ y))
    (F' := fun (t : ℝ) y => cb b * ((RealDotProduct v y * g y) * ps b ((η + t • v) ⬝ᵥ y)))
    (bound := fun y => ‖cb b‖ * ‖RealDotProduct v y * g y‖) univ_mem (.of_forall hm) (integrable_polynomialGaussian_mul_addChar b hg _)
    (((integrable_polynomialGaussian_mul_addChar b hR _).const_mul _).aestronglyMeasurable)
    (.of_forall fun y t _ => by simp only [norm_mul, norm_additiveCharacter_eq_one₂, mul_one]; exact le_rfl)
    ((integrable_of_polynomialGaussian hR).norm.const_mul _)
    (.of_forall fun y t _ => by
      have h1 : HasDerivAt (fun t : ℝ => Complex.exp (cb b * ((t : ℂ) * RealDotProduct v y)))
          (Complex.exp (cb b * ((t : ℂ) * RealDotProduct v y)) * (cb b * (1 * RealDotProduct v y))) t :=
        ((((hasDerivAt_id t).ofReal_comp).mul_const (RealDotProduct v y)).const_mul (cb b)).cexp
      have h2 := (h1.const_mul (ps b (η ⬝ᵥ y))).const_mul (g y)
      have e : (fun t : ℝ => g y * ps b ((η + t • v) ⬝ᵥ y)) =
          fun t : ℝ => g y * (ps b (η ⬝ᵥ y) * Complex.exp (cb b * ((t : ℂ) * RealDotProduct v y))) := funext fun t => by rw [ps_line]
      show HasDerivAt (fun t : ℝ => g y * ps b ((η + t • v) ⬝ᵥ y)) _ t
      rw [e]
      exact h2.congr_deriv (by rw [ps_line]; ring))
  have h3 := this.2
  simp only [zero_smul, add_zero] at h3
  have e2 : ∫ y, cb b * ((RealDotProduct v y * g y) * ps b (η ⬝ᵥ y)) = cb b * UnnormalisedFourierTransform b (fun y => RealDotProduct v y * g y) η := integral_const_mul _ _
  rw [e2] at h3
  exact h3
theorem pg1_Fy_Rv_mul (b : Bool) {g : (ι → ℂ) → ℂ} (hg : PG1 g) (hF : PG1 (UnnormalisedFourierTransform b g)) (v : ι → ℂ) :
    PG1 (UnnormalisedFourierTransform b fun y => RealDotProduct v y * g y) := by
  obtain ⟨D, hD, hL⟩ := parts_lemma114 hF
  have e : UnnormalisedFourierTransform b (fun y => RealDotProduct v y * g y) = fun η => (cb b)⁻¹ * ∑ a, co a v * D a η := funext fun η => by
    obtain ⟨L, h1, h2⟩ := hL η
    have l1 : HasDerivAt (fun t : ℝ => η + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add η
    have l2 : HasFDerivAt (UnnormalisedFourierTransform b g) L ((fun t : ℝ => η + t • v) 0) := by simpa using h1
    have l4 : HasDerivAt (fun t : ℝ => UnnormalisedFourierTransform b g (η + t • v)) (L v) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := UnnormalisedFourierTransform b g) (f := fun t : ℝ => η + t • v) (0 : ℝ) l2 l1
    have l3 := l4.unique (hasDerivAt_Fy_line b hg η v)
    rw [h2] at l3
    rw [eq_inv_mul_iff_mul_eq₀ (cb_ne_zero b), ← l3]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [e]
  exact pg_smul _ (pg_sum _ fun a => pg_smul _ (hD a))
theorem Rv_single_one_eq_re (i : ι) (y : ι → ℂ) : RealDotProduct (Pi.single i 1) y = (((y i).re : ℝ) : ℂ) := by simp [RealDotProduct]
theorem Rv_single_I_eq_neg_im (i : ι) (y : ι → ℂ) : RealDotProduct (Pi.single i Complex.I) y = -(((y i).im : ℝ) : ℂ) := by simp [RealDotProduct]
theorem co_split (a : ι × Bool) : ∃ (u : ℂ) (v w : ι → ℂ) , ∀ y, co a y = RealDotProduct v y + u * RealDotProduct w y := by
  rcases a with ⟨i, _ | _⟩
  · refine ⟨-Complex.I, Pi.single i 1, Pi.single i Complex.I, fun y => ?_⟩
    rw [Rv_single_one_eq_re, Rv_single_I_eq_neg_im]; simp [co, mul_comm Complex.I]
  · refine ⟨Complex.I, Pi.single i 1, Pi.single i Complex.I, fun y => ?_⟩
    rw [Rv_single_one_eq_re, Rv_single_I_eq_neg_im, co]; simp only [if_true]
    apply Complex.ext <;> simp
theorem pg1_Fy_co_mul (b : Bool) {g : (ι → ℂ) → ℂ} (hg : PG1 g) (hF : PG1 (UnnormalisedFourierTransform b g)) (a : ι × Bool) :
    PG1 (UnnormalisedFourierTransform b fun y => co a y * g y) := by
  obtain ⟨u, v, w, h⟩ := co_split a
  have hv := parts_lemma116 (realDotProduct_polynomialFunction v) hg
  have hw := parts_lemma116 (realDotProduct_polynomialFunction w) hg
  have e : UnnormalisedFourierTransform b (fun y => co a y * g y) = fun η => UnnormalisedFourierTransform b (fun y => RealDotProduct v y * g y) η + u * UnnormalisedFourierTransform b (fun y => RealDotProduct w y * g y) η :=
    funext fun η => by
      rw [← Fy_const_mul, ← Fy_add_of_pg1 b hv (pg_smul u hw)]
      congr 1; funext y; rw [h]; ring
  rw [e]
  exact pg_add (pg1_Fy_Rv_mul b hg hF v) (pg_smul _ (pg1_Fy_Rv_mul b hg hF w))
theorem pg1_Fy_ga (b : Bool) : PG1 (UnnormalisedFourierTransform b (ga : (ι → ℂ) → ℂ)) := by
  have h : ∀ η, (2 : ℂ) ^ Fintype.card ι * UnnormalisedFourierTransform b (ga : (ι → ℂ) → ℂ) η = ga η := fun η => by
    have := congrFun (ft_eq_two_pow_mul_Fy b (ga : (ι → ℂ) → ℂ)) η
    rw [ft_ga_eq_ga] at this; exact this.symm
  have e : UnnormalisedFourierTransform b (ga : (ι → ℂ) → ℂ) = fun η => ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ga η := funext fun η => by
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ two_ne_zero), h]
  rw [e]; exact pg_smul _ parts_lemma115
theorem pg1_Fy_of_pg1 (b : Bool) {f : (ι → ℂ) → ℂ} (hf : PG1 f) : PG1 (UnnormalisedFourierTransform b f) := by
  obtain ⟨p, hp⟩ := hf
  have e : f = fun y => ev p y * ga y := funext hp
  rw [e]; clear hp e
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : UnnormalisedFourierTransform b (fun y => ev (MvPolynomial.C c) y * ga y) = fun η => c * UnnormalisedFourierTransform b (ga : (ι → ℂ) → ℂ) η := funext fun η => by
      rw [← Fy_const_mul]; simp only [ev_C]
    rw [this]; exact pg_smul _ (pg1_Fy_ga b)
  | add p r h1 h2 =>
    have : UnnormalisedFourierTransform b (fun y => ev (p + r) y * ga y) = fun η => UnnormalisedFourierTransform b (fun y => ev p y * ga y) η + UnnormalisedFourierTransform b (fun y => ev r y * ga y) η :=
      funext fun η => by
        rw [← Fy_add_of_pg1 (f := fun y => ev p y * ga y) (g := fun y => ev r y * ga y) b ⟨p, fun _ => rfl⟩ ⟨r, fun _ => rfl⟩]; simp only [ev_add, add_mul]
    rw [this]; exact pg_add h1 h2
  | mul_X p a h =>
    have : (fun y => ev (p * MvPolynomial.X a) y * ga y) = fun y => co a y * (ev p y * ga y) := funext fun y => by
      rw [ev_mul, ev_X]; ring
    rw [this]; exact pg1_Fy_co_mul b ⟨p, fun _ => rfl⟩ h a
theorem exists_polynomialGaussian_fourier_eq (b : Bool) {Θ : (ι → ℂ) → ℂ} (h : PG1 Θ) : ∃ B, PG1 B ∧ UnnormalisedFourierTransform b B = Θ := by
  have h1 : PG1 (ft (!b) Θ) := by rw [ft_eq_two_pow_mul_Fy]; exact pg_smul _ (pg1_Fy_of_pg1 _ h)
  have h2 := fourier_inversion_of_integrable (!b) (continuous_of_polynomialGaussian h) (integrable_of_polynomialGaussian h) (integrable_of_polynomialGaussian h1)
  rw [Bool.not_not, ft_eq_two_pow_mul_Fy] at h2
  refine ⟨fun y => (2 : ℂ) ^ Fintype.card ι * ft (!b) Θ y, pg_smul _ h1, funext fun η => ?_⟩
  rw [Fy_const_mul]; exact congrFun h2 η
end NRAIPg
end CyclicBaseChange.I
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I
namespace NRAIPg
open ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {ι κ ι₁ ι₂ : Type} [Fintype ι] [Fintype κ] [Fintype ι₁] [Fintype ι₂] {n m : ℕ}
theorem Pf.coord (a : ι) : Pf fun z : ι → ℂ => z a := ⟨MvPolynomial.X (a, false), fun z => by rw [ev_X]; simp [NRAIPg.co]⟩
theorem Pf.conj {q : (ι → ℂ) → ℂ} (h : Pf q) : Pf fun z => conj (q z) := by
  obtain ⟨p, hp⟩ := h
  simp only [hp]; clear hp
  induction p using MvPolynomial.induction_on with
  | C c => simpa [ev_C] using Pf.const (ι := ι) (conj c)
  | add p r h1 h2 => simpa [ev_add] using h1.add h2
  | mul_X p a h =>
    have : Pf fun z : ι → ℂ => conj (NRAIPg.co a z) := by
      rcases a with ⟨i, _ | _⟩
      · exact ⟨MvPolynomial.X (i, true), fun z => by rw [ev_X]; simp [NRAIPg.co]⟩
      · exact ⟨MvPolynomial.X (i, false), fun z => by rw [ev_X]; simp [NRAIPg.co]⟩
    simpa [ev_mul, ev_X] using h.mul this
theorem Pf.pull' {q : (ι → ℂ) → ℂ} (hq : Pf q) (A : (κ → ℂ) → ι → ℂ) (hA : ∀ i, Pf fun z => A z i) : Pf fun z => q (A z) :=
  hq.pull A fun a => by
    rcases a with ⟨i, _ | _⟩
    · simpa [NRAIPg.co] using hA i
    · simpa [NRAIPg.co] using (hA i).conj
theorem polynomialGaussian_comp_of_norm_preserving {Θ : (ι → ℂ) → ℂ} (h : PG1 Θ) (A : (κ → ℂ) → ι → ℂ) (hA : ∀ i, Pf fun z => A z i)
    (hn : ∀ z, ∑ i, ‖A z i‖ ^ 2 = ∑ i, ‖z i‖ ^ 2) : PG1 fun z => Θ (A z) := by
  obtain ⟨q, hq, e⟩ := pg1_iff.1 h
  exact pg1_iff.2 ⟨_, hq.pull' A hA, fun z => by rw [e]; simp only [ga, hn]⟩
theorem ga_eq_mul_of_sum_equiv (e : ι₁ ⊕ ι₂ ≃ ι) (z : ι → ℂ) :
    ga z = ga (fun j => z (e (.inl j))) * ga (fun j => z (e (.inr j))) := by
  simp only [ga]
  rw [← Complex.ofReal_mul, ← Real.exp_add, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  congr 2; ring
theorem polynomialGaussian_tensor (e : ι₁ ⊕ ι₂ ≃ ι) {A : (ι₁ → ℂ) → ℂ} {B : (ι₂ → ℂ) → ℂ} (hA : PG1 A) (hB : PG1 B) :
    PG1 fun z : ι → ℂ => A (fun j => z (e (.inl j))) * B (fun j => z (e (.inr j))) := by
  obtain ⟨q, hq, eq⟩ := pg1_iff.1 hA
  obtain ⟨q', hq', eq'⟩ := pg1_iff.1 hB
  refine pg1_iff.2 ⟨_, (hq.pull' (fun z j => z (e (.inl j))) fun _ => Pf.coord _).mul
    (hq'.pull' (fun z j => z (e (.inr j))) fun _ => Pf.coord _), fun z => ?_⟩
  rw [eq, eq', ga_eq_mul_of_sum_equiv e z]; ring
def uu (e : ι₁ ⊕ ι₂ ≃ ι) (s : ι₁ → ℂ) (t : ι₂ → ℂ) : ι → ℂ := fun i => Sum.elim s t (e.symm i)
theorem uu_apply_inl (e : ι₁ ⊕ ι₂ ≃ ι) (s t j) : uu e s t (e (.inl j)) = s j := by simp [uu]
theorem uu_apply_inr (e : ι₁ ⊕ ι₂ ≃ ι) (s t j) : uu e s t (e (.inr j)) = t j := by simp [uu]
theorem ev_split (e : ι₁ ⊕ ι₂ ≃ ι) (p : MvPolynomial (ι × Bool) ℂ) : ∃ (r : ℕ) (A : Fin r → (ι₁ → ℂ) → ℂ) (B : Fin r → (ι₂ → ℂ) → ℂ),
    (∀ i, Pf (A i) ∧ Pf (B i)) ∧ ∀ s t, ev p (uu e s t) = ∑ i, A i s * B i t := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨1, fun _ _ => c, fun _ _ => 1, fun _ => ⟨Pf.const _, Pf.const _⟩, fun s t => by simp [ev_C]⟩
  | add p q h1 h2 =>
    obtain ⟨r, A, B, h, e1⟩ := h1
    obtain ⟨r', A', B', h', e2⟩ := h2
    refine ⟨r + r', Fin.append A A', Fin.append B B', fun i => ?_, fun s t => ?_⟩
    · induction i using Fin.addCases with
      | left i => simpa using h i
      | right i => simpa using h' i
    · simp [ev_add, e1, e2, Fin.sum_univ_add]
  | mul_X p a h =>
    obtain ⟨r, A, B, h, e1⟩ := h
    obtain ⟨i, bo⟩ := a
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · refine ⟨r, fun k s => A k s * co (j, bo) s, B, fun k => ⟨(h k).1.mul (Pf.co _), (h k).2⟩, fun s t => ?_⟩
      rw [ev_mul, ev_X, e1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [co, uu_apply_inl]; ring
    · refine ⟨r, A, fun k t => B k t * co (j, bo) t, fun k => ⟨(h k).1, (h k).2.mul (Pf.co _)⟩, fun s t => ?_⟩
      rw [ev_mul, ev_X, e1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [co, uu_apply_inr]; ring
theorem exists_polynomialGaussian_tensor_decomposition (e : ι₁ ⊕ ι₂ ≃ ι) {Θ : (ι → ℂ) → ℂ} (h : PG1 Θ) : ∃ (r : ℕ) (A : Fin r → (ι₁ → ℂ) → ℂ) (B : Fin r → (ι₂ → ℂ) → ℂ),
    (∀ i, PG1 (A i) ∧ PG1 (B i)) ∧ ∀ s t, Θ (uu e s t) = ∑ i, A i s * B i t := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨r, A, B, h, e1⟩ := ev_split e p
  refine ⟨r, fun i s => A i s * ga s, fun i t => B i t * ga t, fun i => ⟨pg1_iff.2 ⟨_, (h i).1, fun _ => rfl⟩,
    pg1_iff.2 ⟨_, (h i).2, fun _ => rfl⟩⟩, fun s t => ?_⟩
  have g : (ga (uu e s t) : ℂ) = ga s * ga t := by
    rw [ga_eq_mul_of_sum_equiv e]; simp only [uu_apply_inl, uu_apply_inr]
  have hp' : Θ (uu e s t) = ev p (uu e s t) * ga (uu e s t) := hp _
  rw [hp', e1, g, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
def fl (x : Fin n → Fin m → ℂ) : Fin n × Fin m → ℂ := fun a => x a.1 a.2
def uf (z : Fin n × Fin m → ℂ) : Fin n → Fin m → ℂ := fun i j => z (i, j)
theorem uf_fl_eq_self (x : Fin n → Fin m → ℂ) : uf (fl x) = x := rfl
theorem matrix_polynomialGaussian_iff_flatten {Φ : (Fin n → Fin m → ℂ) → ℂ} : PG Φ ↔ ∃ Θ, PG1 Θ ∧ ∀ x, Φ x = Θ (fl x) := Iff.rfl
def e1 (n : ℕ) : (Fin n × Fin n) ⊕ Fin n ≃ Fin n × Fin (n + 1) :=
  Equiv.ofBijective (Sum.elim (fun a => (a.1, a.2.castSucc)) (fun r => (r, Fin.last n))) (by
    constructor
    · rintro (⟨a, b⟩ | a) (⟨c, d⟩ | c) h <;> simp [Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm] at h ⊢ <;> tauto
    · rintro ⟨r, c⟩
      induction c using Fin.lastCases with
      | last => exact ⟨.inr r, rfl⟩
      | cast c => exact ⟨.inl (r, c), rfl⟩)
def e2 (n : ℕ) : (Fin n × Fin (n + 1)) ⊕ Fin (n + 1) ≃ Fin (n + 1) × Fin (n + 1) :=
  Equiv.ofBijective (Sum.elim (fun a => (a.1.castSucc, a.2)) (fun c => (Fin.last n, c))) (by
    constructor
    · rintro (⟨a, b⟩ | a) (⟨c, d⟩ | c) h <;> simp [Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm] at h ⊢ <;> tauto
    · rintro ⟨r, c⟩
      induction r using Fin.lastCases with
      | last => exact ⟨.inr c, rfl⟩
      | cast r => exact ⟨.inl (r, c), rfl⟩)
theorem fl_snc_eq_uu (x : Fin n → Fin n → ℂ) (y : Fin n → ℂ) : fl (snc x y) = uu (e1 n) (fl x) y := by
  funext i
  obtain ⟨j | j, rfl⟩ := (e1 n).surjective i
  · rw [uu_apply_inl]
    show Fin.snoc (α := fun _ => ℂ) (x j.1) (y j.1) j.2.castSucc = x j.1 j.2
    simp
  · rw [uu_apply_inr]
    show Fin.snoc (α := fun _ => ℂ) (x j) (y j) (Fin.last n) = y j
    simp
theorem fl_eq_uu_castSucc_last (x : Fin (n + 1) → Fin (n + 1) → ℂ) :
    fl x = uu (e2 n) (fl fun i => x i.castSucc) (x (Fin.last n)) := by
  funext i
  obtain ⟨j | j, rfl⟩ := (e2 n).surjective i
  · rw [uu_apply_inl]; rfl
  · rw [uu_apply_inr]; rfl
theorem flat_iso {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β ℂ) :
    ((∑ a : α × β, ‖M a.1 a.2‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, RCLike.star_def, Complex.mul_conj']
theorem trace_unit {k : Matrix (Fin n) (Fin n) ℂ} {k' : Matrix (Fin m) (Fin m) ℂ} (hk : kᴴ * k = 1) (hk' : k'ᴴ * k' = 1)
    (M : Matrix (Fin n) (Fin m) ℂ) : ((k * M * k')ᴴ * (k * M * k')).trace = (Mᴴ * M).trace := by
  have h2 : k' * k'ᴴ = 1 := mul_eq_one_comm.1 hk'
  have e : (k * M * k')ᴴ * (k * M * k') = k'ᴴ * (Mᴴ * M * k') := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kᴴ k, hk, Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]
theorem polynomialGaussian_unitary_mul_mul {Φ : (Fin n → Fin m → ℂ) → ℂ} (h : PG Φ) {k : Matrix (Fin n) (Fin n) ℂ} {k' : Matrix (Fin m) (Fin m) ℂ}
    (hk : kᴴ * k = 1) (hk' : k'ᴴ * k' = 1) : PG fun x : Fin n → Fin m → ℂ => Φ (k * of x * k' : Matrix _ _ ℂ) := by
  obtain ⟨Θ, h1, e⟩ := h
  refine ⟨fun z => Θ (fl (k * of (uf z) * k' : Matrix _ _ ℂ)), polynomialGaussian_comp_of_norm_preserving h1 _ (fun a => ?_) (fun z => ?_), fun x => e _⟩
  · simp only [fl, uf, Matrix.mul_apply, Matrix.of_apply]
    exact Pf.sum _ fun l => (Pf.sum _ fun c => (Pf.const _).mul (Pf.coord _)).mul (Pf.const _)
  · have := (flat_iso (k * of (uf z) * k')).trans ((trace_unit hk hk' _).trans (flat_iso (of (uf z))).symm)
    exact_mod_cast this
theorem exists_polynomialGaussian_fderiv_mul {Φ : (Fin n → Fin m → ℂ) → ℂ} (h : PG Φ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∃ Φ', PG Φ' ∧ ∀ x : Fin n → Fin m → ℂ, fderiv ℝ Φ x (X * of x : Matrix _ _ ℂ) = Φ' x := by
  obtain ⟨Θ, h1, e⟩ := h
  obtain ⟨D, hD, hL⟩ := parts_lemma114 h1
  let F : (Fin n → Fin m → ℂ) →L[ℝ] (Fin n × Fin m → ℂ) :=
    ContinuousLinearMap.pi fun a => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) a.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin m → ℂ) a.1)
  have hF : ∀ x, F x = fl x := fun x => rfl
  refine ⟨fun x => ∑ a, NRAIPg.co a (fl (X * of x : Matrix _ _ ℂ)) * D a (fl x),
    ⟨fun z => ∑ a, NRAIPg.co a (fl (X * of (uf z) : Matrix _ _ ℂ)) * D a z, pg_sum _ fun a => parts_lemma116 ?_ (hD a), fun x => rfl⟩, fun x => ?_⟩
  · refine (Pf.co a).pull' _ fun b => ?_
    simp only [fl, uf, Matrix.mul_apply, Matrix.of_apply]
    exact Pf.sum _ fun c => (Pf.const _).mul (Pf.coord _)
  · obtain ⟨L, l1, l2⟩ := hL (fl x)
    have hΦ : Φ = Θ ∘ F := funext fun x => e x
    have : HasFDerivAt Φ (L.comp F) x := hΦ ▸ HasFDerivAt.comp x (f := F) (g := Θ) l1 F.hasFDerivAt
    rw [this.fderiv]
    show L (F _) = _
    rw [l2]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
end NRAIPg
end CyclicBaseChange.I
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I
namespace NRAIPg
open ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {n m : ℕ}
theorem exists_schwartzMap_eq_of_polynomialGaussian {Φ : (Fin n → Fin m → ℂ) → ℂ} (h : PG Φ) : ∃ T : SchwartzMatrixSpace ℂ n m, ⇑T = Φ := by
  obtain ⟨Θ, h1, e⟩ := h
  obtain ⟨T, hT⟩ := parts_lemma117 h1
  let E : (Fin n → Fin m → ℂ) ≃ₗ[ℝ] (Fin n × Fin m → ℂ) :=
    { toFun := fl, invFun := uf, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E.toContinuousLinearEquiv T, funext fun x => ?_⟩
  rw [e x, ← hT]; rfl
theorem partialFourier_eq_sum_polynomialGaussian (b : Bool) {Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ} (h : PG Φ) : ∃ (r : ℕ) (Ψ : Fin r → _) (Θ : Fin r → _), (∀ i, PG (Ψ i) ∧ PG1 (Θ i)) ∧
    ∀ x η, pY b Φ x η = ∑ i, Ψ i x * Θ i η := by
  obtain ⟨Θ, h1, e⟩ := h
  obtain ⟨r, A, B, hAB, eS⟩ := exists_polynomialGaussian_tensor_decomposition (e1 n) h1
  refine ⟨r, fun i x => A i (fl x), fun i => UnnormalisedFourierTransform b (B i), fun i => ⟨⟨A i, (hAB i).1, fun _ => rfl⟩, pg1_Fy_of_pg1 b (hAB i).2⟩, fun x η => ?_⟩
  have : ∀ y, Φ (snc x y) * ps b (η ⬝ᵥ y) = ∑ i, A i (fl x) * (B i y * ps b (η ⬝ᵥ y)) := fun y => by
    have : Φ (snc x y) = Θ (fl (snc x y)) := e _
    rw [this, fl_snc_eq_uu, eS, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  simp only [pY, this]
  rw [integral_finset_sum _ fun i _ => (integrable_polynomialGaussian_mul_addChar b (hAB i).2 η).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
theorem exists_partialFourier_eq_mul (b : Bool) {Ψ : (Fin n → Fin n → ℂ) → ℂ} {Θ : (Fin n → ℂ) → ℂ} (h : PG Ψ) (h' : PG1 Θ) :
    ∃ Φ, PG Φ ∧ ∀ x η, pY b Φ x η = Ψ x * Θ η := by
  obtain ⟨Θ₀, h1, e⟩ := h
  obtain ⟨B, hB, eB⟩ := exists_polynomialGaussian_fourier_eq b h'
  refine ⟨fun x => Θ₀ (fun j => fl x (e1 n (.inl j))) * B (fun j => fl x (e1 n (.inr j))),
    ⟨_, polynomialGaussian_tensor (e1 n) h1 hB, fun x => rfl⟩, fun x η => ?_⟩
  have : ∀ y, Θ₀ (fun j => fl (snc x y) (e1 n (.inl j))) * B (fun j => fl (snc x y) (e1 n (.inr j))) * ps b (η ⬝ᵥ y) =
      Ψ x * (B y * ps b (η ⬝ᵥ y)) := fun y => by
    simp only [fl_snc_eq_uu, uu_apply_inl, uu_apply_inr, e x, mul_assoc]; rfl
  simp only [pY, this]
  rw [integral_const_mul, ← eB]; rfl
theorem pg_mul_castSucc_last {Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ} {Θ : (Fin (n + 1) → ℂ) → ℂ} (h : PG Φ) (h' : PG1 Θ) :
    PG fun x : Fin (n + 1) → Fin (n + 1) → ℂ => Φ (fun i => x i.castSucc) * Θ (x (Fin.last n)) := by
  obtain ⟨Θ₀, h1, e⟩ := h
  exact ⟨_, polynomialGaussian_tensor (e2 n) h1 h', fun x => by show Φ _ * _ = _; rw [e]; rfl⟩
theorem exists_sum_mul_castSucc_last_of_pg {Ψ : (Fin (n + 1) → Fin (n + 1) → ℂ) → ℂ} (h : PG Ψ) : ∃ (r : ℕ) (Φ : Fin r → (Fin n → Fin (n + 1) → ℂ) → ℂ) (Θ : Fin r → _),
    (∀ i, PG (Φ i) ∧ PG1 (Θ i)) ∧ ∀ x, Ψ x = ∑ i, Φ i (fun i => x i.castSucc) * Θ i (x (Fin.last n)) := by
  obtain ⟨Θ₀, h1, e⟩ := h
  obtain ⟨r, A, B, hAB, eS⟩ := exists_polynomialGaussian_tensor_decomposition (e2 n) h1
  refine ⟨r, fun i x => A i (fl x), B, fun i => ⟨⟨A i, (hAB i).1, fun _ => rfl⟩, (hAB i).2⟩, fun x => ?_⟩
  have : Ψ x = Θ₀ (fl x) := e x
  rw [this, fl_eq_uu_castSucc_last, eS]
theorem auxiliaryPairStatement_holds : PGF := by
  refine ⟨fun ι _ Θ h => parts_lemma117 h, fun n m => ⟨fun Φ h => ⟨exists_schwartzMap_eq_of_polynomialGaussian h, fun k hk k' hk' => polynomialGaussian_unitary_mul_mul h (Loc.mem_unitaryMaximalCompact.1 hk) (Loc.mem_unitaryMaximalCompact.1 hk'),
    fun X => exists_polynomialGaussian_fderiv_mul h X⟩, fun b Φ h => partialFourier_eq_sum_polynomialGaussian b h, fun b Ψ Θ h h' => exists_partialFourier_eq_mul b h h', fun Φ Θ h h' => pg_mul_castSucc_last h h', fun Ψ h => exists_sum_mul_castSucc_last_of_pg h⟩⟩
end NRAIPg
end CyclicBaseChange.I
end
end
section
namespace CyclicBaseChange.I
theorem pGF (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) : PGF := NRAIPg.auxiliaryPairStatement_holds
theorem tC (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) : TC := NRAIPg.tc
end CyclicBaseChange.I
end

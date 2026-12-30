import Gln.Functoriality.Statements.RealGroups.StandardModules.BlockSwaps
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Duality
section
open Matrix MeasureTheory Complex
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.HermitianDualPairing
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D LocalHarmonicAnalysis.Lr.L
variable {n : ℕ} {p : Adj n} {f f' g g' h : G ℝ n → ℂ}
def ipK (f g : Fn n) : ℂ := ∫ k : MaximalCompactGL ℝ n, conj (f k) * g k ∂hm _
theorem integrable_conj_mul_on_KK (a : Continuous f) (b : Continuous g) : Integrable (fun k : MaximalCompactGL ℝ n => conj (f k) * g k) (hm _) :=
  C.integrable_maximalCompact_of_continuous (by fun_prop)
theorem ipK_conj_symm (f g : Fn n) : ipK f g = conj (ipK g f) := by
  rw [ipK, ipK, ← integral_conj]; congr 1; funext k; simp [mul_comm]
theorem ipK_congr (a : ∀ k ∈ MaximalCompactGL ℝ n, f k = f' k) (b : ∀ k ∈ MaximalCompactGL ℝ n, g k = g' k) : ipK f g = ipK f' g' := by
  rw [ipK, ipK]; congr 1; funext k; rw [a k k.2, b k k.2]
theorem ipK_add_right (a : Continuous f) (b : Continuous g) (c : Continuous g') : ipK f (g + g') = ipK f g + ipK f g' := by
  rw [ipK, ipK, ipK, ← integral_add (integrable_conj_mul_on_KK a b) (integrable_conj_mul_on_KK a c)]; congr 1; funext k; simp [mul_add]
theorem ipK_add_left (a : Continuous f) (b : Continuous f') (c : Continuous g) : ipK (f + f') g = ipK f g + ipK f' g := by
  rw [ipK, ipK, ipK, ← integral_add (integrable_conj_mul_on_KK a c) (integrable_conj_mul_on_KK b c)]; congr 1; funext k; simp [add_mul]
theorem ipK_smul_right (c : ℂ) (f g : Fn n) : ipK f (c • g) = c * ipK f g := by
  rw [ipK, ipK, ← integral_const_mul]; congr 1; funext k; simp; ring
theorem ipK_smul_left₂ (c : ℂ) (f g : Fn n) : ipK (c • f) g = conj c * ipK f g := by
  rw [ipK, ipK, ← integral_const_mul]; congr 1; funext k; simp; ring
theorem continuous_rr₂ : Continuous (rr p) := Units.continuous_iff.2 ⟨continuous_planeRotation p, by
  simp only [planeRotation_inv]; exact (continuous_planeRotation p).comp continuous_neg⟩
theorem continuous_Fc (a : Continuous f) (m : ℤ) : Continuous (Fc p m f) := by
  have := continuous_rr₂ (p := p)
  unfold Fc CircleFourierIntegral
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
theorem ipK_Fc_eq_zero_of_ne (f g : Fn n) {m l : ℤ} (ne : m ≠ l) : ipK (Fc p m f) (Fc p l g) = 0 := by
  have a (θ : ℝ) : ipK (Fc p m f) (Fc p l g) = E (l - m) θ * ipK (Fc p m f) (Fc p l g) := by
    rw [ipK, ← integral_const_mul, ← integral_mul_left_eq_self _ (⟨rr p θ, planeRotation_mem_maximalCompactGL p θ⟩ : MaximalCompactGL ℝ n)]
    congr 1; funext k
    have : E (l - m) θ = conj (E m θ) * E l θ := by
      simp only [E, ← exp_conj, ← exp_add]; congr 1; simp; ring
    simp only [Subgroup.coe_mul, Fc_rr_mul, map_mul, this]; ring
  have n0 : ((l - m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 ne.symm
  have b := a (Real.pi / (l - m : ℤ))
  have : E (l - m) (Real.pi / (l - m : ℤ)) = -1 := by
    rw [E, ← exp_pi_mul_I]; congr 2; rw [ofReal_div, ofReal_intCast]; field_simp
  rw [this] at b
  linear_combination b / 2
theorem exp_K (s : SmoothG f) (S : Finset ℤ) (v : ∀ m ∉ S, Van p m f) {k} (hk : k ∈ MaximalCompactGL ℝ n) :
    f k = ∑ m ∈ S, (2 * Real.pi : ℂ)⁻¹ * Fc p m f k := by
  simpa [planeRotation_zero, E, Fc] using eq_sum_FI_mul_E (sl_cont p s k) (sl_per p f k) S (fun m a => v m a k hk) 0
theorem parse (s : SmoothG f) (s' : SmoothG g) (S : Finset ℤ) (v : ∀ m ∉ S, Van p m f) (v' : ∀ m ∉ S, Van p m g) :
    ipK f g = ∑ m ∈ S, (2 * Real.pi : ℂ)⁻¹ ^ 2 * ipK (Fc p m f) (Fc p m g) := by
  have c := fun m => continuous_Fc (p := p) (C.continuous_of_smoothG₂ s) m
  have c' := fun m => continuous_Fc (p := p) (C.continuous_of_smoothG₂ s') m
  have : ipK f g = ∑ m ∈ S, ∑ l ∈ S, (2 * Real.pi : ℂ)⁻¹ ^ 2 * ipK (Fc p m f) (Fc p l g) := by
    simp only [ipK, ← integral_const_mul]
    rw [← Finset.sum_product', ← integral_finsetSum _ fun x _ => (integrable_conj_mul_on_KK (c x.1) (c' x.2)).const_mul _]
    congr 1; funext k
    rw [exp_K s S v k.2, exp_K s' S v' k.2, map_sum, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul, map_inv₀, conj_ofReal, map_ofNat]; ring
  rw [this]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_eq_single m (fun l _ ne => ?_) fun x => (x hm).elim
  rw [ipK_Fc_eq_zero_of_ne f g ne.symm, mul_zero]
theorem ex_S {χ} (a : f ∈ PrincipalSeriesSubmodule₂ χ) : ∃ S : Finset ℤ, ∀ m ∉ S, Van p m f := by
  obtain ⟨N, hN⟩ := van_big (p := p) a.1 a.2.1
  exact ⟨Finset.Icc (-N) N, fun m x => hN m (by simp at x; rw [lt_abs]; omega)⟩
theorem orth {χ χ'} (a : f ∈ PrincipalSeriesSubmodule₂ χ) (b : g ∈ PrincipalSeriesSubmodule₂ χ') (v : ∀ m, Van p m f ∨ Van p m g) : ipK f g = 0 := by
  obtain ⟨S, hS⟩ := ex_S (p := p) a
  obtain ⟨T, hT⟩ := ex_S (p := p) b
  rw [parse a.1 b.1 (S ∪ T) (fun m x => hS m (by grind)) fun m x => hT m (by grind)]
  refine Finset.sum_eq_zero fun m _ => mul_eq_zero_of_right _ ?_
  rcases v m with v | v
  · rw [ipK_congr (f' := 0) (g' := Fc p m g) v fun _ _ => rfl]; simp [ipK]
  · rw [ipK_congr (f' := Fc p m f) (g' := 0) (fun _ _ => rfl) v]; simp [ipK]
theorem adj {χ₁ χ₂ χ₃ χ₄} {c : ℤ → ℂ} (re : ∀ m, conj (c m) = c m) (a : f ∈ PrincipalSeriesSubmodule₂ χ₁) (a' : f' ∈ PrincipalSeriesSubmodule₂ χ₂) (b : g ∈ PrincipalSeriesSubmodule₂ χ₃)
    (b' : g' ∈ PrincipalSeriesSubmodule₂ χ₄) (G : Gr p c f f') (G' : Gr p c g g') : ipK f' g = ipK f g' := by
  obtain ⟨S, hS⟩ := ex_S (p := p) a
  obtain ⟨T, hT⟩ := ex_S (p := p) b
  have h1 : ∀ m ∉ S ∪ T, Van p m f := fun m x => hS m (by grind)
  have h2 : ∀ m ∉ S ∪ T, Van p m g := fun m x => hT m (by grind)
  rw [parse a'.1 b.1 (S ∪ T) (fun m x k hk => by rw [G m k hk, h1 m x k hk, mul_zero]) h2,
    parse a.1 b'.1 (S ∪ T) h1 fun m x k hk => by rw [G' m k hk, h2 m x k hk, mul_zero]]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ipK_congr (f' := c m • Fc p m f) (g' := Fc p m g) (G m) (fun _ _ => rfl),
    ipK_congr (f := Fc p m f) (f' := Fc p m f) (g' := c m • Fc p m g) (fun _ _ => rfl) (G' m), ipK_smul_left₂, ipK_smul_right, re]
theorem ipK_self_re_pos_of_mem_PR {χ} (a : f ∈ PrincipalSeriesSubmodule₂ χ) (z : f ≠ 0) : 0 < (ipK f f).re := by
  have c := C.continuous_of_smoothG₂ a.1
  have e : ipK f f = ((∫ k : MaximalCompactGL ℝ n, ‖f k‖ ^ 2 ∂hm _ : ℝ) : ℂ) := by
    rw [ipK, ← integral_complex_ofReal]; congr 1; funext k; rw [conj_mul']; simp
  rw [e, ofReal_re]
  obtain ⟨k, hk, x⟩ : ∃ k ∈ MaximalCompactGL ℝ n, f k ≠ 0 := by
    by_contra! y; exact z (K_ext a (zero_mem _) y)
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (⟨k, hk⟩ : MaximalCompactGL ℝ n)) (by fun_prop)
    (.of_compactSpace _) (fun _ => by positivity) (by simpa using x)
end InducedModule.HermitianDualPairing
end
end
section
open Matrix MeasureTheory Complex
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.HermitianDualPairing
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D LocalHarmonicAnalysis.Lr.L
variable {n : ℕ} {p q : Adj n} {f f' g g' h : G ℝ n → ℂ} {e : Fin n → ℕ} {u v v' : Fin n → ℂ}
  {A : Set (Adj n)} {κ : Adj n → ℕ}
theorem ipK_rt_rt (f g : G ℝ n → ℂ) {k} (hk : k ∈ MaximalCompactGL ℝ n) : ipK (rt k f) (rt k g) = ipK f g := by
  have := F.pr_rt_one_eq_pr_inv f (rt k g) hk
  simpa [LocalHarmonicAnalysis.Lr.pr, ipK, rt] using this
theorem lie_ipK_lD_add_ipK_lD_eq_zero (hv : ∀ a, v a = -conj (u a)) (a : f ∈ PrincipalSeriesSubmodule₂ (ch e v)) (b : g ∈ PrincipalSeriesSubmodule₂ (ch e u)) (X) :
    ipK (lD X f) g + ipK f (lD X g) = 0 := by
  rw [ipK, ipK, ← integral_add (integrable_conj_mul_on_KK (C.continuous_of_smoothG₂ (smoothG_lieDerivative a.1 X)) (C.continuous_of_smoothG₂ b.1)) (integrable_conj_mul_on_KK (C.continuous_of_smoothG₂ a.1) (C.continuous_of_smoothG₂ (smoothG_lieDerivative b.1 X))),
    ← C.inv_lie LocalHarmonicAnalysis.Lr.inv (smoothG_mul (smoothG_star a.1) b.1) (C.eqD (fun c x x0 => ?_) a b) X]
  · refine integral_congr_ae (.of_forall fun k => (lD_eq_of_hasDerivAt ?_).symm)
    simpa [expG_zero] using (hasDerivAt_lD_of_smoothG a.1 X k).star.fun_mul (hasDerivAt_lD_of_smoothG b.1 X k)
  · have p := abs_pos.2 x0
    simp only [ch, chR, ofReal_cpow_eq_exp_log p, map_mul, map_pow, conj_ofReal, ← exp_conj, hv]
    rw [mul_mul_mul_comm, ← exp_add, ← mul_pow]
    rcases lt_or_gt_of_ne x0 with l | l <;> simp [l]
def ww (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | j + 2 => ww k j * if j ≤ k then (1 : ℝ) else ((j : ℝ) + 1 - k) / ((j : ℝ) + 1 + k)
theorem zero_lt_ww (k : ℕ) : ∀ j, 0 < ww k j
  | 0 => one_pos
  | 1 => one_pos
  | j + 2 => by
    rw [ww]; refine mul_pos (zero_lt_ww k j) ?_
    split_ifs with a
    · exact one_pos
    · have : (k : ℝ) < j := by exact_mod_cast not_le.1 a
      exact div_pos (by linarith) (by positivity)
theorem ww_add_two_recurrence {k j : ℕ} (a : k < j) : (ww k (j + 2) : ℂ) * (j + 1 + k) = ww k j * (j + 1 - k) := by
  rw [ww, if_neg (by omega)]
  have : (j : ℂ) + 1 + k ≠ 0 := by norm_cast; omega
  push_cast; field_simp
def sq (k : ℕ) (m : ℤ) : ℂ := (Real.sqrt (ww k m.natAbs) : ℝ)
def wc (k : ℕ) (m : ℤ) : ℂ := (ww k m.natAbs : ℝ)
theorem sq_sq (k m) : sq k m * sq k m = wc k m := by
  rw [sq, wc, ← ofReal_mul, Real.mul_self_sqrt (zero_lt_ww _ _).le]
theorem sq_ne (k m) : sq k m ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (zero_lt_ww _ _)).ne'
theorem wd1 {k : ℕ} {m : ℤ} (a : k < |m|) (b : k < |m - 2|) : d1 (wc k) (-k) (-(-k)) m = 0 := by
  rcases lt_trichotomy m 1 with l | rfl | l
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -j := ⟨m.natAbs, by omega⟩
    have r := ww_add_two_recurrence (k := k) (j := j) (by simpa using a)
    have a : (-(j : ℤ) - 2).natAbs = j + 2 := by omega
    simp only [d1, wc, a, Int.natAbs_neg, Int.natAbs_natCast]
    push_cast; linear_combination -r
  · obtain rfl : k = 0 := by simp at a; omega
    simp [d1]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = j + 2 := ⟨(m - 2).natAbs, by omega⟩
    have r := ww_add_two_recurrence (k := k) (j := j) (by simpa using b)
    have a : ((j : ℤ) + 2).natAbs = j + 2 := by omega
    simp only [d1, wc, a, add_sub_cancel_right, Int.natAbs_natCast]
    push_cast; linear_combination -r
theorem sy_of_even {c : ℤ → ℂ} (h : ∀ m, c (-m) = c m) : AdjacentFourierRelation p e e c :=
  ⟨fun _ _ _ => rfl, ⟨e p.a + e p.b, by ring⟩, fun m => by rw [h, Even.neg_one_pow ⟨_, rfl⟩, one_mul]⟩
theorem exists_gr_mem_PD {c : ℤ → ℂ} (hc : ∀ m, c (-m) = c m) (cm : ∀ q ∈ A, RotationsCommute q p) (a : f ∈ PD e v A κ) :
    ∃ g ∈ PD e u A κ, Gr p c f g := by
  obtain ⟨g, b, G, w⟩ := ex_Gr (u := u) LocalHarmonicAnalysis.Lr.ext (sy_of_even hc) a.1
  exact ⟨g, ⟨b, fun q x m y => w q m (cm q x) (a.2 q x m y)⟩, G⟩
theorem ex_T {c : ℤ → ℂ} (hc : ∀ m, c (-m) = c m) (cm : ∀ q ∈ A, RotationsCommute q p) :
    ∃ T : Fn n →ₗ[ℂ] Fn n, ∀ f ∈ PD e u A κ, T f ∈ PD e u A κ ∧ Gr p c f (T f) := by
  choose N N1 N2 using fun x : PD e u A κ => exists_gr_mem_PD (u := u) hc cm x.2
  let L : PD e u A κ →ₗ[ℂ] Fn n :=
    { toFun := N
      map_add' := fun x y => gr_uniq (N1 _).1 (add_mem (N1 _).1 (N1 _).1) (N2 _) fun m k hk => by
        rw [Fc_add_of_smooth (N1 _).1.1 (N1 _).1.1, N2 _ m k hk, N2 _ m k hk, Submodule.coe_add, Fc_add_of_smooth x.2.1.1 y.2.1.1, mul_add]
      map_smul' := fun a x => gr_uniq (N1 _).1 (Submodule.smul_mem _ _ (N1 _).1) (N2 _) fun m k hk => by
        rw [Fc_const_smul, N2 _ m k hk, Submodule.coe_smul, Fc_const_smul, mul_left_comm]; rfl }
  obtain ⟨L', hL⟩ := L.exists_extend
  refine ⟨L', fun f h => ?_⟩
  rw [show L' f = N ⟨f, h⟩ from LinearMap.congr_fun hL ⟨f, h⟩]; exact ⟨N1 _, N2 _⟩
structure IsPrincipalSeriesIntertwiner (e : Fin n → ℕ) (u v : Fin n → ℂ) (A : Set (Adj n)) (κ : Adj n → ℕ) (W : Fn n →ₗ[ℂ] Fn n) : Prop where
  mem : ∀ f ∈ PD e u A κ, W f ∈ PD e u A κ
  van : ∀ f ∈ PD e u A κ, ∀ q ∈ A, ∀ m, Van q m f → Van q m (W f)
  rtK : ∀ f ∈ PD e u A κ, ∀ k ∈ MaximalCompactGL ℝ n, W (rt k f) = rt k (W f)
  lie : ∀ f₀ ∈ PD e v A κ, ∀ f ∈ PD e u A κ, ∀ X, ipK (lD X f₀) (W f) + ipK f₀ (W (lD X f)) = 0
  sym : ∀ f ∈ PD e u A κ, ∀ g ∈ PD e u A κ, ipK f (W g) = ipK (W f) g
  pos : ∀ f ∈ PD e u A κ, f ≠ 0 → 0 < (ipK f (W f)).re
theorem isPrincipalSeriesIntertwiner_id (hv : ∀ a, v a = -conj (u a)) : IsPrincipalSeriesIntertwiner e u v A κ .id :=
  ⟨fun _ a => a, fun _ _ _ _ _ a => a, fun _ _ _ _ => rfl, fun _ a _ b X => lie_ipK_lD_add_ipK_lD_eq_zero hv a.1 b.1 X, fun _ _ _ _ => rfl,
    fun _ a z => ipK_self_re_pos_of_mem_PR a.1 z⟩
theorem exists_principalSeriesIntertwiner_of_swap {W} (I : IsPrincipalSeriesIntertwiner e u v A κ W) (gd : Good e u A κ) (pA : p ∈ A) (cm : ∀ q ∈ A, RotationsCommute q p) (su : Sw p v v')
    (s : v p.a - v p.b = -κ p) : ∃ W', IsPrincipalSeriesIntertwiner e u v' A κ W' := by
  have ev : ∀ m, sq (κ p) (-m) = sq (κ p) m := fun m => by simp [sq]
  have ev' : ∀ m, wc (κ p) (-m) = wc (κ p) m := fun m => by simp [wc]
  have re : ∀ m, conj (sq (κ p) m) = sq (κ p) m := fun m => conj_ofReal _
  have re' : ∀ m, conj (wc (κ p) m) = wc (κ p) m := fun m => conj_ofReal _
  obtain ⟨T, hT⟩ := ex_T (e := e) (u := u) (κ := κ) ev cm
  have gk := isGK_PD gd
  have Tv : ∀ f ∈ PD e u A κ, ∀ q ∈ A, ∀ m, Van q m f → Van q m (T f) := fun f a q x m w =>
    gr_van LocalHarmonicAnalysis.Lr.ext (sy_of_even ev) a.1 (hT f a).1.1 (hT f a).2 (cm q x) w
  have Tk : ∀ f ∈ PD e u A κ, ∀ k ∈ MaximalCompactGL ℝ n, T (rt k f) = rt k (T f) := fun f a k hk =>
    gr_uniq (hT _ ((gk f a).2.2.1 k hk)).1.1 (rightTranslate_mem_principalSeriesKFinite (hT f a).1.1 hk) (hT _ ((gk f a).2.2.1 k hk)).2 fun m x hx => by
      simpa only [Fc, rt, mul_assoc] using (hT f a).2 m _ (mul_mem hx hk)
  have Ta : ∀ f ∈ PD e u A κ, ∀ g ∈ PD e u A κ, ipK (T f) g = ipK f (T g) := fun f a g b =>
    adj re a.1 (hT f a).1.1 b.1 (hT g b).1.1 (hT f a).2 (hT g b).2
  have m3 : ∀ f ∈ PD e u A κ, T (W (T f)) ∈ PD e u A κ := fun f a => (hT _ (I.mem _ (hT f a).1)).1
  have G3 : ∀ f ∈ PD e u A κ, Gr p (wc (κ p)) (W f) (T (W (T f))) := fun f a m k hk => by
    have b := (hT f a).1
    have := I.van _ (sub_mem b (Submodule.smul_mem _ (sq (κ p) m) a)) p pA m (fun k hk => by
      rw [Fc_sub_of_smooth b.1.1 (smoothG_smul _ a.1.1), Fc_const_smul, (hT f a).2 m k hk, sub_self]) k hk
    rw [map_sub, map_smul, Fc_sub_of_smooth (I.mem _ b).1.1 (smoothG_smul _ (I.mem _ a).1.1), Fc_const_smul, sub_eq_zero] at this
    rw [(hT _ (I.mem _ b)).2 m k hk, this, ← mul_assoc, sq_sq]
  refine ⟨T ∘ₗ W ∘ₗ T, m3, fun f a q x m w => Tv _ (I.mem _ (hT f a).1) q x m (I.van _ (hT f a).1 q x m (Tv f a q x m w)),
    fun f a k hk => ?_, fun f₀ a f b X => ?_, fun f a g b => ?_, fun f a z => ?_⟩ <;> simp only [LinearMap.comp_apply]
  · rw [Tk f a k hk, I.rtK _ (hT f a).1 k hk, Tk _ (I.mem _ (hT f a).1) k hk]
  · obtain ⟨S, S1, S2⟩ := exists_gr_mem_PD (u := v) ev' cm a
    obtain ⟨H, H1, H2, -⟩ := ex_Gr (u := v) LocalHarmonicAnalysis.Lr.ext (sy_of_even ev') (lie_lD_mem_prin a.1 X)
    have bX := (gk f b).2.2.2 X
    have o := orth (p := p) (sub_mem (show lD X S ∈ PrincipalSeriesSubmodule₂ _ from lie_lD_mem_prin S1.1 X) H1) (I.mem f b).1 fun m => by
      by_cases l : |m| ≤ κ p
      · exact .inr ((I.mem f b).2 p pA m l)
      refine .inl (gr_lie su.su a.1 S1.1 H1.1 X S2 H2 m ?_ ?_)
      · by_cases l' : |m - 2| ≤ κ p
        · exact .inr (a.2 p pA _ l')
        · left; rw [su.neg, s]; exact wd1 (not_le.1 l) (not_le.1 l')
      · by_cases l' : |m + 2| ≤ κ p
        · exact .inr (a.2 p pA _ l')
        · left; rw [su.neg, s, d2_d1]; exact wd1 (not_le.1 l') (by simpa using l)
    rw [sub_eq_add_neg, ← neg_one_smul ℂ H, ipK_add_left (C.continuous_of_smoothG₂ (smoothG_lieDerivative S1.1.1 X)) (C.continuous_of_smoothG₂ (smoothG_smul _ H1.1))
      (C.continuous_of_smoothG₂ (I.mem f b).1.1), ipK_smul_left₂] at o
    rw [← adj re' (lie_lD_mem_prin a.1 X) H1 (I.mem f b).1 (m3 f b).1 H2 (G3 f b),
      ← adj re' a.1 S1.1 (I.mem _ bX).1 (m3 _ bX).1 S2 (G3 _ bX)]
    have := I.lie S S1 f b X
    simp only [map_neg, map_one] at o
    linear_combination this - o
  · rw [← Ta f a _ (I.mem _ (hT g b).1), I.sym _ (hT f a).1 _ (hT g b).1, Ta _ (I.mem _ (hT f a).1) g b]
  · rw [← Ta f a _ (I.mem _ (hT f a).1)]
    refine I.pos _ (hT f a).1 fun y => z (van_zero (p := p) a.1 fun m k hk => ?_)
    have := (hT f a).2 m k hk
    rw [y] at this
    exact (mul_eq_zero.1 (this.symm.trans (by simp [Fc, CircleFourierIntegral]))).resolve_left (sq_ne _ _)
theorem exists_principalSeriesIntertwiner_of_swaps {v₀ : Fin n → ℂ} (hv : ∀ a, v₀ a = -conj (u a)) (gd : Good e u A κ)
    (dj : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → AdjacentPairsDisjoint p q) (D : Set (Adj n)) (fin : D.Finite) : D ⊆ A → ∀ v : Fin n → ℂ,
    (∀ q ∈ D, v q.a = v₀ q.b ∧ v q.b = v₀ q.a) → (∀ c, (∀ q ∈ D, c ≠ q.a ∧ c ≠ q.b) → v c = v₀ c) →
    ∃ W, IsPrincipalSeriesIntertwiner e u v A κ W := by
  induction D, fin using Set.Finite.induction_on with
  | empty => exact fun _ v _ b => ⟨_, isPrincipalSeriesIntertwiner_id fun a => (b a (by simp)).trans (hv a)⟩
  | @insert p D np _ ih =>
    intro sub v a b
    have pA : p ∈ A := sub (.inl rfl)
    have j (q) (x : q ∈ D) : AdjacentPairsDisjoint q p := dj q (sub (.inr x)) p pA fun z => np (z ▸ x)
    have ap := a p (.inl rfl)
    obtain ⟨W, I⟩ := ih (fun x a => sub (.inr a)) (v ∘ Equiv.swap p.a p.b) (fun q x => by
      obtain ⟨j1, j2, j3, j4⟩ := j q x
      simp [Equiv.swap_apply_of_ne_of_ne, a q (.inr x), *]) fun c x => by
        by_cases c1 : c = p.a
        · simp [c1, ap]
        by_cases c2 : c = p.b
        · simp [c2, ap]
        rw [Function.comp, Equiv.swap_apply_of_ne_of_ne c1 c2]
        exact b c fun q y => y.elim (by rintro rfl; exact ⟨c1, c2⟩) (x q)
    refine exists_principalSeriesIntertwiner_of_swap I gd pA (fun q x => ?_) ⟨fun c x y => by simp [Equiv.swap_apply_of_ne_of_ne x y], by simp, by simp⟩ ?_
    · by_cases z : q = p
      · subst z; exact fun s t => by rw [← planeRotation_add, ← planeRotation_add, add_comm]
      · exact (dj q x p pA z).cm
    · have := congrArg conj (gd p pA).1
      simp only [map_sub, map_natCast] at this
      simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right, ap, hv]
      linear_combination -this
end InducedModule.HermitianDualPairing
end
end
section
open Matrix MeasureTheory Complex
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.HermitianDualPairing
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D LocalHarmonicAnalysis.Lr.L InducedModule.Flat
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData)
variable {n : ℕ}
theorem ext_K {e : Fin n → ℕ} {u v : Fin n → ℂ} {f : G ℝ n → ℂ} (a : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) :
    ∃ g ∈ PrincipalSeriesSubmodule₂ (ch e v), ∀ k ∈ MaximalCompactGL ℝ n, g k = f k := by
  obtain ⟨g, -, gK, -, gP⟩ := (LocalHarmonicAnalysis.Lr.ext n).2.2 (ch e v) f (fun _ => qc _ _) fun t ht b k hk => by
    rw [PR_apply_mul_of_mem_KK a ht b]; congr 1
    exact Finset.prod_congr rfl fun c _ => (realCharacter_of_eq_one_or_neg_one _ _ ((diagonal_sign_of_maximalCompact_triangular ht b).2 c)).symm
  have fd := a.2.1
  unfold IsRightTranslationFinite at fd
  refine ⟨g, gP a.1 (Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k f) '' MaximalCompactGL ℝ n)).map
    (LinearMap.funLeft ℂ ℂ Subtype.val)) (Submodule.span_le.2 ?_)), gK⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨_, rightTranslate_mem_span_translates f k.2, funext fun x => by simp [rt, LinearMap.funLeft]⟩
theorem ex_B {P P' : Submodule ℂ (Fn n)} (c : ∀ f ∈ P, Continuous f) (c' : ∀ f ∈ P', Continuous f) :
    ∃ B : Fn n →ₗ⋆[ℂ] Fn n →ₗ[ℂ] ℂ, ∀ f₀ ∈ P', ∀ f ∈ P, B f₀ f = ipK f₀ f := by
  obtain ⟨π, hπ⟩ := (LinearMap.id : P →ₗ[ℂ] P).exists_extend
  obtain ⟨π', hπ'⟩ := (LinearMap.id : P' →ₗ[ℂ] P').exists_extend
  refine ⟨LinearMap.mk₂'ₛₗ _ (RingHom.id ℂ) (fun f₀ f => ipK (π' f₀).1 (π f).1)
    (fun f g x => by rw [map_add]; exact ipK_add_left (c' _ (π' f).2) (c' _ (π' g).2) (c _ (π x).2))
    (fun z f x => by rw [map_smul]; exact ipK_smul_left₂ _ _ _)
    (fun f x y => by rw [map_add]; exact ipK_add_right (c' _ (π' f).2) (c _ (π x).2) (c _ (π y).2))
    (fun z f x => by rw [map_smul]; exact ipK_smul_right _ _ _), fun f₀ a f b => ?_⟩
  have h1 : π f = ⟨f, b⟩ := LinearMap.congr_fun hπ ⟨f, b⟩
  have h2 : π' f₀ = ⟨f₀, a⟩ := LinearMap.congr_fun hπ' ⟨f₀, a⟩
  simp only [LinearMap.mk₂'ₛₗ_apply, h1, h2]
variable {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {ε : Fin β.r → ℕ}
theorem EU_hermitianDual_fst (i) : (InducingCharacterData β (hermitianDual a) ε i).1 = (InducingCharacterData β a ε i).1 := by
  simp only [InducingCharacterData, hermitianDual]
  rcases a (β.blk i) with ⟨c | c, x⟩
  · rfl
  · simp only; split_ifs <;> rfl
theorem kap_hermitianDual : kap β (hermitianDual a) = kap β a := rfl
theorem EU_hermitianDual_snd_of_ne (h : Card β a) (i) (x : ∀ q ∈ AA β, i ≠ q.a ∧ i ≠ q.b) :
    (InducingCharacterData β (hermitianDual a) ε i).2 = -conj (InducingCharacterData β a ε i).2 := by
  rcases hc : a (β.blk i) with ⟨c | c, w⟩
  · simp [InducingCharacterData, hermitianDual, hc]; ring
  · exfalso
    have := h (β.blk i)
    rw [hc] at this
    obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by rw [this]; simp [SymmetricPowerDeduction.RI.dim]) (⟨i, rfl⟩ : β.B (β.blk i))
    have e : β.blk y.1 = β.blk i := y.2
    rcases lt_or_gt_of_ne (fun z => hy (Subtype.ext z) : y.1 ≠ i) with l | l
    · exact (x ⟨y.1, i, succ h l e⟩ e).2 rfl
    · exact (x ⟨i, y.1, succ h l e.symm⟩ e.symm).1 rfl
theorem EU_hermitianDual_snd_of_mem_AA (h : Card β a) (q) (x : q ∈ AA β) : (InducingCharacterData β (hermitianDual a) ε q.a).2 = -conj (InducingCharacterData β a ε q.b).2 ∧
    (InducingCharacterData β (hermitianDual a) ε q.b).2 = -conj (InducingCharacterData β a ε q.a).2 := by
  obtain ⟨c, w, h1, -, e1, e2⟩ := EU_pair_eq_add_sub_half h ε x
  obtain ⟨c', w', h1', -, e1', e2'⟩ := EU_pair_eq_add_sub_half (a := hermitianDual a) h ε x
  simp only [hermitianDual, h1, Prod.mk.injEq, Sum.inr.injEq] at h1'
  obtain ⟨rfl, rfl⟩ := h1'
  simp only [e1, e2, e1', e2', map_sub, map_add, map_mul, map_div₀, conj_ofReal, conj_I, map_natCast, map_ofNat]
  constructor <;> (push_cast; ring)
end InducedModule.HermitianDualPairing
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D InducedModule.HermitianDualPairing InducedModule.Flat in
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData) in
theorem InducedModule.pairg : InducedModule.HermitianDualPairing := by
  intro n β a ε h
  have fin : Finite (Adj n) := .of_injective (fun p : Adj n => p.a) fun p q e => adj_ext e
  have gd' := good (a := hermitianDual a) h ε
  rw [standardModule_eq_discreteSubmodule h ε, standardModule_eq_discreteSubmodule (a := hermitianDual a) h ε]
  simp only [EU_hermitianDual_fst, kap_hermitianDual] at gd' ⊢
  have gd := good h ε
  obtain ⟨W, I⟩ := exists_principalSeriesIntertwiner_of_swaps (fun _ => rfl) gd (dj h) (AA β) (Set.toFinite _) le_rfl (fun i => (InducingCharacterData β (hermitianDual a) ε i).2)
    (EU_hermitianDual_snd_of_mem_AA h) (EU_hermitianDual_snd_of_ne h)
  have gk := isGK_PD gd
  have gk' := isGK_PD gd'
  refine ⟨fun f b => ?_, ?_⟩
  · obtain ⟨g, g1, g2⟩ := ext_K (v := fun i => (InducingCharacterData β (hermitianDual a) ε i).2) b.1
    exact ⟨g, ⟨g1, fun q x m y k hk => (Fc_congr_on_KK g2 m hk).trans (b.2 q x m y k hk)⟩, g2⟩
  obtain ⟨B, hB⟩ := ex_B (fun f b => C.continuous_of_smoothG₂ (gk f b).1) (fun f b => C.continuous_of_smoothG₂ (gk' f b).1)
  refine ⟨B.compl₂ W, fun f₀ a₀ f b => ⟨fun k hk => ?_, fun X => ?_, fun s => ⟨fun z => ?_, fun g₀ c₀ g c s' => ?_⟩⟩⟩ <;>
    simp only [LinearMap.compl₂_apply]
  · rw [hB _ ((gk' _ a₀).2.2.1 k hk) _ (I.mem _ ((gk _ b).2.2.1 k hk)), hB _ a₀ _ (I.mem _ b), I.rtK f b k hk, ipK_rt_rt _ _ hk]
  · rw [hB _ ((gk' _ a₀).2.2.2 X) _ (I.mem _ b), hB _ a₀ _ (I.mem _ ((gk _ b).2.2.2 X))]
    exact I.lie f₀ a₀ f b X
  · rw [hB _ a₀ _ (I.mem _ b), ipK_congr s fun _ _ => rfl]; exact I.pos f b z
  · rw [hB _ a₀ _ (I.mem _ c), hB _ c₀ _ (I.mem _ b), ipK_congr s fun _ _ => rfl, ipK_congr s' fun _ _ => rfl,
      I.sym f b g c, ipK_conj_symm]
end
end

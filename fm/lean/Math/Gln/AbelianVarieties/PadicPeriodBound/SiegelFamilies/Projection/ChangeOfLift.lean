import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Projection.FlatMatrix

open Filter Topology Finset Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.I
open Amb N
variable {q n g r : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] {Y : Amb q n g κ}

def monA {M : Type} [AddCommGroup M] (d : Fin r → M →+ M) (a : Fin r → ℕ) : M →+ M :=
  AddMonoidHom.mk' (mon (fun s => d s) a) fun x y => by
    have h := fun (f : M × M → M) h => mon_map (d := fun s (p : M × M) => (d s p.1, d s p.2)) (d' := fun s => d s) f h a (x, y)
    rw [← h (fun p => p.1 + p.2) (by simp), ← h Prod.fst (by simp), ← h Prod.snd (by simp)]
def nab (Y : Amb q n g κ) (ν : Fin n) : (Fin (g + g) → Y.A) →+ Fin (g + g) → Y.A :=
  .mk' (fun v s => Y.X.D ν (v s) + ∑ u, v u * Y.X.c ν u s) fun v w => by
    ext s; simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]; ring
omit [Fintype κ] in
theorem nabla_smul₂ (ν) (u : Y.A) (w) : nab Y ν (u • w) = Y.X.D ν u • w + u • nab Y ν w := by
  ext s; simp only [nab, AddMonoidHom.mk'_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, mul_assoc, ← mul_sum]; ring
theorem vec_eq {A : Type} [CommRing A] (v : Fin r → A) : v = ∑ u, v u • (1 : Mat A r) u := by
  ext s; simp [Finset.sum_apply, one_apply]
theorem dbl {E α β : Type} [NormedCommRing E] [IsUltrametricDist E] [CompleteSpace E] {u : α × β → E} {b : α → ℝ} (hb : Tendsto b cofinite (𝓝 0))
    (h1 : ∀ p, ‖u p‖ ≤ b p.1) (h2 : ∀ a, Summable fun c => u (a, c)) : Summable u := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_)
  refine (Set.Finite.biUnion (hb.eventually (gt_mem_nhds hε)) fun a _ =>
    Set.Finite.image (Prod.mk a) (NormedAddGroup.tendsto_nhds_zero.1 (h2 a).tendsto_cofinite_zero ε hε)).subset fun p hp => ?_
  exact Set.mem_biUnion (x := p.1) (fun z => hp ((h1 p).trans_lt z)) ⟨p.2, hp, rfl⟩

variable (h : Y.Ok)
include h
theorem derivation_comm_eq_nabla (ν x) : (fun s => Y.X.d s (Y.X.D ν x)) = nab Y ν fun s => Y.X.d s x := by
  ext s; simp only [derivation_liftedDerivation_commutator h, mul_comm (Y.X.c _ _ _)]; rfl
theorem nabla_comm₂ (μ ν v) : nab Y μ (nab Y ν v) = nab Y ν (nab Y μ v) := by
  have e : ∀ v s, nab Y μ (nab Y ν v) s - nab Y ν (nab Y μ v) s =
      ∑ u, v u * (nab Y μ (nab Y ν ((1 : Mx g Y.A) u)) s - nab Y ν (nab Y μ ((1 : Mx g Y.A) u)) s) := fun v s => by
    conv_lhs => rw [vec_eq v]
    simp only [map_sum, nabla_smul₂, map_add, Finset.sum_apply, ← sum_sub_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.rules.1.com.2.1 μ ν]
    exact sum_congr rfl fun _ _ => by ring
  ext s
  refine sub_eq_zero.1 ((e v s).trans (sum_eq_zero fun u _ => mul_eq_zero_of_right _ (coef h (.id _) (c' := 0)
    (c := fun u => nab Y μ (nab Y ν ((1 : Mx g Y.A) u)) s - nab Y ν (nab Y μ ((1 : Mx g Y.A) u)) s) (fun x => ?_) u)))
  refine (e _ s).symm.trans ?_
  simp [← derivation_comm_eq_nabla h, h.rules.1.com.2.1 μ ν]
theorem nabla_mem_baseRing {w : Fin (g + g) → Y.A} (hw : ∀ s, w s ∈ Y.X.L) (ν s) : nab Y ν w s ∈ Y.X.L :=
  add_mem ((h.rules.1.base.2 ν).1 _ (hw s)) (sum_mem fun u _ => mul_mem (hw u) ((h.rules.1.base.2 ν).2.1 _ _))
theorem gL (a u s) : mon (fun ν => nab Y ν) a ((1 : Mx g Y.A) u) s ∈ Y.X.L :=
  mon_mem (fun w : Fin (g + g) → Y.A => ∀ s, w s ∈ Y.X.L) (fun ν _ hw => nabla_mem_baseRing h hw ν) a (fun s => by rw [one_apply]; split_ifs <;> simp) s
theorem norm_iterated_baseDerivation_le (a x) : ‖mon (fun s => Y.X.D s) a x‖ ≤ ‖x‖ := mon_mem (‖·‖ ≤ ‖x‖) (fun s y hy => ((h.bd y).2 s).trans hy) a le_rfl

theorem nabla_smul_eq_sum_antidiagonal (F : Hm Y Y) (W : Y.A →+ Y.A) (hW : ∀ l ∈ Y.X.L, ∀ x, W (l * x) = F l * W x) (t : Fin n → Y.A) (s u w) (hw : ∀ s, w s ∈ Y.X.L)
    (c : Fin n →₀ ℕ) : Y.dp t c * W (mon (fun ν => nab Y ν) c (u • w) s) = ∑ p ∈ antidiagonal c,
      Y.dp t p.1 * W (mon (fun ν => Y.X.D ν) p.1 u) * (Y.dp t p.2 * F (mon (fun ν => nab Y ν) p.2 w s)) := by
  let f := fun v a => Y.dp t a * W (mon (fun ν => nab Y ν) a v s)
  let Q := fun (u : Y.A) w => ser (f (u • w)) - ser (fun a => Y.dp t a * W (mon (fun ν => Y.X.D ν) a u)) *
    ser fun a => Y.dp t a * F (mon (fun ν => nab Y ν) a w s)
  refine ser_mul (ode (K := ℚ_[q]) {f | ∃ u w, (∀ s, w s ∈ Y.X.L) ∧ f = Q u w} ?_ ?_ ⟨u, w, hw, rfl⟩) c
  · rintro _ ⟨u, w, hw, rfl⟩
    simp [Q, f, MvPowerSeries.coeff_mul, ser_coeff, dp_zero, mon_zero, -MvPowerSeries.coeff_zero_eq_constantCoeff, mul_comm u, hW _ (hw s), mul_comm (W u)]
  · rintro _ ⟨u, w, hw, rfl⟩ ν
    have e : ser (f (nab Y ν (u • w))) = ser (f (Y.X.D ν u • w)) + ser (f (u • nab Y ν w)) := by
      ext c
      rw [map_add, ser_coeff, ser_coeff, ser_coeff, ← mul_add, ← map_add, nabla_smul₂]
      exact congrArg (fun v : Fin (g + g) → Y.A => Y.dp t c * W (v s)) ((monA (nab Y) c).map_add _ _)
    have : MvPowerSeries.pderiv (R := Y.A) ν (Q u w) = t ν • (Q (Y.X.D ν u) w + Q u (nab Y ν w)) := by
      simp only [Q]
      rw [map_sub, Derivation.leibniz, pderiv_series_of_recurrence (dividedPower_term_succ (nabla_comm₂ h) t (fun v => W (v s)) _ ν), pderiv_series_of_recurrence (dividedPower_term_succ (nabla_comm₂ h) t (fun v => F (v s)) _ ν),
        pderiv_series_of_recurrence (dividedPower_term_succ h.rules.1.com.2.1 t W _ ν), e]
      simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (add_mem (Submodule.subset_span ⟨_, _, hw, rfl⟩) (Submodule.subset_span ⟨_, _, nabla_mem_baseRing h hw ν, rfl⟩))

variable {t : Fin n → Y.A} (ht : ‖t‖ < 1)
include ht
theorem dp_q (a : Fin n → ℕ) (m : ℕ) (hs : m + (∑ s, a s - 1) / 2 ≤ ∑ s, a s) : ‖Y.dp t a‖ ≤ qi q ^ m := by
  simpa using dp_le h qi0.le le_rfl (fun s _ => h.odd.2.2 _ ((norm_le_pi_norm t s).trans_lt ht)) (j := 0) (m := m) (by omega)
theorem dp_1 (a : Fin n → ℕ) : ‖Y.dp t a‖ ≤ 1 := by simpa using dp_q h ht a 0 (by omega)
theorem dp_0 (C : ℝ) : Tendsto (fun a => ‖Y.dp t a‖ * C) cofinite (𝓝 0) := by
  rw [← zero_mul C]
  refine (tendsto_zero_iff_norm_tendsto_zero.1 (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_)).mul_const C
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (qi1 (q := q))
  exact (fin_low n (2 * m)).subset fun a ha => by_contra fun z => ha ((dp_q h ht a m (by simp at z; omega)).trans_lt hm)
theorem summable_dividedPower_mul {f : (Fin n → ℕ) → Y.A} {C : ℝ} (hf : ∀ a, ‖f a‖ ≤ C) : Summable fun a => Y.dp t a * f a :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun a => nmul le_rfl (hf a)) (dp_0 h ht C))
theorem dp_L (hL : ∀ ν, t ν ∈ Y.X.L) (a) : Y.dp t a ∈ Y.X.L := by
  refine sat_nat h.sat.1 (Nat.prod_factorial_pos univ a).ne' (dp_1 h ht a) ?_
  rw [← map_natCast (algebraMap ℚ_[q] Y.A), ← Algebra.smul_def, dp, smul_inv_smul₀ (Nat.cast_ne_zero.2 (Nat.prod_factorial_pos univ a).ne')]
  exact prod_mem fun s _ => pow_mem (hL s) _
theorem hs_J {F : Hm Y Y} (hF : Mp F) (u s) : HasSum (fun a => Y.dp t a * F (mon (fun ν => nab Y ν) a ((1 : Mx g Y.A) u) s)) (Y.Jt F t u s) := by
  convert (summable_dividedPower_mul h ht fun a => (hF.1 _).trans (h.sat.1.2.1 _ (gL h a u s))).hasSum using 1
  exact tsum_congr fun a => congrArg (fun v : Fin (g + g) → Y.A => Y.dp t a * F (v s))
    (mon_map (d' := fun ν => nab Y ν) (fun N : Mx g Y.A => N u) (fun _ _ => rfl) a 1)
theorem key {F : Hm Y Y} (hF : Mp F) (W : Y.A →+ Y.A) (hW : ∀ l ∈ Y.X.L, ∀ x, W (l * x) = F l * W x) {S : Y.A → Y.A}
    (hS : ∀ x, HasSum (fun a => Y.dp t a * W (mon (fun ν => Y.X.D ν) a x)) (S x)) (s x) :
    HasSum (fun a => Y.dp t a * W (Y.X.d s (mon (fun ν => Y.X.D ν) a x))) (∑ u, S (Y.X.d u x) * Y.Jt F t u s) := by
  refine (congrArg (HasSum · _) (funext fun a => ?_)).mp (hasSum_sum fun u _ => hs_cauchy (hS (Y.X.d u x)) (hs_J h ht hF u s)
    (w := fun c => Y.dp t c * W (mon (fun ν => nab Y ν) c (Y.X.d u x • (1 : Mx g Y.A) u) s))
    (nabla_smul_eq_sum_antidiagonal h F W hW t s _ _ fun s => mon_zero (d := fun ν => nab Y ν) ((1 : Mx g Y.A) u) ▸ gL h 0 u s))
  rw [← mul_sum, ← map_sum, ← Finset.sum_apply, congrFun (mon_map (d' := fun ν => nab Y ν) (fun x s => Y.X.d s x) (derivation_comm_eq_nabla h) a x) s,
    vec_eq fun s => Y.X.d s x]
  exact congrArg (fun v : Fin (g + g) → Y.A => Y.dp t a * W (v s)) (map_sum (monA (nab Y) a) _ _).symm
theorem J_one {F : Hm Y Y} (hF : Mp F) (u s) : ‖Y.Jt F t u s - (1 : Mx g Y.A) u s‖ ≤ qi q := by
  refine norm_le_of_hasSum_of_forall_norm_le₂ ((hs_J h ht hF u s).sub (hasSum_ite_eq 0 _)) qi0.le fun a => ?_
  split_ifs with z
  · rw [z, dp_zero, mon_zero, one_apply]; split_ifs <;> simp
  · rw [sub_zero]
    have : ∑ s, a s ≠ 0 := fun e => z (funext fun s => sum_eq_zero_iff.1 e s (mem_univ _))
    exact norm_mul_le_of_le_one_right (by simpa using dp_q h ht a 1 (by omega)) ((hF.1 _).trans (h.sat.1.2.1 _ (gL h a u s)))

theorem shift_change_of_lift {F G F' G' : Hm Y Y} (hF : Mp F) (hF' : Mp F') {v} (a : Sh F G v) (f : ∀ x, HasSum (tm Y.X.D F t x) (F' x))
    (f' : ∀ x, HasSum (tm Y.X.D G t x) (G' x)) : Sh F' G' (Y.Jt F t *ᵥ v) := by
  have hd := h.rules.1.com.1
  have sl : Sml (Y.Jt F t *ᵥ v) := by
    have : ∀ u, ‖((Y.Jt F t - 1) *ᵥ v) u‖ < 1 := fun u =>
      (nonarchimedean_norm_sum_le₂ (s := univ) qi0.le fun s _ => norm_mul_le_of_le_one_right (J_one h ht hF u s) ((norm_le_pi_norm v s).trans a.1.1)).trans_lt qi1
    simpa [sub_mulVec] using isSmallShift_add a.1 ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun u => (this u).le, fun k => this _⟩
  obtain ⟨H, b⟩ := sh_ex h h hF'.1 sl
  let W := fun b => (F : Y.A →+ Y.A).comp (monH Y.X.d b)
  choose S hS using fun b x => summable_dividedPower_mul h ht fun a => show ‖W b (mon (fun ν => Y.X.D ν) a x)‖ ≤ _ from
    (hF.1 _).trans ((mon_le h _ _).trans (norm_iterated_baseDerivation_le h a x))
  have k : ∀ m x, HomogeneousDegreeSum m (fun b => Y.dp v b * S b x) = HomogeneousDegreeSum m (tm Y.X.d F' (Y.Jt F t *ᵥ v) x) := fun m => by
    induction m with
    | zero =>
      intro x
      rw [degreeSum_zero, degreeSum_zero, taylorTerm_zero, dp_zero, one_mul]
      exact (hS 0 x).unique ((congrArg (HasSum · _) (funext fun c => congrArg (Y.dp t c * F ·) (mon_zero _).symm)).mp (f x))
    | succ m ih =>
      intro x
      refine sub_eq_zero.1 (eq_zero_of_mul_natCast_eq_zero (K := ℚ_[q]) (Nat.succ_ne_zero m) ?_)
      rw [sub_mul, degreeSum_succ_taylorTerm h, sub_eq_zero, homogeneousDegreeSum_succ (v := fun s b => ∑ u, Y.Jt F t u s * v s * (Y.dp v b * S b (Y.X.d u x))) fun s b => ?_]
      · simp only [← ih]
        simp only [HomogeneousDegreeSum, mulVec, dotProduct, sum_mul, mul_sum]
        exact (sum_congr rfl fun _ _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm))
      · rw [mul_right_comm, dp_succ, (hS _ x).unique ((congrArg (HasSum · _) (funext fun c => congrArg (Y.dp t c * F ·) (mon_succ hd b s _).symm)).mp
          (key h ht hF (W b) (fun l hl x => (congrArg F (mon_L h hl b x)).trans (map_mul F _ _)) (hS b) s x)), mul_sum]
        exact sum_congr rfl fun _ _ => by ring
  refine (RingHom.ext fun x => ?_ : H = G') ▸ b
  obtain ⟨y, hy⟩ := dbl (u := fun p => Y.dp t p.1 * tm Y.X.d F v (mon (fun ν => Y.X.D ν) p.1 x) p.2) (dp_0 h ht ‖x‖)
    (fun p => nmul le_rfl ((norm_taylorTerm_le h hF.1 a.1 _ _).trans ((E0_le h _ _).trans (norm_iterated_baseDerivation_le h _ x)))) fun c => (a.2 (mon (fun ν => Y.X.D ν) c x)).summable.mul_left (Y.dp t c)
  have h1 := hy.prod_fiberwise (g := tm Y.X.D G t x) fun c => (a.2 (mon (fun ν => Y.X.D ν) c x)).mul_left (Y.dp t c)
  have h2 := hasSum_homogeneousDegreeSum (((Equiv.prodComm _ _).hasSum_iff.2 hy).prod_fiberwise (g := fun c => Y.dp v c * S c x) fun c => by
    have := (hS c x).mul_left (Y.dp v c)
    simp only [mul_left_comm (Y.dp v c)] at this
    exact this)
  simp only [k] at h2
  rw [(f' x).unique h1]
  exact (hasSum_homogeneousDegreeSum (u := tm Y.X.d F' _ x) (b.2 x)).unique h2

end MumfordTateTateForms.LG.LevelRing.I

namespace MumfordTateTateForms.LG.LevelRing
open Amb N I
theorem movRow_of : MovRow := by
  intro q n n' g _ κ _ Y Y' h _ F T t ⟨hS, w, hT, hW⟩ ht hL
  have hD := h.rules.1.com.2.1
  have le : ∀ a c x, ‖F a (mon (fun ν => Y.X.D ν) c x)‖ ≤ ‖x‖ := fun a c x => ((hS a).1.1 _).trans (norm_iterated_baseDerivation_le h c x)
  choose F' f using fun a => ex_hom (F a) t hD fun x => summable_dividedPower_mul h ht fun c => le a c x
  have LG : ∀ a x, x ∈ Y.X.L → x ∈ Y.X.G {a} := fun a x hx => chart_subring_le_extended_chart_subring h _ (base_subring_le_chart_subring h _ hx)
  have mp : ∀ a, Mp (F' a) := fun a => ⟨fun x => norm_le_of_hasSum_of_forall_norm_le₂ (f a x) (norm_nonneg _) fun c => nml (dp_1 h ht c) (le a c x), fun x hx =>
    hs_mem h.sat.1.1 (f a x) fun c => mul_mem (dp_L h ht hL c) ((hS a).1.2 _ (mon_mem (· ∈ Y.X.L) (fun ν => (h.rules.1.base.2 ν).1) c hx))⟩
  refine ⟨F', fun i => ⟨f i, ?_⟩⟩
  have e : ∀ a, Y.Jt (F a) t = Y.Jt (F i) t := fun a => Matrix.ext fun u s => (hs_J h ht (hS a).1 u s).unique (by
    simpa only [((hS a).2.2 i).1 _ (gL h _ u s)] using hs_J h ht (hS i).1 u s)
  have sh := fun a b => e a ▸ shift_change_of_lift h ht (hS a).1 (mp a) ((hW a).2.2 b) (f a) (f b)
  have ky := fun a => e a ▸ key h ht (hS a).1 (F a) (fun l _ x => map_mul (F a) l x) (f a)
  have JL : ∀ u s, Y.Jt (F i) t u s ∈ Y.X.L := fun u s =>
    hs_mem h.sat.1.1 (hs_J h ht (hS i).1 u s) fun c => mul_mem (dp_L h ht hL c) ((hS i).1.2 _ (gL h c u s))
  generalize Y.Jt (F i) t = J at sh ky JL
  refine ⟨fun a => ⟨mp a, fun x hx => hs_mem (clG h _) (f a x) fun c => mul_mem (LG a _ (dp_L h ht hL c))
    ((hS a).2.1 _ (mon_mem (· ∈ Y.X.G {a}) (fun ν y hy => liftedDerivation_mem_extendedChartRing h hy ν) c hx)), fun b => sh_cg h h (mp a).1 (sh a b)⟩, fun a => J *ᵥ w a,
    fun s u => sum_mem (t := univ) fun v _ => mul_mem (JL s v) (hT v u), fun a => ⟨fun s => sum_mem (t := univ) fun v _ => mul_mem (LG a _ (JL s v)) ((hW a).1 v), fun x τ => ?_,
      fun b => mulVec_sub J _ _ ▸ sh a b⟩⟩
  have h1 := hs_der hD (f a) (Y.X.d τ) (fun x => (h.bd x).1 τ) x
  simp only [h.rules.1.base.1 τ _ (hL _), mul_zero, sum_const_zero, sub_zero, (hW a).2.1 _ τ, mul_sum, ← mul_assoc] at h1
  rw [h1.unique (hasSum_sum fun s _ => (ky a s x).mul_right _)]
  simp only [Matrix.add_apply, dM, of_apply, mul_apply, mulVec, dotProduct, map_sum, d_L h (JL _ _), ← sum_add_distrib, ← mul_add, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

end MumfordTateTateForms.LG.LevelRing

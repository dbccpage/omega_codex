import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Annulus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedFunctions
noncomputable section
open Filter Topology IsUltrametricDist
namespace ArtinSoluble.L
open Chars
variable {C V : Type} [NontriviallyNormedField C] [CompleteSpace C] [NormedAddCommGroup V] [NormedSpace C V] [IsUltrametricDist V]
namespace BoundedVanishing

theorem step (W : Submodule C V) (fg : W.FG) (e : V) {a b : ℝ} (a0 : 0 < a) (ab : a < b) (l : V →ₗ[C] C)
    (h : ∀ x ∈ W, ‖l x‖ ≤ a * ‖x‖) : ∃ m : V →ₗ[C] C, (∀ x ∈ W, m x = l x) ∧ ∀ x ∈ W ⊔ C ∙ e, ‖m x‖ ≤ b * ‖x‖ := by
  have := Module.Finite.iff_fg.2 fg
  by_cases he : e ∈ W
  · exact ⟨l, fun _ _ => rfl, fun x k => (h x (sup_le le_rfl ((W.span_singleton_le_iff_mem e).2 he) k)).trans (by gcongr)⟩
  have b0 := a0.trans ab
  have d0 := (W.closed_of_finiteDimensional.notMem_iff_infDist_pos W.nonempty).1 he
  obtain ⟨w, hw, lt⟩ := (Metric.infDist_lt_iff W.nonempty).1 ((lt_div_iff₀' a0).2 (mul_lt_mul_of_pos_right ab d0))
  rw [lt_div_iff₀' a0] at lt
  obtain ⟨m, m1, m2⟩ := LinearMap.exists_extend_of_notMem (l ∘ₗ W.subtype) he (l w)
  replace m1 (x) (k : x ∈ W) : m x = l x := LinearMap.congr_fun m1 ⟨x, k⟩
  have key (y) (k : y ∈ W) : ‖m (e - y)‖ ≤ b * ‖e - y‖ := by
    rw [map_sub, m2, m1 y k, ← map_sub]
    grw [h _ (sub_mem hw k), ← dist_eq_norm, ← dist_eq_norm, _root_.dist_triangle_max w e y, mul_max_of_nonneg _ _ a0.le, dist_comm w]
    exact max_le (lt.le.trans (by grw [Metric.infDist_le_dist_of_mem k])) (by gcongr)
  refine ⟨m, m1, fun x hx => ?_⟩
  obtain ⟨y, hy, _, hz, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  by_cases c0 : c = 0
  · rw [c0, zero_smul, add_zero, m1 y hy]; exact (h y hy).trans (by gcongr)
  rw [show y + c • e = c • (e - -c⁻¹ • y) by simp [c0, add_comm], map_smul, norm_smul, norm_smul, mul_left_comm]
  grw [key _ (W.smul_mem _ hy)]

variable (C) in
theorem hahn {s : Set V} (hs : s.Countable) {v : V} (v0 : v ≠ 0) :
    ∃ (W : Submodule C V) (l : W →L[C] C) (h : v ∈ W), IsClosed (W : Set V) ∧ s ⊆ W ∧ l ⟨v, h⟩ ≠ 0 := by
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.1 hs
  let W (n : ℕ) : Submodule C V := Nat.rec (motive := fun _ => Submodule C V) (Submodule.span C {v}) (fun n W => W ⊔ Submodule.span C {e n}) n
  have mono : Monotone W := monotone_nat_of_le_succ fun _ => le_sup_left
  have fd (n : ℕ) : (W n).FG := by
    induction n with
    | zero => exact Submodule.fg_span_singleton v
    | succ n ih => exact ih.sup (Submodule.fg_span_singleton _)
  obtain ⟨a, sm, ha, -⟩ := exists_seq_strictMono_tendsto' (lt_add_one ‖v‖⁻¹)
  choose! f f1 f2 using fun n => step (W n) (fd n) (e n) (lt_of_le_of_lt (by positivity) (ha n).1) (sm n.lt_succ_self)
  obtain ⟨l₀, h0⟩ := Module.Projective.exists_dual_eq_one C v0
  let l (n : ℕ) : V →ₗ[C] C := n.rec l₀ f
  have bd (n) : ∀ x ∈ W n, ‖l n x‖ ≤ a n * ‖x‖ := by
    induction n with
    | succ n ih => exact f2 n _ ih
    | zero =>
      intro x h
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
      grw [← (ha 0).1.le]; simp [l, h0, norm_smul, v0, mul_left_comm _ ‖c‖]
  have lim {n x} (h : x ∈ W n) : Tendsto (l · x) atTop (𝓝 (l n x)) :=
    tendsto_atTop_of_eventually_const (i₀ := n) (Nat.le_induction rfl fun m k ih => (f1 m _ (bd m) x (mono k h)).trans ih)
  let U := ⨆ n, W n
  choose n hn using fun x : U => (Submodule.mem_iSup_of_directed W mono.directed_le).1 x.2
  let L := (linearMapOfTendsto (fun x : U => l (n x) x) (l · ∘ₗ U.subtype) (tendsto_pi_nhds.2 fun x => lim (hn x))).mkContinuous (‖v‖⁻¹ + 1)
    fun x => (bd _ _ (hn x)).trans (mul_le_mul_of_nonneg_right (ha _).2.le (norm_nonneg _))
  let i : U →ₗᵢ[C] U.topologicalClosure := ⟨Submodule.inclusion U.le_topologicalClosure, fun _ => rfl⟩
  have m : v ∈ W 0 := Submodule.mem_span_singleton_self v
  let x : U := ⟨v, le_iSup W 0 m⟩
  refine ⟨_, L.extend i.toContinuousLinearMap, (i x).2, isClosed_closure, he.trans (Set.range_subset_iff.2 fun n =>
    subset_closure (le_iSup W (n + 1) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))), ne_zero_of_eq_one ?_⟩
  exact (L.extend_eq (e := i.toContinuousLinearMap) ((denseRange_inclusion_iff (subset_closure (s := (U : Set V)))).2 le_rfl)
    i.isometry.isUniformInducing x).trans ((tendsto_nhds_unique (lim (hn x)) (@lim 0 v m)).trans h0)

variable [IsUltrametricDist C]

theorem strassmann_circle {ι : Type} (s : Finset ι) {r ρ : ℝ} (r0 : r ≠ 0) (ρ0 : 0 ≤ ρ) (lo : ℤ) {a : ℤ → C} {x : ι → C} (inj : x.Injective)
    (h : ∀ i ∈ s, ‖x i‖ = r ∧ HasSum (fun m => a m * x i ^ m) 0) (k : ∀ m, m < lo ∨ lo + s.card ≤ m → ‖a m‖ * r ^ m ≤ ρ) (m) :
    ‖a m‖ * r ^ m ≤ ρ := by
  induction s using Finset.cons_induction generalizing a x r m with
  | empty => exact k m (by simp; omega)
  | cons i s hi ih =>
    obtain ⟨⟨rfl, z⟩, h⟩ := (Finset.forall_mem_cons _ _).1 h
    have x0 := norm_ne_zero_iff.1 r0
    simp only [← norm_zpow, ← norm_mul, Finset.card_cons] at k ⊢
    choose b hb using fun m => show Summable fun j => if m < j then a j * x i ^ j else 0 from
      (z.summable.indicator (.Ioi m)).congr fun j => by simp [Set.indicator_apply]
    have e (m) : a m * x i ^ m = b (m - 1) - b m := (hasSum_ite_eq m _).unique <| ((hb (m - 1)).sub (hb m)).congr_fun fun j => by grind
    have bd {m} {ε : ℝ} (ε0 : 0 ≤ ε) (k : (∀ j ≤ m, ‖a j * x i ^ j‖ ≤ ε) ∨ ∀ j > m, ‖a j * x i ^ j‖ ≤ ε) : ‖b m‖ ≤ ε := by
      rcases k with k | k
      · rw [← norm_neg, ← zero_sub, ← (z.sub (hb m)).tsum_eq]
        refine norm_tsum_le_of_forall_le fun j => ?_
        split_ifs; exacts [by simpa, by simpa using k j (by omega)]
      · rw [← (hb m).tsum_eq]
        refine norm_tsum_le_of_forall_le fun j => ?_
        split_ifs; exacts [k j ‹_›, by simpa]
    have null : Tendsto b cofinite (𝓝 0) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε ε0 => by
      have := Metric.nhds_basis_closedBall.tendsto_right_iff.1 z.summable.tendsto_cofinite_zero ε ε0
      simp only [Int.cofinite_eq, eventually_sup, mem_closedBall_zero_iff] at this ⊢
      exact ⟨(eventually_forall_le_atBot.2 this.1).mono fun _ k => bd ε0.le (.inl k),
        (eventually_forall_ge_atTop.2 this.2).mono fun _ k => bd ε0.le (.inr fun j h => k j h.le)⟩
    replace ih := @ih 1 one_ne_zero b (x · / x i) (fun _ _ e => inj ((div_left_inj' x0).1 e)) fun j hj => by
      have n1 : ‖x j / x i‖ = 1 := by rw [norm_div, (h j hj).1, div_self r0]
      obtain ⟨y, hy⟩ : Summable fun m => b m * (x j / x i) ^ m := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
        rw [tendsto_zero_iff_norm_tendsto_zero] at null ⊢
        simpa only [norm_mul, norm_zpow, n1, one_zpow, mul_one] using null
      have := (h j hj).2.unique <| ((((Equiv.subRight 1).hasSum_iff.2 hy).mul_right (x j / x i)).sub hy).congr_fun fun m => by
        simp only [Function.comp, Equiv.subRight_apply]
        rw [mul_assoc, ← zpow_add_one₀ (norm_ne_zero_iff.1 (ne_zero_of_eq_one n1)), sub_add_cancel, ← sub_mul, ← e, div_zpow]; field_simp
      exact ⟨n1, eq_zero_of_mul_eq_self_right (div_ne_one_of_ne (inj.ne (ne_of_mem_of_not_mem hj hi))) (sub_eq_zero.1 this.symm) ▸ hy⟩
    simp only [one_zpow, mul_one] at ih
    replace ih := ih fun m h => bd ρ0 (h.imp (fun _ j _ => k j (by omega)) fun _ j _ => k j (by omega))
    rw [e, sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (by simp [ih])

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C] {E : Edge p G}

theorem conjugates (z : Roots p C) (x : ℚ_[p]) (h : (z.e (.ofAdd x) : C) ≠ 1) : ∃ s : Finset C,
    ‖(z.e (.ofAdd x) : C) - 1‖ ^ s.card = (p : ℝ)⁻¹ ∧ ∀ w ∈ s, ‖w - 1‖ = ‖(z.e (.ofAdd x) : C) - 1‖ ∧ ∃ ζ : Roots p C, ζ.e (.ofAdd x) = w := by
  have pw (i : ℕ) (x : ℚ_[p]) : z.e (.ofAdd x) ^ i = z.e (.ofAdd (i * x)) := by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (show (1 : ℝ) < p from mod_cast hp.out.one_lt)
  have e : (z.e (.ofAdd x) : C) ^ p ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, pw, Units.val_eq_one, z.ker]; simpa using inv_mul_le_one_of_le₀ hn.le (by positivity)
  obtain ⟨_ | k, -, o⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one e)
  · exact (h (orderOf_eq_one_iff.1 o)).elim
  have P := o ▸ IsPrimitiveRoot.orderOf (z.e (.ofAdd x) : C)
  have le {v w : C} (a : IsPrimitiveRoot v (p ^ (k + 1))) (b : IsPrimitiveRoot w (p ^ (k + 1))) : ‖w - 1‖ ≤ ‖v - 1‖ := by
    obtain ⟨i, -, rfl⟩ := a.eq_pow_of_pow_eq_one b.1
    exact Pow.pow_sub_one_le (Pow.lt_of_pow p (show ‖v ^ p ^ (k + 1) - 1‖ < 1 by simp [a.1])).le le_rfl i
  have eq (w) (b : w ∈ primitiveRoots (p ^ (k + 1)) C) := have b := isPrimitiveRoot_of_mem_primitiveRoots b; (le P b).antisymm (le b P)
  refine ⟨_, ?_, fun w b => ⟨eq w b, ?_⟩⟩
  · have := congrArg norm (Polynomial.eval_one_cyclotomic_prime_pow (R := C) (p := p) k)
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots P, Pow.norm_p] at this
    rw [← Finset.prod_eq_pow_card eq]; simp [← this, Polynomial.eval_prod, norm_sub_rev]
  obtain ⟨i, -, co, rfl⟩ := P.isPrimitiveRoot_iff.1 (isPrimitiveRoot_of_mem_primitiveRoots b)
  refine ⟨⟨z.e ^ i, fun y => ?_⟩, by simp⟩
  rw [ContinuousMonoidHom.pow_apply, pw, z.ker, norm_mul, Padic.norm_natCast_eq_one_iff.2 co.coprime_mul_left_right.symm, one_mul]

variable [IsAlgClosed C]

theorem along (hD : E.D = ⊤) {f : Chars G C → C} (hf : E.OverFun f) (h : ∃ᶠ n in atTop, ∀ ζ : Roots p C, f (E.θ ζ n) = 0) :
    ∀ᶠ χ in E.along 1, f χ = 0 := by
  obtain ⟨z⟩ : Nonempty (Roots p C) := inferInstance
  obtain ⟨M, hM⟩ := hf.2
  replace hM := hf.1.norm_lcoeff_le hD (E.along_le 1 hM)
  rw [hf.1.along_eq_zero_iff hD]
  obtain ⟨c, hc⟩ := hf.1
  have p0 := Pow.inv_p_pos p
  have ev := (E.tendsto_θ z).eventually (E.eventually_nearSet C (c + 1))
  have sum {ζ n} (k : E.θ ζ n ∈ E.nearSet C (c + 1)) : HasSum (fun m => E.lcoeff f m 1 * E.t (E.θ ζ n) ^ m) (f (E.θ ζ n)) := by
    simpa only [Edge.lcoeff_congr (χ := E.θ ζ n) (δ := 1) fun _ => E.θ_eq_one ζ n] using hc.hasSum hD k
  have key (M : ℝ) (M0 : 0 < M) (hM : ∀ m, ‖E.lcoeff f m 1‖ ≤ M) (m) : ‖E.lcoeff f m 1‖ ≤ M * (p : ℝ)⁻¹ := by
    obtain ⟨n₀, h0⟩ := ev.exists
    obtain ⟨lo, l0, hlo⟩ := ((eventually_le_atBot 0).and (eventually_forall_le_atBot.2 (NormedAddGroup.tendsto_nhds_zero.1
      ((sum h0).summable.tendsto_cofinite_zero.mono_left atBot_le_cofinite) _ (mul_pos M0 p0)))).exists
    have l := (E.tendsto_norm_t C).comp (E.tendsto_θ z)
    have l' (a : ℝ) (m : ℤ) : Tendsto (fun n => a * ‖E.t (E.θ z n)‖ ^ m) atTop (𝓝 a) := by simpa using (l.zpow₀ m (by simp)).const_mul a
    refine le_of_tendsto_of_tendsto_of_frequently (l' _ m) (l' _ lo) (h.mp ?_)
    filter_upwards [ev, l.eventually_const_le (E.norm_t_lt (E.θ z n₀))] with n hn (le : _ ≤ ‖_‖) h
    have r0 := norm_pos_iff.2 (E.t_ne_zero hn)
    have r1 := (E.norm_t_lt (E.θ z n)).le
    have et (ζ : Roots p C) : E.t (E.θ ζ n) = ζ.e (.ofAdd ((E.ℓ E.γ).toAdd / (p : ℚ_[p]) ^ n)) - 1 := by rw [Edge.t, E.θ_apply]
    obtain ⟨s, s1, s2⟩ := conjugates z _ (sub_ne_zero.1 (et z ▸ E.t_ne_zero hn))
    rw [← et] at s1 s2
    refine strassmann_circle s (a := (E.lcoeff f · 1)) r0.ne' (by positivity) lo (sub_left_injective (b := 1)) (fun w k => ?_) ?_ m
    · obtain ⟨e, ζ, rfl⟩ := s2 w k
      rw [← et] at e ⊢
      exact ⟨e, h ζ ▸ sum ⟨e ▸ hn.1, fun d _ k => by simp [E.θ_eq_one _ _ k]⟩⟩
    rintro j (k | k)
    · refine (le_trans ?_ (hlo j k.le).le).trans (le_mul_of_one_le_right (by positivity) (one_le_zpow_of_nonpos₀ r0 r1 l0))
      obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat (k.le.trans l0)
      have := norm_pos_iff.2 (E.t_ne_zero h0)
      simp only [zpow_neg, zpow_natCast, norm_mul, norm_inv, norm_pow]; gcongr
    · grw [hM, zpow_le_zpow_right_of_le_one₀ r0 r1 k, zpow_add₀ r0.ne', zpow_natCast, s1]; linarith
  have this (n : ℕ) : ∀ m, ‖E.lcoeff f m 1‖ ≤ max M 1 * (p : ℝ)⁻¹ ^ n := by
    induction n with
    | zero => simp [hM]
    | succ n ih => rw [pow_succ, ← mul_assoc]; exact key _ (by positivity) ih
  intro m
  simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one p0.le (Pow.inv_p_lt p)).const_mul _) (this · m)

end BoundedVanishing
namespace Edge
variable [IsUltrametricDist C] {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C]
  {E : Edge p G} {f : Chars G C → V} {c : ℕ}

theorem HolAt.exists_scalar [NeZero c] (h : E.HolAt c f) {χ₀} (ne : f χ₀ ≠ 0) :
    ∃ (g : Chars G C → C) (M : NNReal), E.HolAt c g ∧ g χ₀ ≠ 0 ∧ ∀ χ, ‖g χ‖ ≤ M * ‖f χ‖ := by
  classical
  obtain ⟨r, -, r1, lr⟩ := exists_seq_strictMono_tendsto (1 : ℝ)
  choose a k H using fun n => h (ball C .univ (r n)) (affinoid_ball (r1 n)) _ (sub_pos.2 (r1 n))
  replace H {U} (hU : Affinoid U) {ε : ℝ} (ε0 : 0 < ε) : ∃ n, ∀ χ ∈ U ∩ E.nearSet C c, ‖f χ - (E.t χ ^ k n)⁻¹ • poly (a n) χ‖ < ε := by
    obtain ⟨ρ, -, ρ1, sub⟩ := hU.subset_ball (p := p)
    obtain ⟨n, h1, h2⟩ := ((lr.eventually_const_le ρ1).and (lr.eventually_const_lt (sub_lt_self 1 ε0))).exists
    exact ⟨n, fun χ k => (H n χ ⟨fun g m => (sub k.1 g m).trans h1, k.2⟩).trans_lt (by linarith)⟩
  obtain ⟨W, l, m, cl, sub, l0⟩ := BoundedVanishing.hahn C (Set.countable_iUnion fun n => (a n).finite_range.countable) ne
  have e (n) : ∃ b : G →₀ W, ∀ χ : Chars G C, poly (a n) χ = poly b χ :=
    ⟨⟨(a n).support, fun g => ⟨a n g, sub (Set.mem_iUnion.2 ⟨n, g, rfl⟩)⟩, by simp⟩, fun χ => by simp [poly, Finsupp.sum]⟩
  choose b e using e
  simp only [e] at H
  have mem (χ) (hχ : χ ∈ E.nearSet C c) : f χ ∈ W := cl.closure_subset <| Metric.mem_closure_iff.2 fun ε ε0 => by
    obtain ⟨ρ, -, ρ1, m⟩ := Chars.exists_ball (p := p) χ
    obtain ⟨n, h⟩ := H (affinoid_ball ρ1) ε0
    exact ⟨_, W.smul_mem _ (poly (b n) χ).2, (dist_eq_norm _ _).trans_lt (h χ ⟨m, hχ⟩)⟩
  refine ⟨fun χ => l (if h : f χ ∈ W then ⟨_, h⟩ else 0), ‖l‖₊, .map l fun U hU ε ε0 => ?_, by simpa [m], fun χ => l.le_opNorm_of_le ?_⟩
  · obtain ⟨n, h⟩ := H hU ε0
    exact ⟨b n, k n, fun χ k => by simpa [mem χ k.2] using (h χ k).le⟩
  · split_ifs <;> simp

end Edge
namespace Edge
variable {C V : Type} [NontriviallyNormedField C] [CompleteSpace C] [NormedAddCommGroup V] [NormedSpace C V] [IsUltrametricDist V] [IsAlgClosed C]
  [IsUltrametricDist C] {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C]
  {E : Edge p G} {f : Chars G C → V}
open Laurent

theorem ann_all (E : Edge p G) (c : ℕ) : ∀ᶠ χ in E.near C, ∀ f : Chars G C → C, E.HolAt (c + 1) f →
    Ann ‖E.t χ‖ fun x => f (E.centre χ * E.top.line x) := by
  obtain ⟨d, hd⟩ := (HolNear.t_inv (C := C)).comp E.isHom_top
  obtain ⟨m, hm⟩ := E.top.exists_pow_le C (d := E.γ) trivial E.ℓ_γ
  filter_upwards [E.eventually_nearSet C 1, E.eventually_nearSet C (m * (c + 1)), (E.tendsto_t_near_rim C).eventually
    (eventually_rim_forall_norm_le ((E.top.tendsto_line C).eventually (hm.and (E.top.eventually_nearSet C (d + 1)))))] with χ h0 h k f hf
  refine hf.ann' E.top_D (norm_pos_iff.2 (E.t_ne_zero h0)) (fun x x0 x1 => E.centre_mul_mem h (E.top.line_spec x1).2 ?_) ?_
  · rw [pow_mul]; gcongr
    refine le_trans ?_ (k x x0 x1).1
    rw [E.top.t_line x1]; gcongr
  · have := hd.ann E.top_D (k _ le_rfl (E.norm_t_lt χ)).2
    simp only [centre, E.top.t_line (E.norm_t_lt χ), div_self', one_mul] at this
    simp only [t_centre_mul]
    exact this

theorem OverFun.eq_zero_scalar {g : Chars G C → C} (o : E.OverFun g) (δ : Chars G C)
    (e : ∀ ξ, IsOfFinOrder ξ → ∃ᶠ n in atTop, ∀ ζ : Roots p C, g (E.θ ζ n * (δ * ξ)) = 0) : ∀ᶠ χ in E.near C, g χ = 0 := by
  suffices k : BDense {δ : Chars G C | ∀ᶠ χ in E.along δ, g χ = 0} from o.eq_zero_of_along k fun _ h => h
  refine (BDense.finOrder (p := p)).translate δ fun ξ k => ?_
  replace e := e ξ k
  generalize δ * ξ = ψ at e
  replace o := o.affine ψ E.isHom_top
  simp only [show ∀ χ : Chars G C, χ.comp (.id G) = χ from fun _ => rfl] at o
  have z := BoundedVanishing.along E.top_D o
    (e.mono fun n e ζ => by rw [mul_comm, top_θ, e])
  rw [Set.mem_setOf_eq, ← top_along]
  rw [along, eventually_inf_principal] at z ⊢
  filter_upwards [(E.top.tendsto_mul ψ⁻¹).eventually z] with χ h k
  rw [mul_inv_cancel_left] at h
  refine h fun g e => ?_
  show (ψ g)⁻¹ * χ g = 1
  rw [k g e, inv_mul_cancel]

theorem OverFun.eq_zero_of_θ (h : E.OverFun f) (δ : Chars G C)
    (e : ∀ ξ, IsOfFinOrder ξ → ∃ᶠ n in atTop, ∀ ζ : Roots p C, f (E.θ ζ n * (δ * ξ)) = 0) : ∀ᶠ χ in E.near C, f χ = 0 := by
  have := rim_neBot_of_pos p C one_pos
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  obtain ⟨⟨c, h⟩, B, hB⟩ := h
  filter_upwards [E.ann_all c, E.eventually_nearSet C 1] with χ ann near
  by_contra ne
  obtain ⟨g, M, hg, g0, le⟩ := h.exists_scalar ne
  have o : E.OverFun g := ⟨⟨c, hg⟩, M * B, hB.mono fun χ k => by grw [le, k]⟩
  replace le (χ) (k : f χ = 0) : g χ = 0 := by simpa [k] using le χ
  have k := o.eq_zero_scalar δ fun ξ k => (e ξ k).mono fun n h ζ => le _ (h ζ)
  replace k := k.filter_mono (E.along_le χ)
  · obtain ⟨a, ha⟩ := (ann g hg).exists_series (E.t_ne_zero near) (E.norm_t_lt χ)
    obtain ⟨x, x1, hx⟩ : ∃ x : C, ‖x‖ < 1 ∧ E.centre χ * E.top.line x = χ :=
      ⟨_, E.top.norm_t_lt (E.line (E.t χ)), by rw [line_t E.top_D (E.line_spec (E.norm_t_lt χ)).2, centre_mul_line]⟩
    have x0 : ‖E.t χ‖ ≤ ‖x‖ := by rw [← hx, t_centre_mul]; exact line_mem_ball E.top_D x1 le_rfl _ trivial
    have hr := (eventually_rim_lt_norm C (E.norm_t_lt χ)).mono fun y h => ha y h.1.le h.2
    rw [← along_centre, ← top_along, eventually_along E.top_D] at k
    have e (m) := norm_le_zero_iff.1 (cauchy_norm_coeff_le_of_eventually_rim (hr.and (k.mono fun _ => norm_le_zero_iff.2)) m)
    exact g0 (by simpa [hx, e] using (ha x x0 x1).tsum_eq.symm)

end Edge
end ArtinSoluble.L

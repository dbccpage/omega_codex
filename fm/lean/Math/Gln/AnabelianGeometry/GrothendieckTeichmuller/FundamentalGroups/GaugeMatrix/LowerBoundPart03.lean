import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.LowerBoundPart02

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem joinedIn_allScalingsAdmissible_smul {K : Type} {w : K → V} (h : allScalingsAdmissible w) {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    JoinedIn {w | allScalingsAdmissible w} w (c • w) := by
  refine JoinedIn.of_segment_subset ?_
  rintro _ ⟨a, b, ha, hb, ab, rfl⟩
  rw [smul_smul, ← add_smul]
  refine allScalingsAdmissible_smul h ⟨?_, ?_⟩
  · nlinarith [hc.1, hc.2, mul_nonneg ha (sub_nonneg.2 hc.2)]
  · nlinarith [hc.1, hc.2, mul_nonneg hb (sub_nonneg.2 hc.2)]

theorem eq_zero_of_convex_comb_sign_rm_eq_zero (g : SL(2, ℤ)) (σ a b : ℝ) (hσ : σ * σ = 1) (ht : 0 ≤ σ * (g.1 0 0 + g.1 1 1))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a + b = 1) (v : V) (h : a • v + b • σ • rm v g = 0) : v = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [rm, vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
  have d : (g.1 0 0 : ℝ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have D : 0 < a * a + a * b * (σ * (g.1 0 0 + g.1 1 1)) + b * b := by
    have := mul_nonneg (mul_nonneg ha hb) ht
    nlinarith [sq_nonneg (a - b)]
  ext k
  fin_cases k
  · refine (mul_eq_zero.1 (?_ : _ * v 0 = 0)).resolve_left D.ne'
    linear_combination (a + b * σ * g.1 1 1) * h0 - (b * σ * g.1 1 0) * h1 - b * b * v 0 * hσ
      - b * b * σ * σ * v 0 * d
  · refine (mul_eq_zero.1 (?_ : _ * v 1 = 0)).resolve_left D.ne'
    linear_combination (a + b * σ * g.1 0 0) * h1 - (b * σ * g.1 0 1) * h0 - b * b * v 1 * hσ
      - b * b * σ * σ * v 1 * d

theorem exists_sign_joinedIn_allScalingsAdmissible_rm {K : Type} [Finite K] {w : K → V} (h : dgeLin w) (hn : ∀ i, ‖w i‖ < 1) (g : SL(2, ℤ)) :
    ∃ s : K → ℤˣ, JoinedIn {w | allScalingsAdmissible w} w fun i => ((s i : ℤ) : ℝ) • rm (w i) g := by
  have := Fintype.ofFinite K
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, (0 : ℝ) ≤ ((σ : ℤ) : ℝ) * (g.1 0 0 + g.1 1 1) := by
    rcases le_total (0 : ℝ) (g.1 0 0 + g.1 1 1) with a | a
    · exact ⟨1, by simpa using a⟩
    · exact ⟨-1, by simp; linarith⟩
  have h2 : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with a | a <;> simp [a]
  refine ⟨fun _ => σ, ?_⟩
  have hs := allScalingsAdmissible_of_lin_of_norm_lt_one h hn
  have hs' := allScalingsAdmissible_sign_smul_rm g (fun _ => σ) hs
  set w' : K → V := fun i => ((σ : ℤ) : ℝ) • rm (w i) g with hw'
  have p : 0 < 1 + ‖w'‖ := by positivity
  have hc : (1 + ‖w'‖)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.2 p, inv_le_one_of_one_le₀ (by linarith [norm_nonneg w'])⟩
  refine ((joinedIn_allScalingsAdmissible_smul hs hc).trans (JoinedIn.of_segment_subset ?_)).trans (joinedIn_allScalingsAdmissible_smul hs' hc).symm
  intro z hz
  have hb : z ∈ Metric.ball (0 : K → V) 1 := by
    refine (convex_ball _ _).segment_subset ?_ ?_ hz
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc.1.le]
      have := (pi_norm_lt_iff one_pos).2 hn
      nlinarith [norm_nonneg w, hc.1, hc.2]
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc.1.le, inv_mul_lt_iff₀ p]
      linarith
  refine allScalingsAdmissible_of_lin_of_norm_lt_one ?_ ((pi_norm_lt_iff one_pos).1 (mem_ball_zero_iff.1 hb))
  clear hb
  obtain ⟨a, b, ha, hb, ab, rfl⟩ := hz
  rw [smul_comm a, smul_comm b, ← smul_add]
  refine lin_smul_of_ne_zero ?_ hc.1.ne'
  exact lin_map_of_ker_trivial h ⟨⟨fun v => a • v + b • ((σ : ℤ) : ℝ) • rm v g, by simp [rm]⟩,
    fun u v => by simp [rm, add_vecMul]; abel⟩ (eq_zero_of_convex_comb_sign_rm_eq_zero g σ a b h2 hσ ha hb ab)

variable (e : El) {K : Type} [Finite K]

def emptyTuplePoint (τ : ℍ) : X Empty := ⟨(τ, Empty.elim), fun i => i.elim, fun i => i.elim⟩
def emptyLabelEmbedding (K : Type) : Fin 3 ⊕ Empty ↪ Fin 3 ⊕ K := sb Function.Embedding.ofIsEmpty

theorem emptyTuplePoint_fst_eq (z : X Empty) : emptyTuplePoint z.1.1 = z := Subtype.ext (Prod.ext rfl (funext fun i => i.elim))

theorem fg_emptyLabelEmbedding_wm (z : X K) : fg (emptyLabelEmbedding K) (e.Wm K z) = e.Wm Empty (emptyTuplePoint z.1.1) := by
  obtain ⟨a, ha, h⟩ := e.cov.rep K z
  obtain ⟨b, hb, h'⟩ := e.cov.rep Empty (emptyTuplePoint z.1.1)
  rw [h, h', fg_mk]
  congr 1
  refine Subtype.ext (funext fun i => ?_)
  rcases i with i | i
  · change a.1 (.inl i) = _
    rw [ha, hb]; rfl
  · exact i.elim

omit [Finite K] in
theorem ok_of_allScalingsAdmissible {w : K → V} (h : allScalingsAdmissible w) : IsAdmissibleTuple w := by simpa using h 1 ⟨one_pos, le_rfl⟩

theorem exists_mem_dn_gmap_fg_emptyLabelEmbedding_eq (x : X K) (hn : ∀ i, ‖x.1.2 i‖ < 1) :
    ∀ c ∈ ProfiniteFundamentalGroup (fg (emptyLabelEmbedding K) (e.Wm K x)), ∃ d ∈ e.AuxiliaryModuliSubset x, profinitePathMap (fg (emptyLabelEmbedding K)) d = c := by
  intro c hc
  refine P.ind (S := profinitePathMap (fg (emptyLabelEmbedding K)) '' e.AuxiliaryModuliSubset x)
    (isClosed_closure.isCompact.image (profinitePathMap _).continuous).isClosed (fun γ => ?_) (mem_Pi.1 hc)
  obtain ⟨Γ, hΓ, h0⟩ := (e.cov.cov Empty).1.exists_path_lifts γ.toContinuousMap (emptyTuplePoint x.1.1)
    (γ.source.trans (fg_emptyLabelEmbedding_wm e x))
  have hΓ' : ∀ t, e.Wm Empty (Γ t) = γ t := congrFun hΓ
  obtain ⟨g, s0, t0, hg, hτ, -⟩ := (e.cov.fib Empty (emptyTuplePoint x.1.1) (Γ 1)).1
    (by rw [hΓ', γ.target, fg_emptyLabelEmbedding_wm])
  obtain ⟨s, η, hη⟩ := exists_sign_joinedIn_allScalingsAdmissible_rm (lin_of_ok x.2) hn g
  let p : Path x (linearDeckMap g s x) :=
    { toFun := fun t => ⟨((Γ t).1.1, η t), ok_of_allScalingsAdmissible (hη t)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (Prod.ext (by rw [h0]; rfl) η.source)
      target' := Subtype.ext (Prod.ext (eq_inv_smul_iff.2 hτ.symm) η.target) }
  refine ⟨_, w_cls_mem_dn_of_allScalingsAdmissible e p hg rfl hη, ?_⟩
  rw [El.w, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
  refine cls_congr _ _ fun t => ?_
  change fg _ (e.Wm K (p t)) = _
  rw [fg_emptyLabelEmbedding_wm, ← hΓ']
  exact congrArg _ (emptyTuplePoint_fst_eq (Γ t))

theorem mem_Dn_of_norm_le_half (x : X K) (hI : x.1.1 = I) (hn : ∀ i, ‖x.1.2 i‖ ≤ 1 / 2) (T : G (MM K))
    (hT : e.IsHalfTurnLoop 1 x T) : T ∈ e.AuxiliaryModuliSubset x := by
  obtain ⟨γ, h, rfl⟩ := hT
  have h0 : γ 0 = x := by
    refine Subtype.ext (Prod.ext ((h 0).1.trans hI.symm) (funext fun i => (((h 0).2 i).trans ?_)))
    ext k; fin_cases k <;> simp [rot]
  have h1 : γ 1 = linearDeckMap 1 (fun _ => -1) x := by
    refine Subtype.ext (Prod.ext ((h 1).1.trans ?_) (funext fun i => (((h 1).2 i).trans ?_)))
    · change _ = (1 : SL(2, ℤ))⁻¹ • x.1.1
      simp [hI]
    · change _ = (((-1 : ℤˣ) : ℤ) : ℝ) • rm (x.1.2 i) 1
      rw [rm_one_eq_self]
      ext k; fin_cases k <;> simp [rot]
  have := w_cls_mem_dn_of_allScalingsAdmissible e (⟨γ, h0, h1⟩ : Path x _) one_mem_levelTwo rfl fun a =>
    allScalingsAdmissible_of_lin_of_norm_lt_one (lin_of_ok (γ a).2) fun i => by
      change ‖(γ a).1.2 i‖ < 1
      rw [(h a).2 i]
      generalize ((1 : ℕ) : ℝ) * Real.pi * a = θ
      have a0 := abs_le.1 (((norm_le_pi_norm (x.1.2 i) 0).trans (hn i)) : |x.1.2 i 0| ≤ 1 / 2)
      have a1 := abs_le.1 (((norm_le_pi_norm (x.1.2 i) 1).trans (hn i)) : |x.1.2 i 1| ≤ 1 / 2)
      have cs := Real.cos_sq_add_sin_sq θ
      generalize x.1.2 i = v at *
      have b0 : v 0 ^ 2 ≤ 1 / 4 := by nlinarith
      have b1 : v 1 ^ 2 ≤ 1 / 4 := by nlinarith
      have E : (Real.cos θ * v 0 + Real.sin θ * v 1) ^ 2 + (Real.cos θ * v 1 - Real.sin θ * v 0) ^ 2
          = v 0 ^ 2 + v 1 ^ 2 := by linear_combination (v 0 ^ 2 + v 1 ^ 2) * cs
      refine (pi_norm_lt_iff one_pos).2 fun k => ?_
      rw [Real.norm_eq_abs, ← sq_lt_one_iff_abs_lt_one]
      fin_cases k
      · change (Real.cos θ * v 0 + Real.sin θ * v 1) ^ 2 < 1
        nlinarith [sq_nonneg (Real.cos θ * v 1 - Real.sin θ * v 0)]
      · change (Real.cos θ * v 1 - Real.sin θ * v 0) ^ 2 < 1
        nlinarith [sq_nonneg (Real.cos θ * v 0 + Real.sin θ * v 1)]
  convert this using 2
  exact cls_congr _ _ fun _ => rfl

theorem mem_dn_of_mem_cl_singleton (hy : Hy) (x : X K) {T : G (MM K)} (hT : T ∈ e.AuxiliaryModuliSubset x) : ∀ y ∈ cl {T}, y ∈ e.AuxiliaryModuliSubset x := by
  have pw : ∀ n : ℕ, T ^ (n + 1) ∈ e.AuxiliaryModuliSubset x := fun n => by
    induction n with
    | zero => simpa using hT
    | succ n ih => rw [pow_succ]; exact mul_mem_dn e ih hT
  have hD : IsClosed (e.AuxiliaryModuliSubset x) := isClosed_closure
  have iv : T⁻¹ ∈ e.AuxiliaryModuliSubset x := by
    apply hD.closure_subset
    refine ((hy.p1.cl (G (MM K)) (G (MM K))).2.2.2.1 _ _).2 fun N => ?_
    have hN : N.toSubgroup.index ≠ 0 :=
      @Subgroup.index_ne_zero_of_finite _ _ _ (N.toSubgroup.quotient_finite_of_isOpen N.isOpen)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN
    refine ⟨_, pw (2 * m), ?_⟩
    have h := N.toSubgroup.pow_index_mem T
    have := N.toSubgroup.inv_mem (N.toSubgroup.mul_mem h h)
    rw [hm] at this
    convert this using 1
    rw [Nat.succ_eq_add_one]
    group
    rfl
  intro y hy
  refine closure_minimal (fun y hy => ?_) hD hy
  induction hy using Subgroup.closure_induction'' with
  | one => simpa using mul_mem_dn e hT iv
  | mem y h => exact h ▸ hT
  | inv_mem y h => exact h ▸ iv
  | mul a b _ _ ha hb => exact mul_mem_dn e ha hb

end PadicSections.GrothendieckTeichmullerTheory.R

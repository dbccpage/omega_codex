import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.SmallRadii
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.HerrComplex
open Tate Ann FrobeniusEquationRadii
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {I J I' J' E : Ivl} {R S n : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]
  [NormedCommRing S] [Algebra (Unr p) S] [hS : Coef p S] [Fintype n] [DecidableEq n] {ρ : ContinuousWeilRep K R n} {Φ v w : weil K} {γ : inertia K}

theorem dense_bounded : Dense {x : Ann p R I | ∃ u B, Per.res I u = x ∧ ∀ E : Ivl, E.snd = I.snd → ‖Per.res E u‖ ≤ B} := by
  refine dense_span.mono fun x hx => ?_
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0, 0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨u, B, rfl, a⟩ := a; obtain ⟨v, C, rfl, b⟩ := b
    exact ⟨u + v, B + C, map_add .., fun E e => by grw [map_add, norm_add_le, a E e, b E e]⟩
  | smul r _ _ a =>
    obtain ⟨u, B, rfl, a⟩ := a
    exact ⟨r • u, ‖r‖ * B, map_smul .., fun E e => by grw [map_smul, norm_smul_le, a E e]⟩
  | mem _ h =>
    obtain ⟨y, rfl⟩ := h
    refine ⟨_, max 1 (gw I y.1), Per.period_res_teichmuller _, fun E e => ?_⟩
    grw [Per.period_res_teichmuller, norm_teichmuller_le_gw, le_max_iff]
    exact (le_total ‖y.1‖ 1).imp (fun h => (gaussWeight_mono (y := 1) (by simpa)).trans_eq gw_one_eq_one) fun h => by rw [gw_eq_of_one_le_norm h, gw_eq_of_one_le_norm h, e]

theorem mv_sub_mem (G : Gen γ) (h : Fund Φ I J) (N : Submodule R (D I ρ)) (cl : IsClosed (N : Set (D I ρ))) (im : ∀ x, (sq ρ γ h).d₁ x ∈ N)
    (d : deg w.1 ≤ 0) (a : Fits w E I) (l : I ≤ E) (x) : mv ρ w E I a x - mv ρ 1 E I (fits_one l) x ∈ N := by
  have base (x : D I ρ) : ∀ g : inertia K, (⟨_, inertiaTwist_mem_invariants ρ g x.2⟩ - x : D I ρ) ∈ N := G.ind
    (cl.preimage (((continuous_inertiaTwist ρ continuous_id continuous_const).subtype_mk _).sub continuous_const)) fun k g e => by
      obtain ⟨T, t1, t2, -⟩ := exists_geom I ρ γ k
      convert im (0, ⟨_, t1 _ x.2⟩) using 1
      exact Subtype.ext (by simp [Sq.d₁_apply, coe_del, t2, inertiaTwist_congr x.2 e])
  have f := h.frob.1
  obtain ⟨m, e⟩ := h.frob.2 w
  obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (a := m) (by nlinarith)
  clear d
  induction m generalizing w with
  | zero =>
    obtain ⟨g, rfl⟩ : ∃ g, ofI g = w := ⟨⟨w.1, mem_inertia.2 ⟨w.2, by simpa using e⟩⟩, rfl⟩
    convert base (mv ρ 1 E I (fits_one l) x) g using 2
    exact Subtype.ext (by simp [coe_mv, inertiaTwist_eq_op])
  | succ m ih =>
    have : (deg w.1 + deg Φ.1 : ℝ) ≤ 0 := by norm_cast; push_cast at e; nlinarith
    have b : Fits w E J := ⟨h.fst ▸ a.1, by linarith [h.snd, l.2]⟩
    simpa [Sq.d₁_apply] using add_mem (im (mv ρ w E J b x, 0)) (ih ((fits h).mul b) (by simp [e]; ring))

theorem dense_of_slope (G : Gen γ) (h : Fund Φ I J) (d : deg w.1 ≤ 0) (t : ∀ i j, Tendsto (fun k : ℕ => ρ (w ^ k) i j) atTop (𝓝 0)) :
    DenseRange (sq ρ γ h).d₁ := dense_closure.1 fun x => Metric.mem_closure_iff.2 fun ε e0 => by
  obtain ⟨N, N0, hN⟩ := exists_norm_inertiaTwist_le ρ
  obtain ⟨e, e0, he⟩ := exists_pos_mul_lt e0 (2 * N)
  obtain ⟨u, B, ux, uB⟩ : ∃ (u : n → Per p R) (B : ℝ), ‖x.1 - rs I u‖ ≤ e ∧ ∀ E : Ivl, E.snd = I.snd → ∀ i, ‖rs E u i‖ ≤ B := by
    choose y a b using fun i => dense_bounded.exists_dist_lt (x.1 i) e0
    choose u B c k using a
    obtain ⟨C, hC⟩ := Finite.exists_le B
    exact ⟨u, C, (pi_norm_le_iff_of_nonneg e0.le).2 fun i => by grw [Pi.sub_apply, periodRestrict_apply, c, ← dist_eq_norm, b], fun E e i => (k i E e).trans (hC i)⟩
  obtain ⟨δ, d0, hd⟩ := exists_pos_mul_lt e0 B
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => NormedAddGroup.tendsto_nhds_zero.1 (t i j) δ d0).exists
  have d1 : deg (w ^ k).1 ≤ 0 := by simpa using mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) d
  generalize w ^ k = v at hk d1
  have : (deg v.1 : ℝ) ≤ 0 := Int.cast_nonpos.2 d1
  have := I.2
  obtain ⟨E, e1, e2⟩ := ivl (I.fst + deg v.1) I.snd
  have a : Fits v E I := ⟨e1.le, by linarith⟩
  obtain ⟨P, hP, H⟩ := exists_means E ρ
  obtain ⟨Q, hQ, q⟩ := H I ile
  have m := mv_sub_mem G h (sq ρ γ h).d₁.1.range.topologicalClosure isClosed_closure (fun x => subset_closure ⟨x, rfl⟩) d1 a ile (P (rs E u))
  refine ⟨_, Submodule.neg_mem _ m, he.trans_le' ?_⟩
  rw [dist_eq_norm, ← q, mul_assoc]
  refine ueq (norm_add_le_of_le_of_le₃ (y := mv ρ v E I a (P (rs E u))) (hQ.le (x.1 - rs I u) _ fun g => by grw [hN, ux]) ?_) (by rw [map_sub, hQ.eq]; abel)
  rw [← Submodule.norm_coe, coe_mv]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [op, annulusTwist_apply]
  refine norm_sum_le_of_forall_le₄ fun j => ?_
  grw [norm_smul_le, hk, norm_mor_le, norm_le_pi_norm (P (rs E u)).1, Submodule.norm_coe, hP.le _ _ fun g => hN E g _,
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (uB E e2 i))).2 (uB E e2), ← hd]
  apply le_of_eq; ring

unseal Ann Ann.of in
theorem exists_lift' {B : Type} [NormedCommRing B] [CompleteSpace B] (F : Pre p R →+* B) (h : ∀ ε > 0, ∃ e > 0, ∀ u, Pre.size J u < e → ‖F u‖ ≤ ε) :
    ∃ G : Ann p R J →+* B, (∀ u, G (of J u) = F u) ∧ Continuous G := by
  let F' : PreAnn p R J →+* B := F
  have hc : Continuous F' := continuous_of_continuousAt_zero F' (by
    rw [ContinuousAt, map_zero, Metric.nhds_basis_ball.tendsto_iff Metric.nhds_basis_closedBall]
    simp only [mem_ball_zero_iff, mem_closedBall_zero_iff]; exact h)
  with_unfolding_all exact ⟨UniformSpace.Completion.extensionHom F' hc, UniformSpace.Completion.extensionHom_coe F' hc,
    UniformSpace.Completion.continuous_extension (α := PreAnn p R J)⟩

unseal Per.map in
theorem map_of {f : R →+* S} (h : IsHom p f) (u) : Per.map h (Per.of u) = Per.of (Pre.mor f 1 u) := Per.mor_of h 1 u

variable (J) in
theorem eventually_isMap {f : R →+* S} (h : IsHom p f) : ∃ I, ∀ E ≥ I, ∃ F : Ann p R E →+* Ann p S J, IsMap h F := by
  have p1 := Tilt.one_lt_p (p := p); have p0 := Tilt.p_pos (p := p)
  obtain ⟨M, hM, a, ha, b, hb, k⟩ := h.holder
  let I (a : ℝ) : Ivl := J + .pure (-Real.logb p a)
  refine ⟨I a ⊔ I b, fun E le => (exists_lift' ((of J).comp (Pre.mor f 1)) fun ε hε => ?_).imp fun F e => ⟨e.2, fun x =>
    Per.dense.induction_on x (isClosed_eq (e.2.comp (by fun_prop)) (by fun_prop)) (by simp [e.1, map_of])⟩⟩
  have sm {a : ℝ} (ha : 0 < a) : ∀ᶠ e in 𝓝 (0 : ℝ), M * e ^ a ≤ ε :=
    ((continuous_const.mul (Real.continuous_rpow_const ha.le)).tendsto' 0 0 (by simp [ha.ne'])).eventually (ge_mem_nhds hε)
  obtain ⟨e, he, ea, eb⟩ := ((sm ha).and (sm hb)).exists_gt
  refine ⟨e, he, fun u hu => ?_⟩
  rw [RingHom.comp_apply, Ann.norm_of]
  refine ((Pre.le_of_size_lt hu).mor h.comm 1 fun x ρ hρ H s hs => ?_).size_le hε.le
  rw [deg_one, Int.cast_zero, add_zero]
  have key {c : ℝ} (hc : 0 < c) (hI : I c ≤ E) (hx : ‖f x‖ ≤ M * ‖x‖ ^ c) : ‖f x‖ * ρ ^ (p : ℝ) ^ s ≤ M * e ^ c := by
    have := H (s + -Real.logb p c) ⟨hI.1.trans (add_le_add hs.1 le_rfl), le_trans (add_le_add hs.2 le_rfl) hI.2⟩
    have := Real.rpow_le_rpow (by positivity) this hc.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hρ, ← sub_eq_add_neg, Real.rpow_sub p0,
      Real.rpow_logb p0 p1.ne' hc, div_mul_cancel₀ _ hc.ne'] at this
    grw [hx, mul_assoc, this]
  exact (k x).elim (fun h => (key ha (le_sup_left.trans le) h).trans ea) fun h => (key hb (le_sup_right.trans le) h).trans eb

theorem dense_of_acyclic (G : Gen γ) (h' : Fund Φ I' J') {s : ℝ} (ac : Acyclic (.pure s) ρ) {f : R →+* S} {ρ'} (o : Over f ρ ρ')
    (sur : Function.Surjective (Per.map o.hom)) : DenseRange (sq ρ' γ h').d₁ := by
  obtain ⟨E, e0, -, t, e⟩ := exists_exhaust (.pure s) (Int.cast_pos.2 h'.frob.1)
  choose J h using fun k => exists_fund h'.frob (E k)
  have on (k : ℕ) : Function.Surjective (sq ρ γ (h k)).d₁ := by
    induction k with
    | succ k ih =>
      have i := inner (h k) (h (k + 1)) (e k).1 (e k).2
      exact (equ ρ γ (h k) (h (k + 1)) (e k).1 (e k).2 i.1.le i.2.le).surjective ih
    | zero =>
      intro x
      rw [← e0] at ac
      obtain ⟨c, hc, k⟩ := G.exists_cocycle x.2
      obtain ⟨y, rfl⟩ := ac.2 hc.1
      exact ⟨(0, ⟨y, fun g q => sub_eq_zero.1 (CyclotomicQuotientCocycles.zero hc g q)⟩), Subtype.ext (by rw [Sq.d₁_apply, map_zero, sub_zero, sq_β, coe_del]; exact k)⟩
  obtain ⟨A, a⟩ := eventually_isMap J' o.hom
  obtain ⟨B, b⟩ := eventually_isMap I' o.hom
  obtain ⟨k, k1, k2⟩ := ((t.eventually_ge_atTop A).and (t.eventually_ge_atTop B)).exists
  obtain ⟨F, m⟩ := a _ (k1.trans (h k).le)
  obtain ⟨F', m'⟩ := b _ k2
  obtain ⟨P, -, H⟩ := exists_mean (E k) ρ
  obtain ⟨c, hc⟩ := m'.bdd 2
  obtain ⟨Q, hQ, q⟩ := H o m' hc
  refine Dense.mono ?_ ((Function.Surjective.denseRange fun x => ⟨_, hQ.eq x⟩).comp denseRange_periodRestrict Q.continuous)
  rintro _ ⟨u, rfl⟩
  obtain ⟨u, rfl⟩ := sur.comp_left u
  obtain ⟨x, hx⟩ := on k (P (rs _ u))
  exact ⟨_, (m.d₁ m' o (h k) h' x).trans (by rw [hx, ← q, m'.vec_periodRestrict]; rfl)⟩

end ArtinSoluble.L.Blk.HerrComplex

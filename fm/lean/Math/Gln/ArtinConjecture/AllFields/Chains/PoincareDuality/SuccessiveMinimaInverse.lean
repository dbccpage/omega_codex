import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.SuccessiveMinima
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Degree
noncomputable section
open Filter Function Topology Set
namespace ArtinAllFields.Ch.PD.SuccessiveMinimaFlag
open Cut (rk rk_le pre)
variable {K V : Type} [Field K] [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Set V} {N m i t u : ℕ} {ev : (Fin N → K) → V →ₗ[ℝ] ℝ}
  {q : GeneralLinearOver K N → CoordSubspace K N → V} {Δ : Subgroup (GeneralLinearOver K N)} {Λ : Submodule ℤ (Fin N → K)} {F : CoordSubspace K N} {v : FibreVertex₂ K N} {x : Fin N → K} {P Q : X} {a b : ℝ} {j j' : ℤ}
variable [CharZero K] [MulAction (GeneralLinearOver K N) X] (h : IsForms X ev q) (L : IsLat Δ Λ) (neat : IsNeat Δ)
include h L

theorem exists_centre (F : CoordSubspace K N) (a0 : 0 < a) (ab : a ≤ b) : ∃ r : ℕ → X, (∀ᶠ n in atTop, F ≤ sv ev Λ (r n) a ∧ sv ev Λ (r n) b ≤ F) ∧
    ∀ P : X, F ≤ sv ev Λ P a ∧ sv ev Λ P b ≤ F → ∀ᶠ n in atTop, ∀ Q ∈ hull [P, r n], F ≤ sv ev Λ Q a ∧ sv ev Λ Q b ≤ F := by
  obtain ⟨r, r1, r2⟩ : ∃ r : ℕ → X, (∀ x ∈ F, ∀ᶠ n in atTop, ev x (r n) ≤ a) ∧ ∀ n, ∀ x ∈ Λ, x ∉ F → b < ev x (r n) := by
    obtain ⟨c, c0, k⟩ := h.q_pos 1 F Λ L.fg
    have b0 := a0.trans_le ab
    refine ⟨fun n => ⟨_, h.add_mem (1 / (n + 1)) (by positivity) _ (h.q_bot 1) (((b + 1) / c) • q 1 F) fun x => by
      have := h.q_nonneg 1 F x; rw [map_smul]; positivity⟩, fun x m => ?_, fun n x m nm => ?_⟩
    · simpa [h.q_zero 1 F x m] using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (ev x (q 1 ⊥))).eventually_le_const (u := a) (by simpa)
    · simp only [map_add, map_smul, smul_eq_mul]
      refine lt_add_of_nonneg_of_lt (mul_nonneg (by positivity) (h.q_nonneg ..)) (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (k x m nm) (by positivity)))
      rw [div_mul_cancel₀ _ c0.ne']; simp
  refine ⟨r, (ev_lat L r1).mono fun n k => ⟨k, auxiliaryValue_le.2 (r2 n)⟩, fun P ⟨u, v⟩ => ?_⟩
  filter_upwards [ev_span (A := {x | x ∈ Λ ∧ ev x P ≤ a}) fun x m => r1 x (v (sv_le_sv_of_le ab (Submodule.subset_span m)))] with n k Q m
  exact ⟨u.trans (k.trans (Submodule.span_mono fun x e => ⟨e.1.1, hull_ev_le m (by simp [e.1.2, e.2])⟩)),
    auxiliaryValue_le.2 fun x l nm => hull_lt_ev m (by simp [r2 n x l nm, auxiliaryValue_le.1 v x l nm])⟩

include neat
variable [NeZero m]

theorem geo {Γ : Type} [Group Γ] [MulAction Γ X] [MulAction Γ (FibreVertex₂ K N)] (ι : Γ →* GeneralLinearOver K N) (inj : Injective ι) (ran : ι.range = Δ ⊓ par F)
    (aX : ∀ γ (Q : X), γ • Q = ι γ • Q) (aI : ∀ γ (v : FibreVertex₂ K N), γ • v = ι γ • v) (hi : i < m) (top : i = 0 → F = ⊤) {bnd : _ → Prop}
    (hb : ∀ s, bnd s ↔ (fib K N m).bd s ∨ 0 < i ∧ ∃ E ≠ F, Shares s (E, i)) (t) :
    ∃ U, (i = 0 → U = univ) ∧ Geo Γ (fib K N m).ok bnd (Good h Λ m t) U (back h m t) := by
  have mem (γ : Γ) : ι γ ∈ Δ ⊓ par F := ran.le ⟨γ, rfl⟩
  let κ : Γ →* Δ := ι.codRestrict Δ fun γ => (mem γ).1
  have inj' : Injective κ := fun _ _ e => inj (congrArg Subtype.val e)
  have pr := h.proper Δ neat
  let U (e : ℤ) : Set X := {Q | 0 < i → F ≤ SuccessiveMinimaSubspace ev Λ t Q (2 * st N i + 2 * N + 9 - e) ∧ SuccessiveMinimaSubspace ev Λ t Q (2 * st N i + 4 * N + 9 + e) ≤ F}
  have inv {e Q} (k : Q ∈ U e) (γ : Γ) : γ • Q ∈ U e := fun lo => by
    rw [← (pre (ι γ)).le_iff_le, ← (pre (ι γ)).le_iff_le (y := F)]
    simpa only [aX, Cut.mem_par.1 (mem γ).2, pre_sv_smul_eq_sv h L (mem γ).1] using k lo
  obtain ⟨r, r1, r2⟩ := exists_centre h L F geomSeq_pos (geomSeq_mono (t := t) (j := 2 * st N i + 2 * N + 9 - 0) (j' := 2 * st N i + 4 * N + 9 + 0) (by omega))
  refine ⟨U 0, fun e => by simp [U, e], ⟨⟨⟨h.isOpen, h.convex, fun γ => by simpa only [aX] using h.lin (ι γ)⟩, fun B cp => ?_,
    fun γ k => inj' (by simpa using pr.tf _ (κ.isOfFinOrder k))⟩, by simp [aX, aI, back_smul], fun P p Q q => ?_, fun B sub cp => ?_⟩,
    let ⟨n, k⟩ := r1.exists; ⟨r n, inv fun _ => k⟩, ?_⟩
  · simp only [aX]; exact (pr.proper B cp).preimage (f := κ) inj'.injOn
  · by_cases lo : 0 < i
    · obtain ⟨n, a, b⟩ := ((r2 P (p lo)).and (r2 Q (q lo))).exists
      exact ⟨r n, fun R m _ => a R m, fun R m _ => b R m⟩
    · exact ⟨P, by simp [U, lo]⟩
  · obtain ⟨n, hn⟩ := (bdd h L t cp).exists
    filter_upwards [eventually_forall_ge_atTop.2 (eventually_thr_zero_le_neg_and_le_thr (K := K) N m n)] with u k u' l s ⟨g, bd⟩ P p hp
    obtain ⟨E, ⟨ne, sh⟩ | ⟨ne, sh⟩⟩ | ⟨lo, E, ne, sh⟩ := (hb s).1 bd <;> have g := g _ _ (by omega) sh u u' P hp
    · exact ne (bot_unique (((g _).1 (k u le_rfl E).1 (k u' l E).1).trans (hn P p).1.le))
    · exact ne (top_unique ((hn P p).2.ge.trans ((g _).2 (k u le_rfl E).2 (k u' l E).2)))
    · have := rk_le E
      simp only [thr_eq_of_pos_of_lt lo hi] at g
      exact ne (le_antisymm (((g _).1 (by omega) (by omega)).trans (sub p lo).2) ((sub p lo).1.trans ((g _).2 (by omega) (by omega))))
  obtain ⟨f, hf, lab⟩ := exists_fwd h L neat m t
  obtain ⟨B, cp, mah⟩ := h.mahler Δ Λ neat L F (pw t (2 * st N m + 2 * N)) (pw t 0) geomSeq_pos
  have sm := isSmall h t
  refine ⟨f, IsComparableFormList ev t, B ∩ closure (U 1), fun γ y => by rw [aX, aI]; exact hf (κ γ) y, ⟨fun γ => by simpa only [aX] using sm.act (ι γ), sm.near⟩,
    fun P p lo => ?_, cp.inter_right isClosed_closure, fun s k Q hQ => ⟨lab.ok k hQ, fun off => by_contra fun nb => ?_⟩, fun u s r g k => ?_⟩
  · obtain ⟨W, nb, k⟩ := sm.near P
    obtain ⟨Q, w, u⟩ := mem_closure_iff_nhds.1 p.2 W nb
    have k := k [P, Q] (by simp [w, mem_of_mem_nhds nb])
    exact ⟨(u lo).1.trans (k.le (by simp) (by simp) (by omega)), (k.le (by simp) (by simp) (by omega)).trans (u lo).2⟩
  · rw [hb, not_or] at nb
    have e₀ := lab.bot k hQ
    have e₁ := lab.top k hQ
    replace e₀ : SuccessiveMinimaSubspace ev Λ t Q 0 = ⊥ := let ⟨E, a, b⟩ := e₀; by_contra fun k => nb.1 ⟨E, .inl ⟨ne_bot_of_le_ne_bot k a, b⟩⟩
    replace e₁ : SuccessiveMinimaSubspace ev Λ t Q (2 * st N m + 2 * N) = ⊤ := let ⟨E, a, b⟩ := e₁; by_contra fun k => nb.1 ⟨E, .inr ⟨ne_top_of_le_ne_top k a, b⟩⟩
    have u : Q ∈ U 1 := fun lo => by
      have eq {E} (sh : Shares (s.map f) (E, i)) : E = F := by_contra fun k => nb.2 ⟨lo, E, k, sh⟩
      obtain ⟨j, -, l, a⟩ := lab.shares k hQ hi.le 0 (by omega)
      obtain ⟨j', l', -, b⟩ := lab.shares k hQ hi.le _ le_rfl
      exact ⟨(eq a).ge.trans (successiveMinimaSubspace_mono (by omega)), (successiveMinimaSubspace_mono (by omega)).trans (eq b).le⟩
    obtain ⟨a, e⟩ : ∃ a, sv ev Λ Q a = F := i.eq_zero_or_pos.elim (fun e => ⟨_, e₁.trans (top e).symm⟩)
      fun lo => ⟨_, (u lo).2.antisymm ((u lo).1.trans (successiveMinimaSubspace_mono (by omega)))⟩
    obtain ⟨γ, m, k⟩ := mah Q a e₀ e₁ e
    obtain ⟨γ, rfl⟩ := ran.ge m
    exact off γ ⟨by rwa [aX], subset_closure (inv u γ)⟩
  have sh {E i} (l : i ≤ m) (sh : Shares s (E, i)) : Shares r (E, i) := fun v hv => (k v hv).elim (sh v) (by
    rintro ⟨P, p, rfl⟩
    have g := g E i l sh u u P (hull_mono (by simp) p) (thr m u E i)
    simpa only [(g.2 le_rfl le_rfl).antisymm (g.1 le_rfl le_rfl), lv_thr_eq_self l] using lab P (thr m u E i))
  simp only [hb]
  exact ⟨fun k i a b => (k i a b).imp fun _ => sh b.le, Or.imp (Exists.imp fun _ => Or.imp (And.imp_right (sh m.zero_le)) (And.imp_right (sh le_rfl)))
    (And.imp_right (Exists.imp fun _ => And.imp_right (sh hi.le)))⟩

variable (m) in
theorem geo_fib (t) : Geo Δ (fib K N m).ok (fib K N m).bd (Good h Λ m t) univ (back h m t) := by
  obtain ⟨U, e, g⟩ := geo h L neat (F := ⊤) Δ.subtype Subtype.val_injective (by simp [SetLike.le_def, Cut.mem_par]) (fun _ _ => rfl) (fun _ _ => rfl)
    (NeZero.pos m) (fun _ => rfl) (bnd := (fib K N m).bd) (by simp) t
  exact e rfl ▸ g

omit neat in
theorem IsFwd.far {f : X → FibreVertex₂ K N} (lab : IsFwd ev Λ m 0 f) {s} (k : IsComparableFormList ev 0 s) (hQ : Q ∈ s) {n : ℕ} (l : 2 * st N m + 2 * N ≤ n)
    (out : ¬ (SuccessiveMinimaSubspace ev Λ 0 Q (-n - 1) = ⊥ ∧ SuccessiveMinimaSubspace ev Λ 0 Q (n + 1) = ⊤)) :
    ∀ᶠ t in atTop, ∀ᶠ u in atTop, ∀ P ∈ hull ((s.map f).map (back h m t u) ++ s), ¬ (SuccessiveMinimaSubspace ev Λ 0 P (-n) = ⊥ ∧ SuccessiveMinimaSubspace ev Λ 0 P n = ⊤) := by
  have big (t : ℕ) (E : CoordSubspace K N) : ∀ᶠ u in atTop, pw t (thr m u E 0) ≤ pw 0 (-n) ∧ pw 0 n ≤ pw t (thr m u E m) :=
    let ⟨n', a, b⟩ := (eventually_pw_neg_le_and_le_pw t (geomSeq_pos (t := 0) (j := -n)) (pw 0 n)).exists
    (eventually_thr_zero_le_neg_and_le_thr N m n').mono fun u k => ⟨(geomSeq_mono (k E).1).trans a, b.trans (geomSeq_mono (k E).2)⟩
  obtain ne | ne := not_and_or.1 out
  · obtain ⟨x, hx, x0⟩ := not_forall₂.1 (Submodule.span_eq_bot.not.1 ne)
    obtain ⟨E, le, sh⟩ := lab.bot k hQ
    filter_upwards [(s.map f).finite_toSet.eventually_all.2 fun v hv =>
      back_le (m := m) h (sh v hv) (le (successiveMinimaSubspace_mono (by omega) (Submodule.subset_span hx)))] with t a
    filter_upwards [big t E] with u b P p e
    exact x0 (Submodule.span_eq_bot.1 e.1 x ⟨hx.1, hull_ev_le p (List.forall_mem_append.2
      ⟨List.forall_mem_map.2 fun v hv => (a v hv u).trans b.1, fun R r => k.ev_le hQ r (by omega) hx.2⟩)⟩)
  · obtain ⟨E, le, sh⟩ := lab.top k hQ
    filter_upwards [(s.map f).finite_toSet.eventually_all.2 fun v hv => lt_back h L (sh v hv) le_rfl] with t a
    filter_upwards [big t E] with u b P p e
    exact ne (top_unique (e.2.ge.trans (auxiliaryValue_le.2 fun x hx nm => hull_lt_ev p (List.forall_mem_append.2
      ⟨List.forall_mem_map.2 fun v hv => b.2.trans_lt (a v hv u x hx fun k => nm (successiveMinimaSubspace_mono (by omega) (le k))),
        fun R r => auxiliaryValue_le.1 (k.le r hQ (by omega)) x hx nm⟩))))

variable (m) in
theorem exists_one [NeZero N] [FiniteDimensional ℝ V] {D} (o : Orient X D) : ∃ c, (fib K N m).IsPer Δ (D + 1) c ∧ (∀ t, ¬ (fib K N m).bd t → bdry c t = 0) ∧
    ∀ᶠ t in atTop, ∀ P, ∀ᶠ u in atTop, dg o (back h m t u) P c = 1 := by
  have pr := h.proper Δ neat
  have v := Cut.valid_fib (K := K) (N := N) (m := m)
  have : IsCancelSMul Δ (FibreVertex₂ K N) := isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ i e => Subtype.ext (v.free γ i e)
  obtain ⟨f, hf, lab⟩ := exists_fwd h L neat m 0
  have P : X := ⟨_, h.q_bot 1⟩
  obtain ⟨n, hn, l⟩ := ((bdd h L 0 (isCompact_singleton (x := P))).and (eventually_ge_atTop (2 * st N m + 2 * N))).exists
  obtain ⟨B, cp, mah⟩ := h.mahler Δ Λ neat L ⊤ (pw 0 (n + 1)) (pw 0 (-n - 1)) geomSeq_pos
  obtain ⟨z, ch, sm, off, one⟩ := pr.exists_small o (fun γ => h.inv D o γ) ⟨fun γ => (isSmall h 0).act γ, (isSmall h 0).near⟩ (cp.insert P) (mem_insert _ _)
  have sm' {s} (k : bdry z s ≠ 0) : IsComparableFormList ev 0 s := let ⟨r, a, b, _⟩ := bdry_ne k; fun P p Q q => sm r a P (b p) Q (b q)
  have out {s Q} (k : bdry z s ≠ 0) (hQ : Q ∈ s) : ¬ (SuccessiveMinimaSubspace ev Λ 0 Q (-n - 1) = ⊥ ∧ SuccessiveMinimaSubspace ev Λ 0 Q (n + 1) = ⊤) := fun e =>
    let ⟨γ, a, b⟩ := mah Q _ e.1 e.2 e.2; off s k Q hQ ⟨γ, a.1⟩ (.inr b)
  have op := isOp_map hf
  have cc := ch.op op
  have ok (r) (k : push (fun s => dl (s.map f)) z r ≠ 0) : (fib K N m).ok r :=
    let ⟨s, a, b⟩ := pair_ne k; kroneckerDelta_ne_zero_iff.1 b ▸ lab.ok (sm s a) (s.head_mem (List.ne_nil_of_length_eq_add_one (ch.len s a)))
  have sup := cc.sup_keep (fib K N m).ok (fib K N m).bd
  have cl (r) (nb : ¬ (fib K N m).bd r) : bdry ((fib K N m).keep (push (fun s => dl (s.map f)) z)) r = 0 := by
    have ne : r ≠ [] := by rintro rfl; exact nb bd_nil
    rw [bdry_keep v (fun s k => .inl (ok s k)) nb, ch.cof.bdry_push op ne]
    refine pair_eq_zero fun s k => by_contra fun e => ?_
    obtain rfl := kroneckerDelta_ne_zero_iff.1 e
    have hQ := s.head_mem (by simpa using ne)
    obtain ⟨E, a, b⟩ := lab.bot (sm' k) hQ
    obtain ⟨E', a', b'⟩ := lab.top (sm' k) hQ
    exact out k hQ ⟨by_contra fun k => nb ⟨E, .inl ⟨ne_bot_of_le_ne_bot k ((successiveMinimaSubspace_mono (by omega)).trans a), b⟩⟩,
      by_contra fun k => nb ⟨E', .inr ⟨ne_top_of_le_ne_top k (a'.trans (successiveMinimaSubspace_mono (by omega))), b'⟩⟩⟩
  refine ⟨_, sup.per fun γ k t => ?_, cl, ?_⟩
  · classical exact if_congr ((Fn.ok_map_act_iff v).and (Fn.bd_mv v).not) (cc.eqv ⟨γ, k⟩ t) rfl
  have far := ch.cof.bdry.eventually (l := atTop.curry atTop) (P := fun w s => P ∉ hull ((s.map f).map (back h m w.1 w.2) ++ s)) fun s k => by
    obtain rfl | ne := eq_or_ne s []
    · simp
    refine eventually_curry_iff.2 ((lab.far h L (sm' k) (s.head_mem ne) l (out k (s.head_mem ne))).mono fun t k => k.mono fun u k γ p =>
      k (γ⁻¹ • P) ((pr.hull_smul γ).1 ?_) ?_)
    · simpa [comp_def, hf, (geo_fib m h L neat t).eqv] using p
    · have := hn P rfl
      simp only [SuccessiveMinimaSubspace, ← pre_sv_smul_eq_sv h L γ⁻¹.2 (Q := P), _root_.map_eq_bot_iff, map_eq_top_iff] at this
      exact this
  filter_upwards [eventually_curry_iff.1 far, cc.cof.eventually fun s _ => ev_good h L m s, sup.cof.bdry.eventually fun s _ => ev_good h L m s] with t far g₁ g₂ Q
  have g := geo_fib m h L neat t
  filter_upwards [far, (g.mono fun s k => ⟨g₂ s k, not_imp_comm.1 (cl s) k⟩).const o sup.cof (mem_univ Q) (mem_univ P),
    g.congr o (mem_univ P) (x := (fib K N m).keep (push (fun s => dl (s.map f)) z)) (y := push (fun s => dl (s.map f)) z) fun s => by
      have a := ok s; have b := g₁ s; clear * - a b; unfold Fib.keep; grind] with u far a b
  refine a.trans (b.trans ?_)
  rw [dg, ch.cof.pair_push ((pr.of_θ o P).map (g.eqv u)) op.eqv, ← one]
  simpa [dg] using pr.localDegree_congr o (p := P) (b := back h m t u ∘ f) (b' := id) (fun γ v => by simp only [comp, hf, g.eqv]) (fun _ _ => rfl) ch.cof (by simpa using far)

end ArtinAllFields.Ch.PD.SuccessiveMinimaFlag

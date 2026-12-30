import Gln.GaussianModel.AllRanks.Twisted.DiagonalBoxes
import Gln.GaussianModel.AllRanks.Twisted.EventIsomorphism
import Gln.GaussianModel.AllRanks.Twisted.CommonBasisHypotheses

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function

variable {L : Lin} [World L] {s t δ W : ℝ}

theorem cost_sizeBound_sup_inf_le {N X Y : L.Sub Unit} (n : Neutral N) (l : X ≤ N) (x : HasSize X s 0) (y : HasSize Y t 0) (i : Indep X Y) (j : Indep N Y) :
    cost (X ⊔ N ⊓ Y) ≤ (1 - rk Y) * s + (rk N - rk X) * t := by
  obtain ⟨X', bx, hx, e⟩ := x; obtain rfl := dist_le_zero.1 e
  obtain ⟨Y', bY, hy, e⟩ := y; obtain rfl := dist_le_zero.1 e
  have a := ht_inf_pow bx bY i; have b := ht_inf_pow n.1 bY j; have c := ht_sup_add_inf bx (Class.inf _ n.1 bY)
  rw [pow_unit] at a b; rw [n.2] at b; rw [← inf_assoc, inf_eq_left.2 l] at c
  refine (tiltHt_le_ht zero_le_one (Class.sup _ bx (Class.inf _ n.1 bY))).trans ?_
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 (rk_le_one Y')), mul_le_mul_of_nonneg_left hy (sub_nonneg.2 (rk_mono l))]

theorem cost_sizeBound_part_le_sum_add_dist_swap {J : Type} [Fintype J] {N : L.Sub Unit} (D : J → L.Sub Unit) {s : J → Auto L} (n : Neutral N) (m : ∀ j, Neutral (s j).1.graph)
    (fix : ∀ j, s j • N = N) (g : Auto L) : cost (part g N) ≤ ∑ j, cost (N ⊓ D j) + dist g.1.graph (swap D s) + dist (g • N) N := by
  have e : swap D s ⊓ N.prod N = swap (N ⊓ D ·) s ⊓ N.prod N := rel_ext fun x y => by
    simp only [rel_inf, rel_swap, rel_prod]
    exact and_congr_left fun h => forall_congr' fun j => (and_iff_right (sub_mem ((fix j).le (by simpa using h.1)) h.2)).symm
  have r := rk_graph_inf_prod g N ⊤; simp only [Lin.Sub.prod, Lin.Sub.comap_top, inf_top_eq] at r
  have d : dist (part g N) (g.1.graph ⊓ N.prod N) = exc (g • N) N := by
    rw [dist_comm, part, inf_comm _ g.1.graph, dist_of_le (inf_le_inf_left _ (show N.prod N ≤ N.comap .fst from inf_le_left)), r, excess_eq_rank_sub_rank_inf₂,
      ← rk_graph_inf_prod]
  grw [cost_complexity_le_add_dist _ (g.1.graph ⊓ N.prod N), d, excess_le_dist₂, cost_complexity_le_add_dist _ (swap D s ⊓ N.prod N), dist_inf_inf, e, cost_subadditive_inf, cost_sizeBound_eq_zero_of_neutral (Class.prod _ n n),
    dist_self, add_zero, add_zero]
  gcongr; grw [swap, cost_sizeBound_finsetInf_le_sum]; gcongr with j
  grw [Lin.Map.preimage, relPreimage, cost_complexity_map_le, cost_subadditive_inf, cost_complexity_comap_le, cost_sizeBound_eq_zero_of_neutral (Class.HasMap.copair (m j) Class.HasMap.one.neg), add_zero]

variable [IsRich L] {G : HaarGroup} [Points G G] {P : Type} [MulAction G P] [Points G P] {C : Curve L G P} {x : P} {T : Frame L G P} {ψ : Profile G}

theorem IsModel.nonneg (h : IsModel C x T ψ s) : 0 ≤ s := by
  obtain ⟨y, -, -, a, -⟩ := h.offsets
  obtain ⟨γ, a, p⟩ := (a.and thin_mass_pos).exists
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left (a 0).size_nonneg p) T.unit_pos

theorem IsModel.eventually_thin (h : IsModel C x T ψ s) (z : C.bound = 0) (room : ψ.mass < T.width) (B : Profile G) (p : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ R : Set Site, R.Countable → T.sites ⊆ R → ∃ U, Whole C ε U ∧ Disjoint R U.sites ∧ ∀ χ ≤ ε • B,
      cost (U.K (χ.about x)) ≤ δ ∧ (χ.mass ≤ ε → cost (T.K (ψ.about x) ⊓ T.D U χ) ≤ 2 * s * rk (T.K (ψ.about x)) * (χ.mass / ε) + 4 * δ) := by
  have t : Whole C T.width T := ⟨h.mem, rfl, h.whole⟩
  have := h.nonneg; have := T.unit_pos; have := t.pos
  obtain ⟨y, orb, -, good, thin⟩ := h.offsets
  filter_upwards [thin (B + B.star) δ p, Ioo_mem_nhdsGT (mul_pos p t.pos)] with ε ⟨U₀, m, w, top, size₀⟩ ⟨e₀, e₁⟩ R cR l
  obtain ⟨U, u, d, size⟩ : ∃ U, Whole C ε U ∧ Disjoint R U.sites ∧ ∀ χ ≤ ε • (B + B.star), ∀ z ∈ insert x (Set.range y), HasSize (U.K (χ.about z)) δ 0 :=
    (Site.exists_disjoint U₀.countable cR).elim fun g d => ⟨_, Whole.move ⟨m, w, top⟩ g, d, fun χ l z m => by simpa using size₀ χ l z m⟩
  have up {χ : Profile G} (l : χ ≤ ε • B) (v) : χ v ≤ max ε 0 * (B v + B v⁻¹) := (l v).trans (mul_le_mul_of_nonneg_left (by simp) (by simp))
  refine ⟨U, u, d, fun χ le => ⟨by simpa using le_add_of_hasSize_for_cost (size χ (up le) x (.inl rfl)), fun small => ?_⟩⟩
  replace d := d.mono_left l
  obtain ⟨η, a, η₀⟩ := ((χ.tendsto_mass_lower.eventually_const_lt (sub_lt_self _ (mul_pos p e₀))).and_frequently (frequently_gt_nhds 0)).exists
  obtain ⟨γ, ⟨margin, good⟩, γ₀, γ₁, free⟩ := (((χ.thin_margin η₀).and good).and (thin_mass_pos.and
    ((tendsto_mass_thin.eventually_le_const (sub_pos.2 room)).and (Divisor.thin_about (P := P))))).exists
  obtain ⟨n, n₁, n₂⟩ : ∃ n : ℕ, T.width - ψ.mass ≤ n * γ.mass ∧ n * γ.mass ≤ 2 * (T.width - ψ.mass) :=
    ⟨⌈(T.width - ψ.mass) / γ.mass⌉₊, (div_le_iff₀ γ₀).1 (Nat.le_ceil _), by
      grw [Nat.ceil_lt_add_one (div_nonneg (by linarith) γ₀.le), add_mul, div_mul_cancel₀ _ γ₀.ne']; linarith⟩
  have cl : IsDisjointBoxFamily χ (T.width - ψ.mass) (δ * ε) (fun i : Fin n => γ.about (y i)) fun i => (χ.lower η).star.about (y i) :=
    ⟨fun i j k => Divisor.disjoint_def.2 fun v => by
      by_contra! c
      exact orb (Fin.val_injective.ne k) (MulAction.orbit_eq_iff.1 ((MulAction.orbit_eq_iff.2 (γ.support_about _ c.1)).symm.trans
        (MulAction.orbit_eq_iff.2 (γ.support_about _ c.2)))),
      by simpa using n₁, fun i => margin.isBox _ fun v => free v _, fun i => by simpa using a.le⟩
  have low : χ.lower η ≤ χ := fun v => by simp
  have rP : rk (T.K (ψ.about x)) = T.unit * (T.width - ψ.mass) := by simp [T.rk_K, room.le]
  have a₁ := (div_le_one e₀).2 small
  have hi := cl.rk_le (c := 1 - χ.mass / ε + δ) (T.sub (ψ.about x)) (by simp) (fun i : Fin n => On.compl (U.on_K ((χ.lower η).star.about (y i))) d) (Class.top _)
    fun i => by
      have : χ.mass / ε ≤ ((χ.lower η).star.about (y i)).mass / ε + δ := by grw [cl.mass i]; exact le_of_eq (by field_simp)
      rw [top_inf_eq, u.rk_K]; exact max_le (by linarith) (by linarith)
  have lo : exc (T.K (ψ.about x)) (T.D U χ) ≤ χ.mass / ε * (rk (T.K (ψ.about x)) + ε / T.width) := by
    have := Curve.excess_diagonal_le₂ t.mem u.mem d χ (E := ψ.about x) (E' := 0) (by simpa using room.le) (by simpa [u.width] using e₀.le)
    rw [u.top, inf_top_eq] at this
    refine this.trans (le_of_eq ?_)
    simp only [rP, z, t.unit, u.unit, u.width, Divisor.mass_zero, Divisor.mass_about, zero_mul, add_zero, sub_zero]; field_simp
  have sub := le_inf inf_le_left (le_trans (by simpa [u.top, inf_comm] using (Curve.D_sub t.mem u.mem d (ψ.about x) 0 χ).ge) (cl.D_le (T.sub (ψ.about x)) U) :
    T.K (ψ.about x) ⊓ T.D U χ ≤ _)
  simp only [Frame.sub_K, add_zero, inf_top_eq] at hi sub
  have := χ.mass_nonneg
  have co : cost (T.K (ψ.about x) ⊓ glue (fun i : Fin n => U.K ((χ.lower η).star.about (y i))) fun i => T.K (ψ.about x + γ.about (y i))) ≤
      (χ.mass / ε * s + δ) * T.unit * (n * γ.mass) := by
    have k (i : Fin n) : T.K (ψ.about x + γ.about (y i)) ≤ T.K (ψ.about x) := T.K_anti le_self_add
    rw [show T.K (ψ.about x) ⊓ glue _ _ = T.K (ψ.about x) ⊓ Finset.univ.inf fun i : Fin n =>
      T.K (ψ.about x + γ.about (y i)) ⊔ T.K (ψ.about x) ⊓ U.K ((χ.lower η).star.about (y i)) by
        simp only [inf_comm _ (U.K _), ← sup_inf_assoc_of_le _ (k _)]; ext; simp +contextual [glue]]
    grw [cost_subadditive_inf, cost_sizeBound_eq_zero_of_neutral h.neutral, cost_sizeBound_finsetInf_le_sum, Finset.sum_le_card_nsmul _ _ (χ.mass / ε * (s * T.unit * γ.mass) + T.unit * γ.mass * δ) fun i _ => ?_]
    · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
    refine (cost_sizeBound_sup_inf_le h.neutral (k i) (good i) (size _ (fun v => (low v⁻¹).trans (by simpa [add_comm] using up le v⁻¹)) _ (.inr ⟨i, rfl⟩))
      (On.indep (T.on_K _) (U.on_K _) d) (On.indep (T.on_K _) (U.on_K _) d)).trans ?_
    gcongr
    · grw [u.rk_K, ← le_max_left, Divisor.mass_about, Divisor.mass_star, low]; simp
    · grw [← excess_of_ge₂ (k i), T.excess_kernel_le]; simp
  grw [n₂] at co; grw [excess_eq_rank_sub_rank_inf₂, e₁.le, mul_div_cancel_right₀ _ t.pos.ne'] at lo
  refine (cost_complexity_le_add_dist _ _).trans ((add_le_add co (dist_of_le sub).le).trans ?_)
  linear_combination hi + lo + δ * a₁ + 3 * δ * rk_le_one (T.K (ψ.about x)) - 2 * (χ.mass / ε * s + δ) * rP

end Grand.Twisted

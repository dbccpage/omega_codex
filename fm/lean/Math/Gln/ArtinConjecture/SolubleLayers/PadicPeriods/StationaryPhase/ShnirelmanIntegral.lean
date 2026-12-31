import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.AnalyticFunctions

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}

def _root_.ArtinSoluble.P.Phase.Rad (ρ : d → T) : Prop := (∀ i, ρ i ≠ 0) ∧ ∀ i, ‖ρ i‖ < 1

variable (L) in
def torus (ρ : d → T) : Set (d → L.X) := {x | ∀ i, ‖x i‖ = ‖ρ i‖}

variable {S : Set d} {U : Set (d → L.X)} {F G : (d → L.X) → R} {ρ ρ' : d → T} {M : ℝ}

theorem _root_.ArtinSoluble.P.Phase.Rad.dom (h : Rad ρ) : L.Dom (L.torus ρ) :=
  fun i => ⟨_, _, norm_pos_iff.2 (h.1 i), h.2 i, fun _ hx => ⟨(hx i).ge, (hx i).le⟩⟩

theorem norm_mono {x} (hx : x ∈ L.torus ρ) (α : d → IntAwayPrime p) : ‖τ.tm (L.mono x α)‖ = ‖τ.tm (mon ρ α)‖ := by
  simp [τ.normTeichmuller₂, mono, norm_mon, hx _]

theorem norm_root {n : ℕ} {ω : T} (h : ω ∈ Polynomial.nthRootsFinset n (1 : T)) : ‖ω‖ = 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 (by
    rw [← norm_pow, (Polynomial.mem_nthRootsFinset hn _).1 h, norm_one])

variable (τ) in
theorem sum_roots (L : LT p T f κ) (a : IntAwayPrime p) :
    Tendsto (fun s : ℕ => -∑ ω ∈ Polynomial.nthRootsFinset (p ^ s - 1) (1 : T), τ.tm (pw ω a)) atTop
      (𝓝 (if a = 0 then 1 else 0)) := by
  have h1 (s : ℕ) : 1 ≤ p ^ s := Nat.one_le_pow _ _ hp.1.pos
  have ex (s : ℕ) (hs : s ≠ 0) := L.roots (p ^ s - 1) (by simp [Nat.cast_sub (h1 s), hs])
  split_ifs with h
  · have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (τ.norm_p.trans_lt τ.ε_lt)).const_sub 1
    rw [sub_zero] at this
    refine this.congr' ((eventually_ne_atTop 0).mono fun s hs => ?_)
    obtain ⟨z, hz⟩ := ex s hs
    simp [h, hz.card_nthRootsFinset, Nat.cast_sub (h1 s)]
  obtain ⟨l, m, e⟩ := (ex_rep a).exists
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop m.natAbs).mono fun s hs => ?_)
  obtain ⟨z, hz⟩ := ex s (by omega)
  have h2 : s < p ^ s := Nat.lt_pow_self hp.1.one_lt
  have hN : 0 < p ^ s - 1 := by omega
  have w1 : pw z a - 1 ≠ 0 := by
    rw [sub_ne_zero, fracPow_eq_frobenius_zpow z e, Ne, (hz.map_of_injective (frobeniusZPow p l).injective).zpow_eq_one_iff_dvd]
    exact fun k => h (Subtype.ext (by simp [e, Int.eq_zero_of_dvd_of_natAbs_lt_natAbs k (by omega)]))
  have w2 : pw z a ^ (p ^ s - 1) = 1 := by
    rw [fracPow_eq_frobenius_zpow z e, ← zpow_natCast, zpow_comm, zpow_natCast, ← map_pow, hz.pow_eq_one]; simp
  have w3 : ‖pw z a - 1‖ = 1 := norm_root ((Polynomial.mem_nthRootsFinset hN _).2 (mul_right_cancel₀ w1 (by
    rw [pow_sub_one_mul (by omega), sub_pow_char_pow, ← pow_sub_one_mul (by omega) (pw z a), w2]; simp)))
  have w4 : ‖τ.tm (pw z a - 1)‖ = 1 := by simp [τ.normTeichmuller₂, w3]
  have := τ.norm_sub_one_mul (nle w3.le norm_one.le) (w4 ▸ τ.ε_lt)
  simp only [w4, one_mul] at this
  beta_reduce
  rw [zero_eq_neg, ← norm_eq_zero, ← this, norm_eq_zero, sub_one_mul, sub_eq_zero, Finset.mul_sum]
  exact Finset.sum_equiv (Equiv.mulLeft₀ z (hz.ne_zero hN.ne'))
    (by simp [Polynomial.mem_nthRootsFinset hN, mul_pow, hz.pow_eq_one]) (by simp [mul_fracPow])

theorem avg_add : L.avg ρ (fun x => F x + G x) = fun s => L.avg ρ F s + L.avg ρ G s := by
  ext; simp [avg, Finset.sum_add_distrib, mul_add]

theorem IsLaurentAnalyticOn.ext (hU : L.Dom U) (hF : L.IsLaurentAnalyticOn τ S U F) (Λ : ((d → L.X) → R) → R) (M : ℝ)
    (h1 : ∀ F G, L.IsLaurentAnalyticOn τ S U F → L.IsLaurentAnalyticOn τ S U G → Λ (fun x => F x + G x) = Λ F + Λ G)
    (h2 : ∀ F δ, 0 < δ → L.IsLaurentAnalyticOn τ S U F → (∀ x ∈ U, ‖F x‖ ≤ δ) → ‖Λ F‖ ≤ M * δ)
    (h3 : ∀ r α, (∀ i ∉ S, 0 ≤ α i) → Λ (fun x => r * τ.tm (L.mono x α)) = 0) : Λ F = 0 := by
  induction hF with
  | term r α h => exact h3 r α h
  | add a b c e => rw [h1 _ _ a b, c, e, add_zero]
  | lim G a h ih =>
    refine norm_le_zero_iff.1 (ge_of_tendsto (x := 𝓝[>] (0 : ℝ))
      (((continuous_const_mul M).tendsto' 0 0 (mul_zero M)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun δ hδ => ?_))
    have A := (IsLaurentAnalyticOn.lim G a h).sub hU (a δ hδ)
    have := h1 _ _ A (a δ hδ)
    simp only [sub_add_cancel, ih δ hδ, add_zero] at this
    rw [this]; exact h2 _ δ hδ A (h δ hδ)

variable (hρ : Rad ρ)
include hρ

theorem pt_mem {n : ℕ} {ω : d → T} (h : ω ∈ Fintype.piFinset fun _ : d => Polynomial.nthRootsFinset n (1 : T)) :
    (∀ i, L.c (L.pt (ρ i * ω i)) = ρ i * ω i) ∧ (fun i => L.pt (ρ i * ω i)) ∈ L.torus ρ := by
  have e (i) : ‖ρ i * ω i‖ = ‖ρ i‖ := by simp [norm_root (Fintype.mem_piFinset.1 h i)]
  exact ⟨fun i => L.c_pt _ (e i ▸ hρ.2 i), fun i => (L.norm_pt (e i ▸ hρ.2 i)).trans (e i)⟩

theorem bound_nonneg (h : ∀ x ∈ L.torus ρ, ‖F x‖ ≤ M) : 0 ≤ M :=
  (norm_nonneg _).trans (h (fun i => L.pt (ρ i)) fun i => L.norm_pt (hρ.2 i))

theorem avg_le (h : ∀ x ∈ L.torus ρ, ‖F x‖ ≤ M) (s : ℕ) : ‖L.avg ρ F s‖ ≤ M :=
  nmul (npow (by simp) _) (norm_sum_le_of_le_ultrametric (bound_nonneg hρ h) fun _ k => h _ (pt_mem hρ k).2)

theorem shnirelmanIntegral_congr₂ (h : ∀ x ∈ L.torus ρ, F x = G x) : L.shnirelmanIntegral ρ F = L.shnirelmanIntegral ρ G := by
  unfold shnirelmanIntegral avg
  congr! 4 with s ω k
  exact h _ (pt_mem hρ k).2

theorem avg_term (r : R) (α : d → IntAwayPrime p) :
    Tendsto (L.avg ρ fun x => r * τ.tm (L.mono x α)) atTop (𝓝 (if α = 0 then r else 0)) := by
  have := (tendsto_finsetProd Finset.univ fun i _ => sum_roots τ L (α i)).const_mul (r * τ.tm (mon ρ α))
  convert this using 2 with s
  · rw [avg, Finset.prod_neg, Finset.prod_univ_sum, mul_left_comm, Finset.mul_sum _ _ (r * _)]
    congr 1
    refine Finset.sum_congr rfl fun ω k => ?_
    simp only [mono, (pt_mem hρ k).1, mul_mon, map_mul]
    simp [mon, mul_assoc]
  · split_ifs with h
    · simp [h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]

variable [CompleteSpace R]

theorem IsLaurentAnalyticOn.tendsto (h : L.IsLaurentAnalyticOn τ S (L.torus ρ) F) : Tendsto (L.avg ρ F) atTop (𝓝 (L.shnirelmanIntegral ρ F)) := by
  refine CauchySeq.tendsto_limUnder ?_
  induction h with
  | term r α _ => exact (avg_term hρ r α).cauchySeq
  | add _ _ a b => rw [avg_add]; exact a.add b
  | @lim F G _ h ih =>
    refine Metric.cauchySeq_iff'.2 fun δ hδ => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (ih _ (half_pos hδ)) _ (half_pos hδ)
    have k (s) : ‖L.avg ρ F s - L.avg ρ (G (δ / 2)) s‖ ≤ δ / 2 := by
      simpa only [avg, Finset.sum_sub_distrib, mul_sub] using avg_le hρ (h _ (half_pos hδ)) s
    simp only [dist_eq_norm] at hN ⊢
    exact ⟨N, fun n hn => (norm_sub_le_trans_ultrametric₂ (norm_sub_le_trans_ultrametric₂ (k n) (hN n hn).le) (by rw [norm_sub_rev]; exact k N)).trans_lt (half_lt_self hδ)⟩

theorem IsLaurentAnalyticOn.tendsto_avg_principalPart₂ (h : L.IsLaurentAnalyticOn τ S (L.torus ρ) F) (α : Idx p d) :
    Tendsto (L.avg ρ fun x => τ.tm (L.mono x α) * F x) atTop (𝓝 (L.pp τ.tm ρ F α)) :=
  ((IsLaurentAnalyticOn.monomial α.1 (by simp)).mul hρ.dom h.univ).tendsto hρ

theorem principalPart_congr₂ {tm : T → R} (h : ∀ x ∈ L.torus ρ, F x = G x) : L.pp tm ρ F = L.pp tm ρ G :=
  funext fun _ => shnirelmanIntegral_congr₂ hρ fun x hx => by rw [h x hx]

theorem principalPart_add₂ (hF : L.IsLaurentAnalyticOn τ S (L.torus ρ) F) (hG : L.IsLaurentAnalyticOn τ S (L.torus ρ) G) (α : Idx p d) :
    L.pp τ.tm ρ (fun x => F x + G x) α = L.pp τ.tm ρ F α + L.pp τ.tm ρ G α := by
  refine Tendsto.limUnder_eq ?_
  simpa only [mul_add, avg_add] using (hF.tendsto_avg_principalPart₂ hρ α).add (hG.tendsto_avg_principalPart₂ hρ α)

theorem principalPart_sub₂ (hF : L.IsLaurentAnalyticOn τ S (L.torus ρ) F) (hG : L.IsLaurentAnalyticOn τ S (L.torus ρ) G) (α : Idx p d) :
    L.pp τ.tm ρ (fun x => F x - G x) α = L.pp τ.tm ρ F α - L.pp τ.tm ρ G α := by
  rw [eq_sub_iff_add_eq, ← principalPart_add₂ hρ (hF.sub hρ.dom hG) hG]; simp

theorem principalPart_sum₂ {ι : Type} (s : Finset ι) (c : ι → R) {F : ι → (d → L.X) → R} (h : ∀ i ∈ s, L.IsLaurentAnalyticOn τ S (L.torus ρ) (F i))
    (α : Idx p d) : L.pp τ.tm ρ (fun x => ∑ i ∈ s, c i * F i x) α = ∑ i ∈ s, c i * L.pp τ.tm ρ (F i) α := by
  refine Tendsto.limUnder_eq ((tendsto_finsetSum s fun i hi => ((h i hi).tendsto_avg_principalPart₂ hρ α).const_mul (c i)).congr fun n => ?_)
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem norm_principalPart_le₃ (hF : L.IsLaurentAnalyticOn τ S (L.torus ρ) F) (h : ∀ x ∈ L.torus ρ, ‖F x‖ ≤ M) (α : Idx p d) :
    ‖L.pp τ.tm ρ F α‖ ≤ ‖τ.tm (mon ρ α.1)‖ * M :=
  le_of_tendsto' (hF.tendsto_avg_principalPart₂ hρ α).norm (avg_le hρ fun x hx => norm_mul_le_of_le (norm_mono hx _).le (h x hx))

theorem norm_principalPart_mul_le₂ (hF : L.IsLaurentAnalyticOn τ S (L.torus ρ) F) (h : ∀ x ∈ L.torus ρ, ‖F x‖ ≤ M) (α : Idx p d) :
    ‖L.pp τ.tm ρ F α‖ * ‖τ.tm (mon ρ (-α.1))‖ ≤ M := by
  rw [mon_neg, τ.norm_inv, mul_inv_le_iff₀' (τ.pos (mon_ne hρ.1 _))]; exact norm_principalPart_le₃ hρ hF h α

theorem principalPart_monomial (r : R) (β : d → IntAwayPrime p) (α : Idx p d) :
    L.pp τ.tm ρ (fun x => r * τ.tm (L.mono x β)) α = if α.1 = -β then r else 0 := by
  simp only [eq_neg_iff_add_eq_zero]
  rw [← (avg_term (L := L) (τ := τ) hρ r (α.1 + β)).limUnder_eq]
  exact shnirelmanIntegral_congr₂ hρ fun x hx => by simp only [mono, mon_add (hρ.dom.ne hx), map_mul]; ring

theorem principalPart_eq_zero_of_holomorphic (hF : L.IsLaurentAnalyticOn τ S (L.torus ρ) F) {i : d} (hi : i ∉ S) (α : Idx p d) : L.pp τ.tm ρ F α = 0 := by
  refine hF.ext hρ.dom (L.pp τ.tm ρ · α) _ (fun F G a b => principalPart_add₂ hρ a b α) (fun F δ _ a b => norm_principalPart_le₃ hρ a b α) fun r β h => ?_
  rw [principalPart_monomial hρ, if_neg fun e => (h i hi).not_gt (by simpa [e] using α.2 i)]

theorem principalPart_indep_radius (hρ' : Rad ρ') (hF : L.IsLaurentAnalyticOn τ S (L.torus ρ ∪ L.torus ρ') F) : L.pp τ.tm ρ F = L.pp τ.tm ρ' F := by
  ext α
  have l {F} (h : L.IsLaurentAnalyticOn τ S (L.torus ρ ∪ L.torus ρ') F) := h.mono subset_rfl Set.subset_union_left
  have r {F} (h : L.IsLaurentAnalyticOn τ S (L.torus ρ ∪ L.torus ρ') F) := h.mono subset_rfl Set.subset_union_right
  refine sub_eq_zero.1 (hF.ext (hρ.dom.union hρ'.dom) (fun F => L.pp τ.tm ρ F α - L.pp τ.tm ρ' F α)
    (max ‖τ.tm (mon ρ α.1)‖ ‖τ.tm (mon ρ' α.1)‖) (fun F G a b => ?_) (fun F δ _ a b => ?_) fun r β _ => ?_)
  · rw [principalPart_add₂ hρ (l a) (l b), principalPart_add₂ hρ' (r a) (r b)]; ring
  · exact norm_sub_le_of_le_ultrametric₂ ((norm_principalPart_le₃ hρ (l a) (fun x hx => b x (.inl hx)) α).trans (by gcongr; simp))
      ((norm_principalPart_le₃ hρ' (r a) (fun x hx => b x (.inr hx)) α).trans (by gcongr; simp))
  · rw [principalPart_monomial hρ, principalPart_monomial hρ', sub_self]

omit hρ in
theorem _root_.ArtinSoluble.P.Phase.null_iff {ι : Type} {l : Filter ι} {b : ι → ℝ} (h : ∀ i, 0 ≤ b i) :
    Tendsto b l (𝓝 0) ↔ ∀ δ > 0, ∀ᶠ i in l, b i ≤ δ := by
  simp [Metric.nhds_basis_closedBall.tendsto_right_iff, abs_of_nonneg (h _)]

theorem principalPart_converges (hF : L.IsLaurentAnalyticOn τ S (L.torus ρ) F) : τ.Conv ρ (L.pp τ.tm ρ F) := by
  refine (null_iff fun _ => by positivity).2 fun δ hδ => ?_
  simp only [mon_neg, τ.norm_inv, mul_inv_le_iff₀' (τ.pos (mon_ne hρ.1 _))]
  induction hF with
  | term r β _ =>
    filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually (eventually_cofinite_ne (-β))] with α h
    rw [principalPart_monomial hρ, if_neg h, norm_zero]; positivity
  | add a b c e => filter_upwards [c, e] with α c e; rw [principalPart_add₂ hρ a b]; exact norm_add_le_of_le_ultrametric₄ c e
  | lim G a h ih =>
    refine (ih δ hδ).mono fun α => nle ?_
    rw [← principalPart_sub₂ hρ (.lim G a h) (a δ hδ)]
    exact norm_principalPart_le₃ hρ (.sub hρ.dom (.lim G a h) (a δ hδ)) (h δ hδ) α

variable (L τ) in
def fn (t : Idx p d → R) (x : d → L.X) : R := ∑' β : Idx p d, t β * τ.tm (L.mono x (-β.1))

omit hρ in
theorem isLaurentAnalyticOn_fn_of_converges {t : Idx p d → R} (h : τ.Conv ρ t) : L.IsLaurentAnalyticOn τ .univ (L.torus ρ) (L.fn τ t) :=
  .tsum (fun β => .term _ _ (by simp)) h fun _ hx _ => norm_mul_le_of_le le_rfl (norm_mono hx _).le

theorem principalPart_fn_eq_self {t : Idx p d → R} (h : τ.Conv ρ t) : L.pp τ.tm ρ (L.fn τ t) = t := by
  ext α
  refine eq_of_forall_dist_le fun δ hδ => ?_
  have h0 := τ.pos (mon_ne hρ.1 α.1)
  obtain ⟨s, hs, hα⟩ := ((tail_le (V := R) h (div_pos hδ h0)).and (eventually_ge_atTop {α})).exists
  have A : L.IsLaurentAnalyticOn τ .univ (L.torus ρ) _ := .sum s fun β _ => .term (t β) (-β.1) (by simp)
  have := norm_principalPart_le₃ hρ ((isLaurentAnalyticOn_fn_of_converges h).sub hρ.dom A) (fun x hx => hs _ fun _ => norm_mul_le_of_le le_rfl (norm_mono hx _).le) α
  have e := principalPart_monomial (L := L) (τ := τ) hρ 1
  simp only [one_mul] at e
  rw [principalPart_sub₂ hρ (isLaurentAnalyticOn_fn_of_converges h) A, principalPart_sum₂ (S := .univ) hρ _ _ fun β _ => .monomial _ (by simp), mul_div_cancel₀ _ h0.ne'] at this
  simpa [e, Subtype.val_inj, Finset.singleton_subset_iff.1 hα, dist_eq_norm] using this

end
end ArtinSoluble.P.Phase.LT

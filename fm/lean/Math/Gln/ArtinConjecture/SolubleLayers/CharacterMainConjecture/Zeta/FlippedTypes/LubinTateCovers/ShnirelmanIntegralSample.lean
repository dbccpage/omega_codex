import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Operators
open Filter Topology
namespace ArtinSoluble.P.Phase.LT
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] {τ : Teich p T R}

structure IsSampleSet (ρ : d → T) (W : Set (d → L.X)) : Prop where
  rad : Rad ρ
  sub : W ⊆ L.torus ρ
  pt {n ω} : (ω ∈ Fintype.piFinset fun _ : d => Polynomial.nthRootsFinset n (1 : T)) → (fun i => L.pt (ρ i * ω i)) ∈ W

namespace IsSampleSet
variable {S : Set d} {W : Set (d → L.X)} {F G : (d → L.X) → R} {ρ : d → T} {M : ℝ} (hρ : IsSampleSet ρ W)
include hρ

theorem dom : L.Dom W := fun i => let ⟨a, b, h, k, l⟩ := hρ.rad.dom (L := L) i; ⟨a, b, h, k, fun x o => l x (hρ.sub o)⟩

theorem avg_le (h : ∀ x ∈ W, ‖F x‖ ≤ M) (s : ℕ) : ‖L.avg ρ F s‖ ≤ M :=
  nmul (npow (by simp) _) (norm_sum_le_of_le_ultrametric ((norm_nonneg _).trans (h _ (hρ.pt (n := 1) (ω := 1) (by simp)))) fun _ k => h _ (hρ.pt k))

theorem shnirelmanIntegral_congr (h : ∀ x ∈ W, F x = G x) : L.shnirelmanIntegral ρ F = L.shnirelmanIntegral ρ G := by
  unfold shnirelmanIntegral avg
  congr! 4 with s ω k
  exact h _ (hρ.pt k)

theorem tendsto (h : L.IsLaurentAnalyticOn τ S W F) : Tendsto (L.avg ρ F) atTop (𝓝 (L.shnirelmanIntegral ρ F)) := by
  refine CauchySeq.tendsto_limUnder ?_
  induction h with
  | term r α _ => exact (avg_term hρ.rad r α).cauchySeq
  | add _ _ a b => rw [avg_add]; exact a.add b
  | @lim F G _ h ih =>
    refine Metric.cauchySeq_iff'.2 fun δ hδ => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (ih _ (half_pos hδ)) _ (half_pos hδ)
    have k (s) : ‖L.avg ρ F s - L.avg ρ (G (δ / 2)) s‖ ≤ δ / 2 := by
      simpa only [avg, Finset.sum_sub_distrib, mul_sub] using avg_le hρ (h _ (half_pos hδ)) s
    simp only [dist_eq_norm] at hN ⊢
    exact ⟨N, fun n hn => (norm_sub_le_trans_ultrametric₂ (norm_sub_le_trans_ultrametric₂ (k n) (hN n hn).le) (by rw [norm_sub_rev]; exact k N)).trans_lt (half_lt_self hδ)⟩

theorem tendsto_avg_principalPart (h : L.IsLaurentAnalyticOn τ S W F) (α : Idx p d) :
    Tendsto (L.avg ρ fun x => τ.tm (L.mono x α) * F x) atTop (𝓝 (L.pp τ.tm ρ F α)) :=
  tendsto hρ ((IsLaurentAnalyticOn.monomial α.1 (by simp)).mul hρ.dom h.univ)

theorem principalPart_congr {tm : T → R} (h : ∀ x ∈ W, F x = G x) : L.pp tm ρ F = L.pp tm ρ G :=
  funext fun _ => shnirelmanIntegral_congr hρ fun x hx => by rw [h x hx]

theorem principalPart_add (hF : L.IsLaurentAnalyticOn τ S W F) (hG : L.IsLaurentAnalyticOn τ S W G) (α : Idx p d) :
    L.pp τ.tm ρ (fun x => F x + G x) α = L.pp τ.tm ρ F α + L.pp τ.tm ρ G α := by
  refine Tendsto.limUnder_eq ?_
  simpa only [mul_add, avg_add] using (tendsto_avg_principalPart hρ hF α).add (tendsto_avg_principalPart hρ hG α)

theorem principalPart_sub (hF : L.IsLaurentAnalyticOn τ S W F) (hG : L.IsLaurentAnalyticOn τ S W G) (α : Idx p d) :
    L.pp τ.tm ρ (fun x => F x - G x) α = L.pp τ.tm ρ F α - L.pp τ.tm ρ G α := by
  rw [eq_sub_iff_add_eq, ← principalPart_add hρ (hF.sub hρ.dom hG) hG]; simp

theorem principalPart_sum {ι : Type} (s : Finset ι) (c : ι → R) {F : ι → (d → L.X) → R} (h : ∀ i ∈ s, L.IsLaurentAnalyticOn τ S W (F i))
    (α : Idx p d) : L.pp τ.tm ρ (fun x => ∑ i ∈ s, c i * F i x) α = ∑ i ∈ s, c i * L.pp τ.tm ρ (F i) α := by
  refine Tendsto.limUnder_eq ((tendsto_finsetSum s fun i hi => (tendsto_avg_principalPart hρ (h i hi) α).const_mul (c i)).congr fun n => ?_)
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem norm_principalPart_le₂ (hF : L.IsLaurentAnalyticOn τ S W F) (h : ∀ x ∈ W, ‖F x‖ ≤ M) (α : Idx p d) :
    ‖L.pp τ.tm ρ F α‖ ≤ ‖τ.tm (mon ρ α.1)‖ * M :=
  le_of_tendsto' (tendsto_avg_principalPart hρ hF α).norm (avg_le hρ fun x hx => norm_mul_le_of_le (norm_mono (hρ.sub hx) _).le (h x hx))

theorem norm_principalPart_mul_le (hF : L.IsLaurentAnalyticOn τ S W F) (h : ∀ x ∈ W, ‖F x‖ ≤ M) (α : Idx p d) :
    ‖L.pp τ.tm ρ F α‖ * ‖τ.tm (mon ρ (-α.1))‖ ≤ M := by
  rw [mon_neg, τ.norm_inv, mul_inv_le_iff₀' (τ.pos (mon_ne hρ.rad.1 _))]; exact norm_principalPart_le₂ hρ hF h α

theorem principalPart_eq_zero_of_notMem (hF : L.IsLaurentAnalyticOn τ S W F) {i : d} (hi : i ∉ S) (α : Idx p d) : L.pp τ.tm ρ F α = 0 := by
  refine hF.ext hρ.dom (L.pp τ.tm ρ · α) _ (fun F G a b => principalPart_add hρ a b α) (fun F δ _ a b => norm_principalPart_le₂ hρ a b α) fun r β h => ?_
  rw [principalPart_monomial hρ.rad, if_neg fun e => (h i hi).not_gt (by simpa [e] using α.2 i)]

theorem principalPart_conv (hF : L.IsLaurentAnalyticOn τ S W F) : τ.Conv ρ (L.pp τ.tm ρ F) := by
  refine (null_iff fun _ => by positivity).2 fun δ hδ => ?_
  simp only [mon_neg, τ.norm_inv, mul_inv_le_iff₀' (τ.pos (mon_ne hρ.rad.1 _))]
  induction hF with
  | term r β _ =>
    filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually (eventually_cofinite_ne (-β))] with α h
    rw [principalPart_monomial hρ.rad, if_neg h, norm_zero]; positivity
  | add a b c e => filter_upwards [c, e] with α c e; rw [principalPart_add hρ a b]; exact norm_add_le_of_le_ultrametric₄ c e
  | lim G a h ih =>
    refine (ih δ hδ).mono fun α => nle ?_
    rw [← principalPart_sub hρ (.lim G a h) (a δ hδ)]
    exact norm_principalPart_le₂ hρ (.sub hρ.dom (.lim G a h) (a δ hδ)) (h δ hδ) α

variable {g b} {m : (d → L.X) → T} (h : L.Adm ρ g b) (hm : L.IsMul m) (to' : Set.MapsTo (L.aff g b) W W)
include h hm to'

theorem isLaurentAnalyticOn_mul_comp_aff (hF : L.IsLaurentAnalyticOn τ S W F) : L.IsLaurentAnalyticOn τ S W fun x => τ.tm (m x) * F (L.aff g b x) :=
  ((hm.1 _ hρ.dom).any.tm hρ.dom).mul hρ.dom (hF.comp hρ.dom (fun i => let ⟨u, c, l, k⟩ := h.near i; ⟨u, c, l, fun x o => k x (hρ.sub o)⟩) to')

theorem op_principalPart {S : Set d} (hF : L.IsLaurentAnalyticOn τ S W F) :
    L.op τ.tm ρ (L.aff g b) m (L.pp τ.tm ρ F) = L.pp τ.tm ρ fun x => τ.tm (m x) * F (L.aff g b x) := by
  ext α
  refine sub_eq_zero.1 (hF.ext hρ.dom (fun F => L.op τ.tm ρ (L.aff g b) m (L.pp τ.tm ρ F) α -
    L.pp τ.tm ρ (fun x => τ.tm (m x) * F (L.aff g b x)) α) ‖τ.tm (mon ρ α.1)‖ (fun F G a c => ?_) (fun F δ _ a c => ?_) fun r β _ => ?_)
  · simp only [op, principalPart_add hρ a c, mul_add]
    rw [principalPart_add hρ (isLaurentAnalyticOn_mul_comp_aff hρ h hm to' a) (isLaurentAnalyticOn_mul_comp_aff hρ h hm to' c),
      (hasSum_op h hm (principalPart_conv hρ a) α).summable.tsum_add (hasSum_op h hm (principalPart_conv hρ c) α).summable]
    ring
  · exact norm_sub_le_of_le_ultrametric₂ (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun β =>
      (ker_mul_le h hm α β _).trans (mul_le_mul_of_nonneg_left (norm_principalPart_mul_le hρ a c β) (norm_nonneg _)))
      (norm_principalPart_le₂ hρ (isLaurentAnalyticOn_mul_comp_aff hρ h hm to' a) (fun x hx => nmul (τ.le_one (hm.2 x)) (c _ (to' hx))) α)
  simp only [op, principalPart_monomial hρ.rad, sub_eq_zero]
  by_cases k : ∀ i, 0 < (-β) i
  · rw [tsum_eq_single ⟨-β, k⟩ fun γ e => by rw [if_neg fun c => e (Subtype.ext c), mul_zero], if_pos rfl, mul_comm]
    have := LT.principalPart_sum₂ (τ := τ) hρ.rad {()} (fun _ => r) (fun _ _ => isLaurentAnalyticOn_kernel h hm β) α
    simpa only [ker, Finset.sum_singleton, neg_neg, map_mul, mul_left_comm r] using this.symm
  · obtain ⟨i, hi⟩ := not_forall.1 k
    rw [principalPart_eq_zero_of_notMem hρ (isLaurentAnalyticOn_mul_comp_aff hρ h hm to' (.term (S := {i}ᶜ) r β (by simpa using hi))) (i := i) (by simp)]
    have (γ : Idx p d) : γ.1 ≠ -β := fun e => k (e ▸ γ.2)
    simp [this]


end ArtinSoluble.P.Phase.LT.IsSampleSet

import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ContourIntegrals.FractionBound
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
open C.Rec Loc IteratedIntegrals
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F} {J : Type} [LinearOrder J] [Fintype J]
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ_[p] H] [IsUltrametricDist H] (G : Gauge Λ J H)
  {s s' c B r : ℝ} {C : Set (Sp Λ J)} {A : Set K} {z : (Node Λ J → ℂ_[p]) × H} {Φ : Node Λ J → ℂ_[p]}

variable (Λ J) in
theorem exists_box (r0 : 0 < r) : ∃ C : Set (Sp Λ J), IsBox C ∧ box Λ r ⊆ pt ⁻¹' C := by
  refine ⟨_, ⟨PerfectoidCovers.isCompact_of_bdd (V := ⋂ j, Pt.comap (legAt Λ j) ⁻¹' ({z | z (Hol.coord _ 0 1) ≤ 1 - r} ∩ ⋂ σ, {z | r ≤ z (lE Λ σ)})) ?_ fun j => ?_, fun _ m => m.1,
    fun x m j σ => (r0.trans_le (Set.mem_iInter.1 (Set.mem_iInter.1 m.2 j).2 σ)).ne'⟩, fun ω m => ⟨pt_mem ω, Set.mem_iInter.2 fun j =>
      ⟨?_, Set.mem_iInter.2 fun σ => ((m j).2 σ).trans (l_pt ω j σ).ge⟩⟩⟩
  · exact isClosed_iInter fun j => ((isClosed_le (Pt.continuous_val _) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_le continuous_const (Pt.continuous_val _))).preimage (Pt.continuous_comap _)
  · filter_upwards [Ico_mem_nhdsLT (sub_lt_self 1 r0)] with ρ h x m
    rw [← legAt_coord]; exact le_trans (Set.mem_iInter.1 m.2 j).1 h.1
  · show leg (cpt _ ω.y) j _ ≤ _
    rw [leg_cpt, SheetPushforward.cpt_coord]; exact (m j).1.2
theorem IsBox.near (h : IsBox C) : ∀ᶠ r in 𝓝[>] 0, ∀ x ∈ C, ∀ᶠ ω in comap pt (𝓝 x), ω ∈ box Λ r := by
  have key {f : Sp Λ J → ℝ} (c : Continuous f) (pos : ∀ x ∈ C, 0 < f x) : ∀ᶠ r in 𝓝[>] 0, ∀ x ∈ C, ∀ᶠ ω in comap pt (𝓝 x), r ≤ f (pt ω) :=
    (eventually_low h.compact c.continuousOn pos).mono fun r l x m => ((c.tendsto x).eventually_const_le (l x m)).comap pt
  have c (j a) : Continuous fun x : Sp Λ J => leg x j a := Pt.continuous_val (legAt Λ j a)
  filter_upwards [eventually_all.2 fun j => key (c j (Hol.coord _ 0 1)) fun x m => (Pt.nonneg _ _).lt_of_ne' (by simpa using (h.legged m).2 j),
    eventually_all.2 fun j => key (f := fun x => 1 - leg x j (Hol.coord _ 0 1)) (continuous_const.sub (c j _)) fun x m => sub_pos.2 (coord_mem (leg_mem (h.le m) j)).2,
    eventually_all.2 fun j => eventually_all.2 fun σ => key (c j (lE Λ σ)) fun x m => (Pt.nonneg _ _).lt_of_ne' (h.off x m j σ)] with r a b l x m
  refine eventually_all.2 fun j => ?_
  filter_upwards [a j x m, b j x m, eventually_all.2 fun σ => l j σ x m] with ω a b l
  simp only [pt, leg_cpt, SheetPushforward.cpt_coord, l_cpt] at a b l
  exact ⟨⟨a, le_sub_comm.1 b⟩, l⟩
theorem IsBox.nhds (h : IsBox C) : ∃ C', IsBox C' ∧ ∀ x ∈ C, ∀ᶠ ω in comap pt (𝓝 x), pt ω ∈ C' :=
  have ⟨_, r0, n⟩ := exists_small h.near
  (exists_box Λ J r0).imp fun _ k => ⟨k.1, fun x m => (n x m).mono k.2⟩

variable (Λ J) in
def lw (w : Emb p K → ℕ) : Hol (LegDisc Λ J) := ∏ j, ∏ τ, legAt Λ j (lE Λ τ) ^ w τ
theorem pow_le_lw {x : Sp Λ J} (r0 : 0 ≤ r) (h : ∀ j τ, r ≤ leg x j (lE Λ τ)) (w) : r ^ ((∑ τ, w τ) * Fintype.card J) ≤ x (lw Λ J w) := by
  rw [pow_mul, ← Finset.prod_pow_eq_pow_sum, Fintype.card, ← Finset.prod_const]
  simp only [lw, map_prod, map_pow]; gcongr with j _ τ; exact h j τ
theorem limit_integral_aux_condition (w) : Den (lw Λ J w) := fun x _ o => by
  simp only [lw, map_prod, map_pow, Finset.prod_ne_zero_iff]; exact fun j _ τ _ => pow_ne_zero _ (o j τ)
theorem exists_value (f : J → Λ.B1.D.hol) (n) : ∃ a d, (∀ x ∈ NonzeroLegsLocus Λ J, x d ≠ 0) ∧ Den d ∧ ∀ Ψ, term Ψ f n = value a d Ψ := by
  have h : ∀ x ∈ NonzeroLegsLocus Λ J, x (∏ j, Hol.coord _ j 1 ^ n j) ≠ 0 := fun x m => by
    simp only [map_prod, map_pow, Finset.prod_ne_zero_iff]; exact fun j _ => pow_ne_zero _ (m.2 j)
  refine ⟨∏ j, legAt Λ j (Hol.mk _ (f j).1), _, h, fun x m o => h x ((mem_legged m).2 fun j => (o j).pos m), fun Ψ => funext fun ω => ?_⟩
  simp only [term, value, Finset.prod_mul_distrib, Finset.prod_div_distrib, map_prod, map_pow, ev_legAt, Hol.ev_mk (f _).2, PerfectoidCovers.ev_coord]; rfl

namespace Gauge
def has (s : ℝ) (A : Set K) : Submodule ℂ_[p] ((Node Λ J → ℂ_[p]) × H) where
  carrier := {z | ∃ f : ℕ → _, (∀ n, f n ∈ G.pres s A) ∧ Tendsto (fun n => (f n).2) atTop (𝓝 z.2) ∧ ∀ C, IsBox C → TendstoUniformlyOn (fun n => (f n).1) z.1 atTop (pt ⁻¹' C)}
  zero_mem' := ⟨0, fun _ => zero_mem _, tendsto_const_nhds, fun _ _ _ m => .of_forall fun _ _ _ => refl_mem_uniformity m⟩
  add_mem' := fun ⟨f, a, b, c⟩ ⟨f', a', b', c'⟩ => ⟨f + f', fun n => add_mem (a n) (a' n), b.add b', fun C h => (c C h).add (c' C h)⟩
  smul_mem' := fun k _ ⟨f, a, b, c⟩ => ⟨k • f, fun n => Submodule.smul_mem _ k (a n), b.const_smul k, fun C h => (uniformContinuous_const_smul k).comp_tendstoUniformlyOn (c C h)⟩
theorem pres_has (h : z ∈ G.pres s A) : z ∈ G.has s A := ⟨fun _ => z, fun _ => h, tendsto_const_nhds, fun _ _ _ m => .of_forall fun _ _ _ => refl_mem_uniformity m⟩
theorem pres_mono (l : s' ∈ Set.Ioo 0 s) : G.pres s A ≤ G.pres s' .univ :=
  Submodule.span_mono fun _ ⟨a, d, Ψ, hd, h, e⟩ => ⟨a, d, Ψ, hd, fun j => ⟨contour_mono (h j).1 l, fun _ _ _ => trivial⟩, e⟩

theorem has_le (s0 : 0 < s) (car : Carries s A C) (c0 : 0 < c) (w : ∀ x ∈ C, 1 < c * G.wt x) (B0 : 0 < B) (hz : z ∈ G.has s A)
    (l : ∀ x ∈ C, ∀ᶠ ω in comap pt (𝓝 x), (∀ j, ω.u j ∈ A) → ‖z.1 ω‖ ≤ B) : ‖z.2‖ ≤ c * (2 * B) := by
  obtain ⟨f, m, t, u⟩ := hz
  obtain ⟨C', b, n⟩ := car.nhds
  refine le_of_tendsto t.norm ((Metric.tendstoUniformlyOn_iff.1 (u C' b) B B0).mono fun i h => G.pres_le s0 car c0 w B0 (m i) fun x k => ?_)
  filter_upwards [l x k, n x k] with ω l n a
  simpa using Ser.add_le' ((dist_eq_norm' _ _).ge.trans (h ω n).le) (l a)

def graph : Submodule ℂ_[p] ((Node Λ J → ℂ_[p]) × H) where
  carrier := {z | ∀ᶠ s in 𝓝[>] 0, z ∈ G.has s .univ}
  zero_mem' := by simp
  add_mem' h k := by rw [Set.mem_setOf] at *; exact (h.and k).mono fun _ h => add_mem h.1 h.2
  smul_mem' c _ h := by rw [Set.mem_setOf] at *; exact h.mono fun _ => Submodule.smul_mem _ c
theorem exists_linear : ∃ I : (Node Λ J → ℂ_[p]) →ₗ[ℂ_[p]] H, ∀ z ∈ G.graph, I z.1 = z.2 := exists_of_graph _ fun z m e => by
  obtain ⟨s, s0, m⟩ := exists_small m
  obtain ⟨C, car⟩ := exists_carries Λ J s0
  obtain ⟨c, c0, w⟩ := G.exists_wt car.1 1
  refine norm_le_zero_iff.1 (le_of_forall_gt fun ε ε0 => ?_)
  obtain ⟨B, B0, l⟩ := exists_pos_mul_lt ε0 (c * 2)
  exact (G.has_le s0 car c0 w B0 m fun _ _ => .of_forall fun _ _ => by simpa [e] using B0.le).trans_lt (by rwa [← mul_assoc])
theorem graph_countable : ∃ X : Set H, X.Countable ∧ ∀ S : Submodule ℂ_[p] H, IsClosed (S : Set H) → X ⊆ S → ∀ z ∈ G.graph, z.2 ∈ S :=
  G.exists_countable.imp fun _ h => ⟨h.1, fun S cl le _ m => have ⟨s, s0, _, m, t, _⟩ := exists_small m; cl.mem_of_tendsto t (.of_forall fun n => h.2 S cl le s s0 (m n))⟩

theorem mem_graph {γ : J → Kˣ} (s0 : 0 < s) (h : z ∈ (G.act γ).has s A) : (fun ω => z.1 (γ • ω), z.2) ∈ G.graph := by
  obtain ⟨t, t0, ct⟩ := contour_act s0 γ
  have off {x : Sp Λ J} (o : ∀ j, Off x j) (j) : Off (x.comap (monomialPullback Λ γ 1)) j := fun σ => by rw [leg_act, l_sc]; exact mul_ne_zero (γ j).norm_pos.ne' (o j σ)
  have le : (G.act γ).pres s A ≤ (G.pres t .univ).comap ((LinearMap.funLeft ℂ_[p] ℂ_[p] fun ω : Node Λ J => γ • ω).prodMap .id) := Submodule.span_le.2 <| by
    rintro _ ⟨a, d, Ψ, hd, h, rfl⟩
    have hd' : Den (monomialPullback Λ γ 1 d) := fun x m o => hd _ (mapsTo_comap_actP γ 1 m) (off o)
    refine Submodule.subset_span ⟨monomialPullback Λ γ 1 a, _, pullbackContours γ Ψ, hd', fun j => ⟨ct Ψ j (h j).1, fun _ _ _ => trivial⟩, Prod.ext (funext fun ω => ?_) ?_⟩
    · simp only [value, eval_actP]; rfl
    obtain ⟨ρ, u, e⟩ := (G.act γ).exists_int s0 fun j => (h j).1
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply]
    rw [e, G.int_flag t0 (fun j => ct Ψ j (h j).1) ((Flag.of_univ u).act γ) hd', pair_eq, pair_eq, ← map_beta]
    refine congrArg G.cl (funext fun ε => (map_mul (AlexanderSpanierDeRhamCochain.map (monomialPullback Λ γ 1)) _ _).trans (congrArg (· * _) ?_))
    simp only [fr, map_mul]; exact congrArg₂ _ (AlexanderSpanierDeRhamCochain.map_var a) (AlexanderSpanierDeRhamCochain.map_inv d)
  obtain ⟨f, m, l, u⟩ := h
  refine mem_of_superset (Ioo_mem_nhdsGT t0) fun r k => ⟨_, fun n => G.pres_mono k (le (m n)), l, fun C b => ?_⟩
  exact ((u _ ⟨b.compact.image (Pt.continuous_comap (monomialPullback Λ γ 1)), Set.image_subset_iff.2 fun _ m => mapsTo_comap_actP γ 1 (b.le m),
    Set.forall_mem_image.2 fun x m => off (b.off x m)⟩).comp fun ω : Node Λ J => γ • ω).mono fun ω m => ⟨_, m, PerfectoidCovers.comap_cpt (PerfectoidCovers.isMor_smul_perm_legDisc γ 1) ω.y⟩

theorem exists_has [CompleteSpace H] (s0 : 0 < s) (h : IsInt s' Φ) (w) (κ : K → ℂ_[p]) (κ1 : ∀ u, ‖κ u‖ ≤ 1)
    (on : ∀ Ψ : Option J → K → ℂ_[p], IsContour s' Ψ → IsContourOn s (fun a u => κ u * Ψ a u) A) (fix : ∀ ω, (∏ j, κ (ω.u j)) * Φ ω = Φ ω) :
    ∃ v, (fun ω => Φ ω / Hol.ev _ ω.y (lw Λ J w), v) ∈ G.has s A := by
  let μ (ω : Node Λ J) := (∏ j, κ (ω.u j)) / Hol.ev _ ω.y (lw Λ J w)
  have le : .span ℂ_[p] (terms Λ J s') ≤ ((G.pres s A).map (.fst _ _ _)).comap (.mulLeft ℂ_[p] μ) := Submodule.span_le.2 <| by
    rintro _ ⟨Ψ, f, n, c, rfl⟩
    obtain ⟨a, d, -, hd, e⟩ := exists_value f n
    refine ⟨_, G.mem_pres (d := d * lw Λ J w) a (fun x m o => by rw [map_mul]; exact mul_ne_zero (hd x m o) (limit_integral_aux_condition w x m o)) fun j => on _ (c j), funext fun ω => ?_⟩
    simp only [e, LinearMap.fst_apply, LinearMap.mulLeft_apply, Pi.mul_apply, value, μ, map_mul, Finset.prod_mul_distrib]; ring
  obtain ⟨r, -, r0, t⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  choose g m near using fun n => h _ (r0 n)
  choose f m e using fun n => le (m n)
  have u (C) (b : IsBox C) : TendstoUniformlyOn (fun n => (f n).1) (fun ω => Φ ω / Hol.ev _ ω.y (lw Λ J w)) atTop (pt ⁻¹' C) := Metric.tendstoUniformlyOn_iff.2 fun ε ε0 => by
    obtain ⟨q, q0, lo⟩ := b.low (limit_integral_aux_condition w)
    filter_upwards [t.eventually b.near, t (Ioo_mem_nhdsGT (mul_pos ε0 q0))] with n k l ω m
    rw [show (f n).1 = _ from e n, LinearMap.mulLeft_apply, Pi.mul_apply, ← fix, dist_eq_norm, div_mul_eq_mul_div, ← sub_div, ← mul_sub, norm_div, norm_mul, norm_prod]
    exact (div_le_div₀ (r0 n).le ((mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => κ1 _)).trans
      (near n ω ((eventually_comap.1 (k _ m)).self_of_nhds ω rfl))) q0 (lo _ m).le).trans_lt ((div_lt_iff₀ q0).2 l.2)
  refine (cauchySeq_tendsto_of_complete (u := fun n => (f n).2) (Metric.cauchySeq_iff.2 fun ε ε0 => ?_)).imp fun v t => ⟨f, m, t, u⟩
  obtain ⟨C, car⟩ := exists_carries Λ J s0
  obtain ⟨c, c0, w⟩ := G.exists_wt car.1 1
  obtain ⟨B, B0, l⟩ := exists_pos_mul_lt ε0 (c * 2)
  obtain ⟨C', b, n⟩ := car.nhds
  refine (Metric.uniformCauchySeqOn_iff.1 (u C' b).uniformCauchySeqOn B B0).imp fun N h i hi j hj => ?_
  simp only [dist_eq_norm] at h ⊢
  exact (G.pres_le (A := A) s0 ⟨car.1, fun Ψ h => car.flag Ψ fun j => ⟨⟨(h j).1.1, fun _ _ _ => trivial⟩, (h j).2⟩⟩ c0 w B0 (sub_mem (m i) (m j))
    fun x k => (n x k).mono fun ω m _ => (h i hi j hj ω m).le).trans_lt (by rwa [← mul_assoc])
end Gauge
end ArtinSoluble.L.BerkovichSpaces.ContourIntegrals

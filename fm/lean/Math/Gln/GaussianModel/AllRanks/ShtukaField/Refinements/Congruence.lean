import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.Cyclic
import Gln.GaussianModel.AllRanks.ShtukaField.ScaleShiftLattice
import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.ClusterCentres
import Gln.GaussianModel.AllRanks.AmbientModel.ErrorTermRules
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois RankTwoForms.Planes Filter Topology 𝔸 Matrix Far Finset
open Maass
open scoped NumberField
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} {I : Type} [Finite I] {w ε : ℝ}

theorem solCount_le_of_distAt {σ A : Type} [Fintype σ] [Countable A] (p : σ → A) {C : L.Sub σ} {K : σ → L.Sub Unit} (K' : σ → L.Sub Unit) {V : L.Div}
    (v : PosDiv V) (c : Bdl C) (b : ∀ s, Bdl (K s)) :
    solCount p C K' ≤ solCount p C K + ∑ s, distAt V (K' s) (K s) + (∑ s, ht (K s) + ht C) / ddeg V := by
  obtain ⟨g, x, y⟩ := ((eventually_solCount p C K).and (eventually_solCount p C K')).exists
  have b' (s : σ) := Invariant.bdl_perm (g (p s)) (b s)
  have h : ht (spread p K g) = ∑ s, ht (K s) := by
    rw [spread, directSumSub₂, ht_reindex _ (Class.pi _ b'), ht_pi b']; simp only [Invariant.ht_perm _ (b _)]
  have d : distAt V (spread p K' g) (spread p K g) = ∑ s, distAt V (K' s) (K s) := by simp [spread, directSumSub₂, distAt_reindex v, distAt_pi v, distAt_perm]
  have l := (le_div_iff₀' v.pos).2 (mul_loss_le (X := spread p K g) v.nonneg (Class.directSumSub_mem _ b') c)
  have z := (red V).loss_nonneg (spread p K' g) C
  rw [← x, ← y, ← h, ← d, distAt_eq v]; rw [Spec.loss] at l z
  linarith [le_of_abs_le ((abs_rk_sub_le ..).trans (dist_inf_inf (red V (spread p K' g)) (red V C) (red V (spread p K g)) (red V C))), dist_self (red V C)]

namespace Far

theorem eventually_cluster (l : I → Cond n) (z : 0 < w) (pos : 0 < ε) : ∃ U ∈ 𝓝 (0 : Fin n → 𝔸), ∀ᶠ g in recedingFilter n, ∀ v (S : Finset _) (a : _ → Fin n → 𝔸),
    (∀ i t, (l i).1 (address g t + v) ≠ 0 → t ∈ S) → (∀ t ∈ S, ∃ u ∈ U, a t = address g t + v + u) →
    (∀ i, |∑ t ∈ S, max ((l i).1 (a t) / (w * density g)) 0 - (∫ u, max ((l i).1 u) 0) / w| ≤ ε) ∧ ∀ (α c) {Q : Width τ} [Q.Linear] (𝒜 : Acts Q Adm L),
      Akin ε (fun i => 𝒜.model ((l i).2 / w) S (FarPoint.site ⟨g, α⟩ · + c) fun t => (l i).1 (a t) / (w * density g)) fun i => FarPoint.frame ⟨g, α⟩ 𝒜 w (l i) := by
  have p := mul_pos (half_pos pos) z
  choose χ small dom using fun i => (l i).1.exists_dominant p
  refine ⟨_, eventually_all.2 dom, ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_even (χ i) (sub_pos.2 (small i)), eventually_all.2 fun i => eventually_degree (l i).1 p,
    eventually_akin_shift (L := L) (τ := τ) l z (half_pos pos)] with g even deg akin v S a sub near
  have r := density_pos g
  have key (i) : ∑ t ∈ S, |(l i).1 (a t) / (w * density g) - (l i).1 (address g t + v) / (w * density g)| ≤ ε / 2 := by
    simp only [← sub_div, abs_div, abs_of_pos (mul_pos z r), ← sum_div]
    rw [mul_comm, ← div_div, div_le_iff₀ z]
    refine le_trans ?_ (sub_lt_sub_iff_right _ |>.1 (lt_of_abs_lt (even i v))).le
    rw [finsum_eq_sum (χ i) (subset_union_right (s₁ := S))]; gcongr ?_ / _
    exact (sum_le_sum fun t m => let ⟨u, h, e⟩ := near t m; e ▸ h i _).trans
      (sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => (abs_nonneg _).trans ((dom i).self_of_nhds _))
  refine ⟨fun i => (abs_sub_le _ (degree g ((l i).1.shift v) / w) _).trans ((add_le_add ?_ ?_).trans (add_halves ε).le), fun α c Q _ 𝒜 => ?_⟩
  · rw [degree_eq (ψ := (l i).1.shift v) (sub i), div_div, sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun t _ => ?_).trans (key i))
    rw [mul_comm _ w, ← max_div_div_right (mul_pos z r).le, zero_div]; exact abs_max_sub_max_le_abs ..
  · rw [← sub_div, abs_div, abs_of_pos z, div_le_iff₀ z]; exact (deg i v).le
  refine (Alike.image (𝒜.bijective_affine (c := c) one_ne_zero (by simp) (by simp) (by simp)) _).symm.trans_akin
    (((Akin.of_dist fun i => ?_).trans (akin α v 𝒜).symm).mono (add_halves ε).le)
  have := 𝒜.image_affine_model (w := (l i).2 / w) (S := S) (s := FarPoint.site ⟨g, α⟩) (c := c) (ψ := fun t => (l i).1 (a t) / (w * density g))
    (by simp) one_ne_zero (by simp) (by simp) (by simp)
  simp only [one_mul] at this
  rw [this, FarPoint.frame_eq ⟨g, α⟩ 𝒜 (l := (l i).shift v) (sub i)]
  exact (𝒜.dist_model_le (by simp) ..).trans (by simpa using key i)

variable [HasField n]

theorem site_intDir (g : GL (Fin n) 𝔸) (α : Fin n → 𝓞 (Fld n)) (t) : FarPoint.site ⟨g, intDir α⟩ t = embeddingInAlgebraicClosure₂ n (∑ i, t i * (α i : Fld n)) := by simp [FarPoint.site]

theorem FCyclic.site_eq {𝔭 q M} {α α' : Fin n → 𝓞 (Fld n)} (c : FCyclic 𝔭 q M α α') (g g' : GL (Fin n) 𝔸) (t) :
    FarPoint.site ⟨g', intDir α'⟩ (M.map (↑) *ᵥ t) = q * FarPoint.site ⟨g, intDir α⟩ t := by
  have (j : Fin n) : ∑ i, intDir α' i * M i j = q * intDir α j := by simpa [vecMul, dotProduct] using congr(embeddingInAlgebraicClosure₂ n (algebraMap _ _ ($c.vecMul_eq j)))
  simp only [FarPoint.site, mul_sum, mul_left_comm (q : Qbar), ← this, mulVec, dotProduct, Rat.cast_sum, sum_mul]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp; ring)

theorem eventually_clusters (l : I → Cond n) (z : 0 < w) (pos : 0 < ε) : ∀ᶠ N in divisible, ∀ᶠ g in recedingFilter n, ∀ α : Fin n → 𝓞 (Fld n), ∃ H : ℝ,
    ∀ {𝔭 q M g' α'}, Refines N M g g' → FCyclic 𝔭 q M α α' → ¬(𝔭.p : ℕ) ∣ N →
    ∀ {Q Q' : Width τ} [Q.Linear] [Q'.Linear] (F : Frame W Q) (F' : Frame W Q'), 0 < Q.scale → Q'.scale = q * Q.scale → ∃ K K' : I → L.Sub Unit,
      Akin ε K (fun i => FarPoint.frame ⟨g, intDir α⟩ F.toActs w (l i)) ∧ Alike K' (fun i => FarPoint.frame ⟨g', intDir α'⟩ F'.toActs w (l i)) ∧
      (∀ i, Bdl (K i) ∧ ht (K i) ≤ Q.scale * H) ∧
      ∀ {V θ}, PosDiv V → 0 ≤ θ → V ≤ (θ * Q.scale * Real.log 𝔭.p) • 𝔭.div W (embeddingInAlgebraicClosure₂ n) → ∀ i, distAt V (K' i) (K i) ≤ 2 * θ + ε := by
  obtain ⟨U, nhd, one⟩ := eventually_cluster (L := L) (τ := τ) l z pos
  have k : IsCompact (⋃ i, tsupport (l i).1) := isCompact_iUnion fun i => (l i).1.hasCompactSupport
  have supp {i u} (h : (l i).1 u ≠ 0) : u ∈ ⋃ i, tsupport (l i).1 := Set.mem_iUnion_of_mem i (subset_tsupport _ h)
  obtain ⟨N₀, z₀, den⟩ := (divisible_ne_zero.and (eventually_subset_lattice (k.image continuous_finite))).exists
  obtain ⟨N₁, z₁, lev⟩ := (divisible_ne_zero.and (eventually_lattice_subset
    (Continuous.tendsto' (f := 𝔸.vec (0 : Euc (Fin n))) (continuous_vec continuous_const continuous_id) 0 0 vec_zero nhd))).exists
  filter_upwards [divisible_dvd (mul_ne_zero z₁ z₀)] with N dvd
  filter_upwards [one] with g one α
  obtain ⟨Y, fin, sites⟩ := exists_cluster_vectors g k z₀
  obtain ⟨D, d₀, size⟩ := ((eventually_ge_atTop 0).and (fin.eventually_all.2 fun y _ => eventually_ge_atTop (ddeg (taylorSize W (FarPoint.site ⟨g, intDir α⟩ y))))).exists
  obtain ⟨m, mass⟩ := Finite.exists_le fun i => ε + (∫ u, max ((l i).1 u) 0) / w
  refine ⟨m * D, fun {𝔭 q M g' α'} r c co Q Q' _ _ F F' scale scale' => ?_⟩
  replace co : ¬(𝔭.p : ℕ) ∣ N₀ := fun h => co ((h.mul_left _).trans dvd)
  obtain ⟨f, int, dot, inj, onto⟩ := c.exists_clusters co
  choose b near dot using dot
  choose s int' sites using fun a => sites r (f a)
  choose! sec sec₁ sec₂ using onto
  obtain ⟨S, s₀, s₁, s₂⟩ : ∃ S : Finset (Fin n → ℚ), (∀ t ∈ S, ratToFinite t ∈ lattice _ (N₀ : ℚ)⁻¹) ∧ (∀ a i t, (l i).1 (address g t + address g' (f a)) ≠ 0 → t ∈ S) ∧
      ∀ i t', (l i).1 (address g' t') ≠ 0 → ∃ t ∈ S, ∃ a, f a + M.map (↑) *ᵥ t = t' := by
    classical
    obtain ⟨S, h⟩ := (eventually_all.2 fun i => (eventually_ge_atTop ((vectors g' (l i).1).image sec)).and
      (eventually_all.2 fun a => eventually_ge_atTop (vectors g ((l i).1.shift (address g' (f a)))))).exists
    refine ⟨{t ∈ S | ratToFinite t ∈ lattice _ (N₀ : ℚ)⁻¹}, by simp, fun a i t e => ?_, fun i t e => ?_⟩ <;> have := den _ ⟨_, supp e, rfl⟩
    · rw [map_add, finite_address_eq, finite_address_eq, add_mem_cancel_right ((integralGL_mem_iff r.2).2 (int a)), integralGL_mem_iff r.1] at this
      exact mem_filter.2 ⟨(h i).2 a (mem_vectors.2 e), this⟩
    · rw [finite_address_eq, integralGL_mem_iff r.2] at this
      exact ⟨_, mem_filter.2 ⟨(h i).1 (mem_image_of_mem _ (mem_vectors.2 e)), sec₁ t this⟩, sec₂ t this⟩
  replace one (a : Fin q) := one (address g' (f a)) S (fun t => address g' (f a + M.map (↑) *ᵥ t)) (s₁ a) fun t m =>
    let ⟨y, h, e⟩ := (r.mono dvd).address_eq (s₀ t m); ⟨_, lev y (by simpa [z₀] using h), by rw [map_add, e]; abel⟩
  obtain ⟨u, P, bij, neutral, off, cong⟩ := F.clusters_near (embeddingInAlgebraicClosure₂ n) F' c.power (fun a => sub_mem (near a) (site_mem_ring α co (int' a))) scale scale'
  let y (a : Fin q) (t) : Qbar := FarPoint.site ⟨g, intDir α⟩ t + FarPoint.site ⟨g, intDir α⟩ (s a)
  let φ (i a t) := (l i).1 (address g' (f a + M.map (↑) *ᵥ t)) / (w * density g)
  have o (a i) : P.Off (F.model ((l i).2 / w) S (y a) (φ i a)) := off.off_compl F.on_model
  refine ⟨fun i => P.mix fun a => F.model ((l i).2 / w) S (y a) (φ i a), _, ⟨.mix_left P o fun a => ((one a).2 _ _ _).le, .mix_right P o fun a => ((one a).2 _ _ _).ge⟩,
    .image bij _, fun i => ⟨neutral.bdl_mixture fun _ => F.bdl_monomialModel, ?_⟩, fun {V θ} v t d i => ?_⟩
  · refine (neutral.ht_mix (fun _ => F.bdl_monomialModel) (o · i)).trans_le (P.mean_le fun a _ => (F.bdl_model_and_ht_le_scale_mul ..).2.trans ?_)
    grw [← mass i, ← sub_le_iff_le_add.1 (le_of_abs_le ((one a).1 i)), sum_mul]; gcongr _ * ∑ t ∈ S, ?_ with t m
    by_cases e : (l i).1 (address g' (f a + M.map (↑) *ᵥ t)) = 0
    · simp only [φ, e]; simp
    · simp only [y, ← FarPoint.site_add]; exact mul_le_mul_of_nonneg_left (size _ (sites a t (supp e) (s₀ t m))) le_sup_right
  have fib (a) : {z ∈ (univ : Finset (Fin q)) ×ˢ S | z.1 = a} = S.map (.sectR a _) := by ext ⟨a', t⟩; simp [and_comm, eq_comm]
  have := (cong v t d ((l i).2 / w) (univ ×ˢ S) Prod.fst (fun z => y z.1 z.2) (fun z => φ i z.1 z.2) fun z m => ?_) ((∫ u, max ((l i).1 u) 0) / w)
  · simp only [fib, Acts.model_finsetMap, sum_map] at this
    refine le_trans (le_of_eq ?_) (this.trans (add_le_add le_rfl (expect_le ⟨⟨0, c.pos⟩, mem_univ _⟩ fun a _ => (one a).1 i)))
    refine congrArg (fun X => distAt V (u.image X) _) ?_
    have i' : Set.InjOn (fun z : Fin q × (Fin n → ℚ) => f z.1 + M.map (↑) *ᵥ z.2) ((univ : Finset (Fin q)) ×ˢ S : Finset _) :=
      fun z m z' m' => inj (s₀ z.2 (by simpa using m)) (s₀ z'.2 (by simpa using m'))
    refine (FarPoint.frame_eq ⟨g', intDir α'⟩ F'.toActs fun t h => ?_).trans ((F'.model_image i').trans ?_)
    · obtain ⟨t, m, a, e⟩ := s₂ i t h; exact mem_image.2 ⟨(a, t), by simpa, e⟩
    refine Acts.model_congr _ (fun z _ => ?_) fun z _ => by simp only [φ, r.density_eq, c.det_eq]; ring
    rw [FarPoint.site_add, c.site_eq g, site_intDir g', dot]
    simp only [y, site_intDir, map_add, map_mul, map_sub, map_natCast]; ring
  simp only [y, site_intDir, ← map_add]
  exact FPrime.powers v.nonneg d (add_mem (site_mem_ring α co (s₀ _ (mem_product.1 m).2)) (site_mem_ring α co (int' _)))

theorem eventually_count_refine (t : FarTest L n) (pos : 0 < ε) : ∀ᶠ N in divisible, ∀ᶠ g in recedingFilter n, ∀ α, ∀ᶠ 𝔭 in cofinite,
    ∀ {q M g' α'}, Refines N M g g' → FCyclic 𝔭 q M α α' → FarPoint.count W ⟨g', intDir α'⟩ t ≤ FarPoint.count W ⟨g, intDir α⟩ t + ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt pos (weightOf ((constants L).incl t.coeff) + 3 * Fintype.card t.Slots + 1)
  filter_upwards [eventually_all.2 fun a => eventually_clusters W t.label (t.kind a).2 d, divisible_ne_zero] with N h z
  filter_upwards [eventually_all.2 h] with g h α
  choose H h using (h · α)
  have s (a) : 0 < t.kind a * density g := mul_pos (t.kind a).2 (density_pos g)
  obtain ⟨D, deep, low⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop
    (∑ s, t.kind (t.frame s) * density g * H (t.frame s) + ht ((constants L).incl t.coeff))).eventually_le_const d)).exists
  filter_upwards [FPrime.tendsto_p.eventually_gt_atTop N, eventually_all.2 fun a =>
    (FPrime.tendsto_log.const_mul_atTop (mul_pos d (s a))).eventually_ge_atTop (D * fdeg n)] with 𝔭 large depth q M g' α' r c
  choose K K' akin alike height cong using fun a => h a r c (Nat.not_dvd_of_pos_of_lt z.bot_lt large)
    ((levels W).frame (t.kind a * density g)) ((levels W).frame (t.kind a * density g')) (((levels W).scale_width (s a)).symm ▸ s a)
    (by rw [Levels.scale_width _ (s a), Levels.scale_width _ (mul_pos (t.kind a).2 (density_pos g')), r.density_eq, c.det_eq]; ring)
  simp only [Levels.scale_width _ (s _)] at height cong
  have v := Reduction.posDiv_prime (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)) 𝔭 deep
  have x (a) (s : {s // t.frame s = a}) : t.frame s = a := s.2
  have a := solCount_le_of_below (ε := 0) t.frame ((constants L).incl t.coeff) (K := t.kernels (FarPoint.model W ⟨g', intDir α'⟩)) (K' := fun s => K' (t.frame s) s)
    fun a => by simp only [Layout.kernels, x a]; unfold FarPoint.model; exact (alike a).ge.comp (Subtype.val (p := (t.frame · = a)))
  have b := solCount_le_of_below (ε := δ) t.frame ((constants L).incl t.coeff) (K' := t.kernels (FarPoint.model W ⟨g, intDir α⟩)) (K := fun s => K (t.frame s) s)
    fun a => by simp only [Layout.kernels, x a]; unfold FarPoint.model; exact (akin a).le.comp (Subtype.val (p := (t.frame · = a)))
  have := solCount_le_of_distAt t.frame (K := fun s => K (t.frame s) s) (fun s => K' (t.frame s) s) v ((constants L).incl_mem t.coeff).1 fun s => (height ..).1
  grw [sum_le_sum fun s _ => (height (t.frame s) s).2,
    sum_le_sum fun s _ => cong (t.frame s) v d.le ((smul_smul ..).trans_le (smul_le_smul_of_nonneg_right (depth _) (𝔭.div_nonneg W _))) s] at this
  simp only [map_smul, (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)).divisorDegree_div, smul_eq_mul, mul_one, sum_const, card_univ, nsmul_eq_mul, id] at this low
  simp only [FarPoint.count, RankTest.value]; linarith
  exact v.pos.le

end Far
end Grand

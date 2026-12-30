import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.SmallHeightModel
import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.Congruence
import Gln.GaussianModel.AllRanks.Growth.LatticeShape

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois RankTwoForms.Planes Filter Topology Grand Grand.𝔸 Matrix Grand.Far Finset Maass NumberField
open Grand.Growth (Shaped shape)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n N : ℕ} [HasField n] {I : Type} [Finite I] {w ε : ℝ}

theorem image_mix {α : Type} [Fintype α] (P : Partition L α) {u : L.Map Unit Unit} (o : P.Off u.graph) {X : α → L.Sub Unit} (x : ∀ a, P.Off (X a)) :
    u.image (P.mix X) = P.mix fun a => u.image (X a) := by
  have e (Y) : u.image Y = (Y.comap .fst ⊓ u.graph).map .snd := rfl
  simp only [e]
  rw [P.mix_map _ fun a => Class.inf _ (Class.comap _ (x a)) o, P.mix_inf, P.mix_comap, P.mix_const o]

theorem exists_vectors {K : Set (Fin n → 𝔸)} (k : IsCompact K) (z : N ≠ 0) : ∃ R : ℝ, ∀ {X N' M g g'}, Shaped X g → Refines N' M g g' → ∀ f, ∃ s : Fin n → ℚ,
    ratToFinite s ∈ lattice _ (N : ℚ)⁻¹ ∧ ∀ t : Fin n → ℚ, address g' (f + M.map (↑) *ᵥ t) ∈ K → ∀ i, |(((t + s) i : ℚ) : ℝ)| ≤ R * X := by
  obtain ⟨B, h⟩ := (Growth.exists_bound_of_isCompact k).exists
  refine ⟨n * (shape n * B) + 1, fun {X _ M g g'} sh r f => ?_⟩
  obtain ⟨x, e⟩ : ∃ x, (realGL g).1 *ᵥ x = (real (address g' f)).ofLp := ⟨(realGL g)⁻¹.1 *ᵥ _, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  refine ⟨(⌊x ·⌋), ratToFinite_mem_lattice_inv_iff_exists.2 ⟨(N * ⌊x ·⌋), by simp [z]⟩, fun t m i => ?_⟩
  have cast : (fun i => ((M.map (↑) *ᵥ t : _ → ℚ) i : ℝ)) = M.map (↑) *ᵥ fun i => (t i : ℝ) := by ext; simp [mulVec, dotProduct]
  have := sh.abs_vector_le (K := B) (t := x + fun i => (t i : ℝ)) (by
    rw [mulVec_add, e, ← r.real_eq, ← mulVec_mulVec, ← cast, ← real_address, ← WithLp.ofLp_add, ← map_add, ← map_add]; exact h _ m) i
  simp only [Pi.add_apply, abs_le] at this ⊢; push_cast
  constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i), sh.one_le]

theorem house_site_le (α : Fin n → 𝓞 (Fld n)) {t : Fin n → ℚ} {R X : ℝ} (one : 1 ≤ X) (h : ∀ i, |(t i : ℝ)| ≤ R * X) :
    house (∑ i, t i * (α i : Fld n)) ^ fdeg n / X ^ n ≤ (∑ i, |R| * house (α i : Fld n)) ^ fdeg n := by
  have : house (∑ i, t i * (α i : Fld n)) ≤ (∑ i, |R| * house (α i : Fld n)) * X := by
    rw [sum_mul]
    refine (house_sum_le_sum_house ..).trans (sum_le_sum fun i _ => Pencil.house_le_iff.2 fun σ => ?_)
    grw [map_mul, norm_mul, map_ratCast, Complex.norm_ratCast, h, ← norm_embedding_le_house _ σ, mul_right_comm, ← le_abs_self]
  have z := house_nonneg (∑ i, t i * (α i : Fld n))
  grw [← pow_le_pow_right₀ one ((Nat.le_mul_of_pos_left _ (fieldRank_pos n)).trans_eq (fieldRank_mul_finrank n)), ← div_pow]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).2 this) _

theorem eventually_clusters (l : I → Cond n) (z : 0 < w) (pos : 0 < ε) {β : Fin n → 𝓞 (Fld n)} (free : Function.Injective fun t : Fin n → ℚ => ∑ i, t i * (β i : Fld n)) :
    ∀ᶠ N in divisible, ∃ H : ℝ, ∀ᶠ X in atTop, ∀ g, Shaped X g → ∀ {𝔭 q M g' α'}, Refines N M g g' → FCyclic 𝔭 q M (N • β) α' → ¬(𝔭.p : ℕ) ∣ N →
    ∀ {Q Q' : Width τ} [Q.Linear] [Q'.Linear] (F : Frame W Q) (F' : Frame W Q'), 0 < Q.scale → Q'.scale = q * Q.scale → ∃ K K' : I → L.Sub Unit,
      Akin ε K (fun i => FarPoint.frame ⟨g, intDir (N • β)⟩ F.toActs w (l i)) ∧ Alike K' (fun i => FarPoint.frame ⟨g', intDir α'⟩ F'.toActs w (l i)) ∧
      (∀ i, Bdl (K i) ∧ ht (K i) ≤ Q.scale * H) ∧
      ∀ {V θ}, PosDiv V → 0 ≤ θ → V ≤ (θ * Q.scale * Real.log 𝔭.p) • 𝔭.div W (embeddingInAlgebraicClosure₂ n) → ∀ i, distAt V (K' i) (K i) ≤ 2 * θ + ε := by
  obtain ⟨U, nhd, one⟩ := eventually_cluster (L := L) (τ := τ) l z pos
  have k : IsCompact (⋃ i, tsupport (l i).1) := isCompact_iUnion fun i => (l i).1.hasCompactSupport
  have supp {i u} (h : (l i).1 u ≠ 0) : u ∈ ⋃ i, tsupport (l i).1 := Set.mem_iUnion_of_mem i (subset_tsupport _ h)
  obtain ⟨N₀, z₀, den⟩ := (divisible_ne_zero.and (eventually_subset_lattice (k.image continuous_finite))).exists
  obtain ⟨N₁, z₁, lev⟩ := (divisible_ne_zero.and (eventually_lattice_subset
    (Continuous.tendsto' (f := 𝔸.vec (0 : Euc (Fin n))) (continuous_vec continuous_const continuous_id) 0 0 vec_zero nhd))).exists
  obtain ⟨R, sites⟩ := exists_vectors k z₀
  obtain ⟨m, mass⟩ := Finite.exists_le fun i => ε + (∫ u, max ((l i).1 u) 0) / w
  obtain ⟨B, B0, bound⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all (p := fun i B => ∀ u, (l i).1 u ≤ B) |>.2 fun i =>
    have ⟨B, h⟩ := (l i).1.continuous.bddAbove_range_of_hasCompactSupport (l i).1.hasCompactSupport
    (eventually_ge_atTop B).mono fun _ le u => (h ⟨u, rfl⟩).trans le)).exists
  obtain ⟨C, C1, small⟩ := exists_small_at (Fld n)
  filter_upwards [divisible_dvd (mul_ne_zero z₁ z₀), divisible_ne_zero] with N dvd nz
  have whole (t : Fin n → ℚ) (m : ratToFinite t ∈ lattice _ (N₀ : ℚ)⁻¹) : ∃ c : 𝓞 (Fld n), c = ∑ i, t i * ((N • β) i : Fld n) := by
    obtain ⟨t, rfl⟩ := ratToFinite_mem_lattice_inv_iff_exists.1 m
    obtain ⟨j, rfl⟩ := dvd_of_mul_left_dvd dvd
    exact ⟨∑ i, t i * j * β i, by simp; congr! 1; field_simp⟩
  replace free : Function.Injective fun t : Fin n → ℚ => ∑ i, t i * ((N • β) i : Fld n) := fun s t e => free (by simpa [mul_left_comm _ (N : Fld n), ← mul_sum, nz] using e)
  generalize N • β = α at whole free
  choose! num whole using whole
  have two {x : ℝ} (h : 0 ≤ x) : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
  have A0 : 0 ≤ (∑ i, |R| * house (α i : Fld n)) ^ fdeg n := pow_nonneg (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (house_nonneg _)) _
  have A1 := two A0
  refine ⟨C * (m * (B / w + Real.log (2 + (∑ i, |R| * house (α i : Fld n)) ^ fdeg n))), (Growth.eventually_shaped one).mono
    fun X one g sh 𝔭 q M g' α' r c co Q Q' _ _ F F' scale scale' => ?_⟩
  specialize one g sh
  replace co : ¬(𝔭.p : ℕ) ∣ N₀ := fun h => co ((h.mul_left _).trans dvd)
  obtain ⟨f, int, dot, inj, onto⟩ := c.exists_clusters co
  choose b near dot using dot
  choose s int' sites using fun a => sites sh r (f a)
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
  obtain ⟨u₀, bij₀, on, keeps, small⟩ := small F (embeddingInAlgebraicClosure₂ n) 𝔭 (one_le_pow₀ (n := n) sh.one_le)
  let y (a : Fin q) (t) : Qbar := FarPoint.site ⟨g, intDir α⟩ t + FarPoint.site ⟨g, intDir α⟩ (s a)
  let φ (i a t) := (l i).1 (address g' (f a + M.map (↑) *ᵥ t)) / (w * density g)
  have o (a i) : P.Off (F.model ((l i).2 / w) S (y a) (φ i a)) := off.off_compl F.on_model
  refine ⟨fun i => u₀.image (P.mix fun a => F.model ((l i).2 / w) S (y a) (φ i a)), _,
    (Alike.image bij₀ _).trans_akin ⟨.mix_left P o fun a => ((one a).2 _ _ _).le, .mix_right P o fun a => ((one a).2 _ _ _).ge⟩,
    (Alike.image bij₀ _).trans (.image bij _), fun i => ?_, fun {V θ} v t d i => (keeps v d _ _).trans ?_⟩
  · have mem (a) {t} (m : t ∈ S) := whole (t + s a) (by rw [map_add]; exact add_mem (s₀ t m) (int' a))
    have low (a) := small ((l i).2 / w) S (num <| · + s a) (fun t => max (φ i a t) 0)
      (fun t m t' m' e => add_right_cancel (free ((mem a m).symm.trans ((congrArg _ e).trans (mem a m'))))) fun _ _ => le_max_right ..
    have eq (a) : F.model ((l i).2 / w) S (fun t => embeddingInAlgebraicClosure₂ n (num (t + s a))) (fun t => max (φ i a t) 0) = F.model ((l i).2 / w) S (y a) (φ i a) :=
      (F.model_max ..).trans (F.model_congr (fun t m => by rw [mem a m, ← site_intDir g, FarPoint.site_add]) fun _ _ => rfl)
    simp only [eq] at low ⊢
    rw [image_mix P (off.off_compl on) (o · i)]
    refine ⟨neutral.bdl_mixture (low · |>.1), (neutral.ht_mix (low · |>.1) fun _ => off.off_compl (Class.relImage _ on F.on_model)).trans_le (P.mean_le fun a _ => (low a).2.trans ?_)⟩
    grw [mul_left_comm, ← mul_assoc C, ← mass i, ← sub_le_iff_le_add.1 (le_of_abs_le ((one a).1 i)), sum_mul]; gcongr _ * ∑ t ∈ S, ?_ with t m
    by_cases e : (l i).1 (address g' (f a + M.map (↑) *ᵥ t)) = 0
    · simp only [φ, e]; simp
    have ⟨_, _, _⟩ := And.intro sh.pos (And.intro (density_pos g) (house_nonneg (num (t + s a) : Fld n)))
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (Real.log_le_log (by positivity) (add_le_add le_rfl ?_))) le_sup_right
    · grw [max_le (c := B / (w * density g)) (by unfold φ; grw [bound]) (by positivity), sh.le_density]; exact le_of_eq (by field_simp)
    · rw [mem a m]; exact house_site_le α sh.one_le (sites a t (supp e))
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

end FormsAsCovers.Cover.ClassField

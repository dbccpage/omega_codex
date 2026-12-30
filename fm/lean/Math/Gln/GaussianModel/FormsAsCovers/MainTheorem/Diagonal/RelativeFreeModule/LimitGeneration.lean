import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Spans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.RegularRows

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Seeds

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Model
open AddSubmonoid (subset_closure closure_induction)
open scoped Pointwise

variable {P ι κ : Type} [Divisors P] {d : ℕ} {X : Model P d} {D R W : P → ℝ} {ε δ : ℝ} {n : ℕ}

local notation "𝔽" => X.self.Fn

variable (X n) in
def monomial : AddChar (X.E n) 𝔽 := X.self.embed.toRingHom.toMonoidHom.compAddChar (X.chart n).x

theorem monomial_apply (φ) : monomial X n φ = X.self.embed ((X.chart n).x φ) := rfl

theorem smul_monomial (φ) (γ : 𝔖) : γ • monomial X n φ = monomial X n φ := (map_smul X.self.embed γ _).symm.trans (congrArg _ ((X.chart n).smul_x γ φ))

theorem commute_monomial (s : 𝔽) (φ) : Commute s (monomial X n φ) := (Apart.of_fixed (smul_monomial φ)).commute.symm

theorem monomial_mem {φ} (h : ∀ p, X.val n p φ ≤ D p) : monomial X n φ ∈ X.self.secs D :=
  ⟨_, X.self.sec_le h (Over.mem_of_chart (Q := fun G => G φ) (by fun_prop) ((X.self.variety n).unit_mem fun _ => le_rfl)), rfl⟩

theorem exists_splits {Q} (q : IsPolytope Q) : ∃ Φ : Set (X.E n), Φ.Finite ∧ (∀ φ ∈ Φ, ∀ G : Val _, G φ ≤ Q G) ∧
    Spans (exact X) 1 (monomial X n '' Φ) ((d : ℝ) • Q ∘ X.val n + Q ∘ X.val n) ((d : ℝ) • Q ∘ X.val n) := by
  obtain ⟨Φ, t, y, p, -, le, eq⟩ := Near.exists_const_params (X.self.variety n) q
  obtain ⟨x, chart, e⟩ := Near.exists_isChart_same_coordinates q p
  refine ⟨Φ, toFinite _, le, ?_⟩
  rintro R c _ ⟨s, mem, rfl⟩
  obtain ⟨b, m, rfl⟩ := Near.exists_sum_chart chart c (s := s) (by rwa [succ_nsmul, add_comm, ← Nat.cast_smul_eq_nsmul ℝ])
  have coord (i) : X.self.fn (x i) = ∑ φ ∈ Φ, X.self.fn (X.self.const fun _ => (t i φ).1) * monomial X n φ := by
    rw [e, eq, ← Finset.sum_fn Φ fun φ _ => emb _ _ (t i φ).1 * (X.self.variety n).unit φ, map_sum]
    exact Finset.sum_congr rfl fun φ _ => map_mul X.self.fn (X.self.const fun _ => (t i φ).1) fun _ => (X.self.variety n).unit φ
  change 1 * X.self.fn _ ∈ _
  simp only [one_mul, map_sum, map_mul, coord, Finset.sum_mul, (commute_monomial _ _).eq, mul_assoc]
  exact sum_mem fun i _ => sum_mem fun φ k => subset_closure (mul_mem_mul ⟨φ, k, rfl⟩ (by
    simpa only [zero_add, add_comm R, Nat.cast_smul_eq_nsmul] using! Over.mul_mem_sections_add (Y := X.self) ⟨_, Free.const_mem X.self _, rfl⟩ ⟨_, m i, rfl⟩))

theorem eventually_tiny (c : IsConvex D) (e : ℕ) (z : 0 < δ) : ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ p, |e / (k + e) * D p| ≤ δ * X.weak p := by
  obtain ⟨M, M0, le⟩ := X.exists_le_weak c
  refine (eventually_gt_atTop 0).and (((((tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).comp (tendsto_add_atTop_nat e)).mul_const M).eventually_le_const
    (u := δ) (by simpa)).mono fun k small p => ?_)
  have := X.weak_pos p
  grw [← small, abs_mul, le, abs_of_nonneg (by positivity)]; simp [mul_assoc]

theorem eventually_shrunk {Q} (q : X.Near D Q) (e : ℕ) (z : 0 < δ) : ∀ᶠ n in late, ∀ᶠ k : ℕ in atTop, ∀ p, |k / (k + e) * Q n (X.val n p) - D p| ≤ δ * X.weak p :=
  (q.3 _ (half_pos z)).mono fun n close => (eventually_tiny (X := X) (X.isConvex (q.2 n)) e (half_pos z)).mono fun k ⟨k0, tiny⟩ p => by
    grw [show (k / (k + e) : ℝ) = 1 - e / (k + e) by field_simp; ring, one_sub_mul, sub_right_comm, abs_sub]; exact (add_le_add (close p) (tiny p)).trans (by linarith)

theorem eventually_monomials {Q} (q : X.Near D Q) (p : 0 < ε) : ∀ᶠ n in late, ∀ᶠ k : ℕ in atTop, ∃ Φ : Set (X.E n), Φ.Finite ∧ (∀ φ ∈ Φ, ∀ G : Val _, G φ ≤ k / (k + d) * Q n G) ∧
    ∃ g ∈ X.self.secs (ε • X.first), IsUnit g ∧ Spans (exact X) g (monomial X n '' Φ) D (ε • X.first) := by
  have big := X.isBig_first.smul (half_pos p)
  obtain ⟨⟨θ, θ0, first⟩, η, η0, last⟩ := And.intro (X.self.eventually_lowers q.1 big) (X.self.eventually_lowers convex_zero big)
  filter_upwards [q.3 θ θ0] with n near
  have cv := X.isConvex (q.2 n)
  filter_upwards [eventually_tiny (X := X) cv d η0] with k ⟨k0, tiny⟩
  obtain ⟨Φ, f, below, spans⟩ := exists_splits (X := X) ((q.2 n).ratCast_smul (q := (k + d)⁻¹) (by positivity))
  obtain ⟨U, eU⟩ : ∃ U, U = (k + d : ℝ)⁻¹ • Q n ∘ X.val n := ⟨_, rfl⟩
  rw [show ((((k + d)⁻¹ : ℚ) : ℝ) • Q n) ∘ X.val n = U by rw [eU]; push_cast; rfl] at spans
  have cU : IsConvex U := eU ▸ Divisors.smul_mem (by positivity) cv
  have sum : (d : ℝ) • U + (k : ℝ) • U = Q n ∘ X.val n := by rw [eU, ← add_smul, add_comm, smul_inv_smul₀ (by positivity)]
  obtain ⟨g, a, u, first⟩ := (first q.1 cv (fun p => by simpa using (mul_pos θ0 (X.weak_pos p)).le) near 1 one_pos).spans
  obtain ⟨h, b, v, last⟩ := (last (Divisors.smul_mem d.cast_nonneg cU) convex_zero (fun p => (congrArg _ (by simp [eU, div_eq_mul_inv, mul_assoc])).trans_le (tiny p))
    (fun p => by simpa using (mul_pos η0 (X.weak_pos p)).le) 1 one_pos).spans
  simp only [one_smul, zero_add] at a b first last
  refine ⟨k • Φ, ?_, fun φ m G => ?_, h * g, by simpa only [← add_smul, add_halves] using Over.mul_mem_sections_add b a, v.mul u, ?_⟩
  · exact k.rec (by simp) fun _ ih => by rw [succ_nsmul]; exact Finite.add ih f
  · obtain ⟨ψ, rfl⟩ := mem_nsmul.1 m
    simpa [List.sum_ofFn, div_eq_mul_inv, mul_assoc] using Finset.sum_le_sum (s := .univ) fun i _ => below _ (ψ i).2 G
  have pow (k : ℕ) : (monomial X n '' Φ) ^ k ⊆ monomial X n '' (k • Φ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, succ_nsmul]; exact (mul_subset_mul_right ih).trans (image_image2_distrib (monomial X n).map_add_eq_mul).ge
  have := (first.trans ((sum ▸ spans.pow cU k).add big.1) fun _ _ => .one_left _).mono ((one_mul _).trans_le (pow k))
  simpa only [one_mul, mul_one, ← add_smul, add_halves] using this.trans (last.add big.1) (forall_mem_image.2 fun _ _ => commute_monomial ..)

theorem exists_monomials (c : IsConvex D) (p : 0 < ε) (z : 0 < δ) : ∃ (n : ℕ) (Φ : Set (X.E n)) (Q : P → ℝ), Φ.Finite ∧ IsConvex Q ∧ (∀ p, |Q p - D p| ≤ δ * X.weak p) ∧
    (∀ φ ∈ Φ, ∀ p, X.val n p φ ≤ Q p) ∧ ∃ g ∈ X.self.secs (ε • X.first), IsUnit g ∧ Spans (exact X) g (monomial X n '' Φ) D (ε • X.first) := by
  obtain ⟨Q, q⟩ := X.exists_near c
  obtain ⟨n, a, b⟩ := ((eventually_shrunk q d z).and (eventually_monomials q p)).exists
  obtain ⟨k, near, Φ, f, below, h⟩ := (a.and b).exists
  exact ⟨n, Φ, (k / (k + d) : ℝ) • Q n ∘ X.val n, f, Divisors.smul_mem (by positivity) (X.isConvex (q.2 n)), near, fun φ m _ => below φ m _, h⟩

variable [Fintype ι]

theorem exists_term [Fintype κ] {a h e g w : 𝔽} {x : ι → 𝔽} {ψ : κ → 𝔽} {c : κ → ι → 𝔽} {N : Set 𝔽} (p : 0 < ε) (near : X.self.IsNearly ε D a)
    (spans : Spans (exact X) g (range ψ) D (ε • X.first)) (mg : g ∈ X.self.secs (ε • X.first)) (unit : IsUnit g) (comm : Commute a (e * g)) (large : 1 - ε ≤ ‖e‖)
    (narrow : X.self.IsCleared ε (ε • X.first) (ε • X.first + ε • X.first) {e}) (cleared : X.self.IsCleared ε (ε • X.first) (W + ε • X.first + ε • X.first) N)
    (mem : ∀ k j, c k j ∈ N) (small : ‖w‖ ≤ ε) (rel : ∀ k, w ∣ h * (e * ψ k) - ∑ j, x j * c k j) : ∃ (t r : 𝔽) (b : ι → 𝔽), X.self.IsNearly (4 * ε) 0 t ∧
      (∀ j, X.self.IsNearly (4 * ε) W (b j)) ∧ ‖t * r - 1‖ ≤ 4 * ε ∧ ‖h * a - ∑ j, x j * (b j * r)‖ ≤ 4 * ε := by
  obtain ⟨τ, i, β, j, big, near⟩ := near
  obtain ⟨s, m, eq⟩ := mem_products.1 (spans (convex_first X p.le) (X.self.fn β) ⟨β, j, rfl⟩)
  obtain ⟨k, l, u, o⟩ := exists_isUnit_add X.self.C (e * (g * X.self.fn τ))
  have inv : ‖e * (g * X.self.fn τ) * u⁻¹.1 - 1‖ ≤ 2 * ε := by
    grw [← u.mul_inv, ← sub_mul, rank_mul_le_left, o, sub_add_cancel_left, norm_neg, OpHom.rank_map]
    linarith [rank_sylvester e (g * X.self.fn τ), rank_unit_mul unit (X.self.fn τ)]
  have le : ε • X.first ≤ (4 * ε) • X.first := first_mono X (by linarith)
  refine ⟨_, u⁻¹.1, fun j => ∑ k, c k j * s k,
    (narrow.products _).isNearly (subset_closure (mul_mem_mul rfl (Over.mul_mem_sections_add mg ⟨τ, i, rfl⟩))) (by linarith) le (le_of_eq (by module)),
    fun j => (cleared.products _).isNearly (sum_mem fun k _ => subset_closure (mul_mem_mul (mem k j) (m k))) (by linarith) le (le_of_eq (by module)), inv.trans (by linarith), ?_⟩
  have : w ∣ h * (e * (g * X.self.fn β)) - ∑ j, x j * ∑ k, c k j * s k := by
    simp only [← eq, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun k _ => by simpa only [sub_mul, Finset.sum_mul, mul_assoc] using (rel k).mul_right (s k)
  simp only [← mul_assoc (x _) _ u⁻¹.1, ← Finset.sum_mul]
  generalize ∑ j, x j * ∑ k, c k j * s k = y at this
  rw [show h * a - y * u⁻¹.1 = (h * (e * g) * (a * X.self.fn τ - X.self.fn β) + (h * (e * (g * X.self.fn β)) - y)) * u⁻¹.1 - h * a * (e * (g * X.self.fn τ) * u⁻¹.1 - 1) by
    linear_combination (norm := noncomm_ring) h * comm.eq * (X.self.fn τ * u⁻¹.1)]
  grw [norm_sub_le, rank_mul_le_right (h * a), inv, rank_mul_le_left, norm_add_le, rank_mul_le_right, near, norm_le_of_dvd this, small]; linarith

theorem eventually_term (c : IsConvex D) (w : IsConvex W) {h a : ℕ × ℕ → X.F} {x : ι → ℕ × ℕ → X.F} (spans : Spans (exact X) (mk₂ h) (range (mk₂ <| x ·)) D W)
    (mem : mk₂ a ∈ secs X D) (p : 0 < ε) : ∀ᶠ i in iteratedPairUltrafilter, ∃ (t r : 𝔽) (b : ι → 𝔽), X.self.IsNearly (4 * ε) 0 t ∧ (∀ j, X.self.IsNearly (4 * ε) W (b j)) ∧
      ‖t * r - 1‖ ≤ 4 * ε ∧ ‖X.self.embed (h i) * X.self.embed (a i) - ∑ j, X.self.embed (x j i) * (b j * r)‖ ≤ 4 * ε := by
  have big := X.isBig_first.smul p
  obtain ⟨δ, z, lower⟩ := X.self.eventually_lowers c big
  obtain ⟨n, Φ, Q, f, cv, near, below, g, mg, ug, gen⟩ := exists_monomials (X := X) c p z
  have := f.fintype
  obtain ⟨e, me, ue, lower⟩ := (lower cv c near (fun p => by simpa using (mul_pos z (X.weak_pos p)).le) 1 one_pos).spans
  obtain ⟨⟨e, rfl⟩, T, count, lies⟩ := And.intro (mk₂_surjective e) (exists_lies a)
  obtain ⟨γ, off⟩ := exists_copy_off (e, g) count
  simp only [one_smul] at me lower
  have this (φ : Φ) : ∃ b : ι → ℕ × ℕ → X.F, (∀ j, mk₂ (b j) ∈ secs X (W + ε • X.first)) ∧ mk₂ (h * ((γ • e ·) * fun _ => (X.chart n).x φ) - ∑ j, x j * b j) = 0 := by
    obtain ⟨b, m, eq⟩ := mem_products.1 (spans big.1 _ (add_zero (D + _) ▸ Spans.one_iff.1 (lower.copy (fun γ _ _ => Over.smul_mem_sections_of_mem γ) (by simp) γ) convex_zero _
      (monomial_mem (φ := φ.1) (by simpa using below φ φ.2))))
    obtain ⟨b, rfl⟩ := mk₂_surjective.comp_left b
    refine ⟨b, fun j => mem_secs_of_mem_self_secs (Divisors.add_mem w big.1) (m j), ?_⟩
    simp only [map_sub, map_sum, map_mul, ← smul_mk₂]; exact sub_eq_zero.2 eq.symm
  choose b mb rel using this
  filter_upwards [(Over.hasBasis_nearby D).tendsto_right_iff.1 ((mk_mem_secs' c).1 mem) ε p,
    (tendsto_mk₂ e).eventually_const_le ((sub_lt_self 1 p).trans_eq (isUnit_iff_rank.1 ue).symm), tendsto_systems.1 ((mk_mem_secs_iff_tendsto big.1).1 (mem_secs_of_mem_self_secs big.1 me)) ε p,
    tendsto_systems.1 (tendsto_terms (Divisors.add_mem w big.1) (finite_range b.uncurry) (forall_mem_range.2 fun k => mb k.1 k.2)) ε p,
    (tendsto_finsetSum .univ fun φ _ => tendsto_mk₂ (h * ((γ • e ·) * fun _ => (X.chart n).x φ.1) - ∑ j, x j * b φ j)).eventually_le_const (u := ε)
      (by simpa only [rel, norm_zero, Finset.sum_const_zero])] with i near large narrow cleared small
  obtain ⟨y, dvd, l⟩ := exists_dvd_all .univ fun φ : Φ => (h * ((γ • e ·) * fun _ => (X.chart n).x φ.1) - ∑ j, x j * b φ j : ℕ × ℕ → X.F) i
  refine exists_term (e := X.self.embed (γ • e i)) (w := X.self.embed y) (c := fun φ j => X.self.embed (b φ j i)) p near
    ((gen.copy (fun γ _ _ => Over.smul_mem_sections_of_mem γ) (forall_mem_image.2 fun φ _ => smul_monomial φ) γ).mono (image_eq_range ..).le) (Over.smul_mem_sections_of_mem γ mg)
    (ug.map (MulSemiringAction.toRingHom 𝔖 𝔽 γ)) (commute_of_lies (X.self.embed.lies_iff.2 (lies.apply i))
      ((lying 𝔽 _).mul_mem (X.self.embed.lies_iff.2 ((lies_prod.1 off).1.apply i)) (lies_prod.1 off).2)) (by rwa [OpHom.rank_map, rank_smul])
    (by simpa only [image_singleton] using (narrow.copy γ).2) cleared.2 (fun φ j => ⟨_, ⟨_, ⟨(φ, j), rfl⟩, rfl⟩, rfl⟩) ((OpHom.rank_map ..).trans_le (l.trans small)) fun φ => ?_
  simpa only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, map_sub, map_sum, map_mul] using! map_dvd X.self.embed (dvd φ (Finset.mem_univ φ))

theorem Spans.widen {h : 𝔽} {Z : Set 𝔽} (spans : Spans (exact X) h Z D W) (f : Z.Finite) (c : IsConvex D) (w : IsConvex W) : Spans (secs X) h Z D W := fun R r a mem => by
  have := f.fintype
  obtain ⟨⟨h, rfl⟩, ⟨a, rfl⟩, x, e⟩ := And.intro (mk₂_surjective h) (And.intro (mk₂_surjective a) (mk₂_surjective.comp_left (Subtype.val : Z → 𝔽)))
  replace e : Z = range (mk₂ <| x ·) := Subtype.range_coe.symm.trans (congrArg range e.symm)
  replace w := Divisors.add_mem w r
  obtain ⟨b, lim⟩ := @Free.exists_tendsto (ℕ × ℕ) ℝ (fun i => {p : ℝ × (Z → X.F) // p.1 < 1 → (∀ j, X.self.IsNearly p.1 (W + R) (X.self.embed (p.2 j))) ∧
      ‖h i * a i - ∑ j, x j i * p.2 j‖ ≤ p.1}) (fun _ => ⟨(1, 0), by simp⟩) iteratedPairUltrafilter _ (𝓝 0) _ (fun _ p => p.1.1) fun _ m => by
    obtain ⟨θ, θ0, m⟩ := Eventually.exists_gt m
    obtain ⟨δ, z, divide⟩ := exists_divide w (eventually_terms (X := X) w ((Over.hasBasis_nearby _).mem_of_mem θ0))
    obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (lt_min z θ0) 4
    rw [lt_min_iff] at small
    filter_upwards [eventually_term (Divisors.add_mem c r) w ((spans.add r).mono e.le) mem p] with i ⟨t, s, b, narrow, near, inv, le⟩
    choose y k using fun j => mk₂_surjective (b j * s)
    obtain ⟨q, u, v⟩ := ((eventually_all.2 fun j => divide (narrow.mono small.1.le le_rfl) ((near j).mono small.1.le le_rfl) (inv.trans small.1.le) _ (k j)).and
      ((tendsto_mk₂ ((fun _ => h i) * (fun _ => a i) - ∑ j, (fun _ => x j i) * y j)).eventually_le_const (u := θ)
        (by simp only [map_sub, map_sum, map_mul, k]; exact le.trans_lt small.2))).exists
    exact ⟨⟨(θ, (y · q)), fun _ => ⟨u, by simpa using v⟩⟩, m⟩
  have good := (lim.eventually_lt_const one_pos).mono (b · |>.2)
  refine AddSubmonoid.closure_mono (mul_subset_mul_right e.ge) (mem_products.2 ⟨fun j => mk₂ (b · |>.1.2 j), fun j => (mk_mem_secs' w).2
    ((Over.hasBasis_nearby _).tendsto_right_iff.2 fun _ p => (good.and (lim.eventually_le_const p)).mono fun _ h => (h.1.1 j).mono h.2 le_rfl), .symm ?_⟩)
  simp only [← map_mul, ← map_sum]
  exact mk₂_eq_iff.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (good.mono fun _ h => by simpa using h.2) lim)

theorem _root_.FormsAsCovers.Summit.Model.Over.Lowers.widen {U} (h : X.self.Lowers D W U) (c : IsConvex D) (w : IsConvex W) (u : IsConvex U) :
    ∃ g ∈ secs X U, IsUnit g ∧ Spans (secs X) g 1 D (W + U) :=
  let ⟨g, m, v, h⟩ := h.spans; ⟨g, mem_secs_of_mem_self_secs u m, v, h.widen finite_one c (Divisors.add_mem w u)⟩

end FormsAsCovers.Summit.Diagonal.Seeds

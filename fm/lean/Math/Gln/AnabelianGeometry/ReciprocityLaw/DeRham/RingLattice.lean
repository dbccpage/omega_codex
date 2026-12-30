import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {B : Type} [CommRing B] [IsDomain B] [Algebra ℚ_[p] B]

structure IsLattice (gal : LocalGroup p →* (B ≃ₐ[ℚ_[p]] B)) (θ : B →ₐ[ℚ_[p]] ℂ_[p]) (t : B)
    (A : Subring B) : Prop where
  t_ne_zero : t ≠ 0
  θ_gal : ∀ g b, θ (gal g b) = act g (θ b)
  θ_eq_zero : ∀ b, θ b = 0 ↔ t ∣ b
  gal_t : ∀ g, gal g t = cyclotomic g • t
  algebraMap_mem : ∀ c : ℤ_[p], algebraMap ℚ_[p] B c ∈ A
  gal_mem : ∀ g, ∀ a ∈ A, gal g a ∈ A
  norm_θ_le : ∀ a ∈ A, ‖θ a‖ ≤ 1
  exists_θ_eq : ∀ z : ℂ_[p], ‖z‖ ≤ 1 → ∃ a ∈ A, θ a = z
  generator : ∃ ξ ∈ A, Associated ξ t ∧ ∀ a ∈ A, θ a = 0 → ∃ a' ∈ A, a = ξ * a'

namespace IsLattice

variable {gal : LocalGroup p →* (B ≃ₐ[ℚ_[p]] B)} {θ : B →ₐ[ℚ_[p]] ℂ_[p]} {t ξ b b' : B}
  {A : Subring B} {n : ℕ} {c d : ℚ_[p]}

def InBall (t : B) (A : Subring B) (n : ℕ) (c : ℚ_[p]) (b : B) : Prop :=
  ∃ a ∈ A, t ^ n ∣ b - c • a

variable (p) in
def gauge (t : B) (A : Subring B) (n : ℕ) (b : B) : ℝ :=
  ⨅ c : {c : ℚ_[p] // InBall t A n c b}, ‖c.1‖

section
omit [IsDomain B]

theorem inBall_smul {a : B} (ha : a ∈ A) : InBall t A n c (c • a) := ⟨a, ha, by simp⟩

theorem inBall_of_dvd (hb : t ^ n ∣ b) : InBall t A n c b := ⟨0, A.zero_mem, by simpa⟩

theorem InBall.add : InBall t A n c b → InBall t A n c b' → InBall t A n c (b + b') := by
  rintro ⟨a, ha, e⟩ ⟨a', ha', e'⟩
  exact ⟨a + a', A.add_mem ha ha', by rw [smul_add, add_sub_add_comm]; exact e.add e'⟩

theorem InBall.mul : InBall t A n c b → InBall t A n d b' → InBall t A n (c * d) (b * b') := by
  rintro ⟨a, ha, e⟩ ⟨a', ha', e'⟩
  exact ⟨a * a', A.mul_mem ha ha', by rw [← smul_mul_smul_comm]; exact dvd_mul_sub_mul e e'⟩

theorem InBall.shift (hb : InBall t A n c b) {m : ℕ} (hξ : ξ ∈ A) (ht : t ^ m ∣ ξ) :
    InBall t A (n + m) c (ξ * b) := by
  obtain ⟨a, ha, e⟩ := hb
  refine ⟨ξ * a, A.mul_mem hξ ha, ?_⟩
  rw [← mul_smul_comm, ← mul_sub, add_comm, pow_add]
  exact mul_dvd_mul ht e

theorem gauge_nonneg : 0 ≤ gauge p t A n b := Real.iInf_nonneg fun _ => norm_nonneg _

theorem InBall.gauge_le (hb : InBall t A n c b) : gauge p t A n b ≤ ‖c‖ :=
  ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ ⟨c, hb⟩ le_rfl

theorem gauge_of_dvd (hb : t ^ n ∣ b) : gauge p t A n b = 0 :=
  le_antisymm ((inBall_of_dvd (c := 0) hb).gauge_le.trans_eq norm_zero) gauge_nonneg

variable (h : IsLattice gal θ t A)
include h

theorem inBall_mono (hb : InBall t A n c b) (hd : ‖c‖ ≤ ‖d‖) : InBall t A n d b := by
  obtain ⟨a, ha, e⟩ := hb
  refine ⟨(c / d) • a, ?_, ?_⟩
  · rw [Algebra.smul_def]
    exact A.mul_mem (h.algebraMap_mem
      ⟨c / d, by rw [norm_div]; exact div_le_one_of_le₀ hd (norm_nonneg _)⟩) ha
  · rwa [smul_smul, mul_div_cancel_of_imp' fun h0 => by simpa [h0] using hd]

theorem inBall_add (hb : InBall t A n c b) (hb' : InBall t A n d b') :
    ∃ e : ℚ_[p], InBall t A n e (b + b') ∧ ‖e‖ ≤ ‖c‖ + ‖d‖ := by
  rcases le_total ‖c‖ ‖d‖ with H | H
  · exact ⟨d, (h.inBall_mono hb H).add hb', by simp⟩
  · exact ⟨c, hb.add (h.inBall_mono hb' H), by simp⟩

theorem dvd_sub (e : θ b = θ b') : t ∣ b - b' :=
  (h.θ_eq_zero _).1 (by rw [map_sub, e, sub_self])

theorem exists_smul_lift (z : ℂ_[p]) : ∃ c : ℚ_[p], ‖c‖ ≤ p * ‖z‖ ∧ ∃ a ∈ A, θ (c • a) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, by simp, 0, A.zero_mem, by simp⟩
  have hp : 1 < ‖(p : ℚ_[p])⁻¹‖ := by simpa using (Fact.out : p.Prime).one_lt
  obtain ⟨d, hd, h₁, -, h₂⟩ := rescale_to_shell hp one_pos hz
  obtain ⟨a, ha, e⟩ := h.exists_θ_eq _ h₁.le
  exact ⟨d⁻¹, by simpa using h₂, a, ha, by rw [map_smul, e, inv_smul_smul₀ hd]⟩

theorem exists_inBall (n : ℕ) (b : B) : ∃ c : ℚ_[p], InBall t A n c b := by
  induction n generalizing b with
  | zero => exact ⟨0, inBall_of_dvd (by simp)⟩
  | succ n ih =>
    obtain ⟨ξ, hξ, ht, -⟩ := h.generator
    obtain ⟨c, -, a, ha, e⟩ := h.exists_smul_lift (θ b)
    obtain ⟨b', hb'⟩ := ht.dvd.trans (h.dvd_sub e.symm)
    obtain ⟨d, hd⟩ := ih b'
    rw [sub_eq_iff_eq_add.1 hb']
    exact (h.inBall_add (hd.shift hξ (by simpa using ht.symm.dvd)) (inBall_smul ha)).imp
      fun _ => And.left

theorem le_mul_gauge {r K : ℝ} (hK : 0 ≤ K) (H : ∀ c : ℚ_[p], InBall t A n c b → r ≤ K * ‖c‖) :
    r ≤ K * gauge p t A n b := by
  have := nonempty_subtype.2 (h.exists_inBall n b)
  rw [gauge, Real.mul_iInf_of_nonneg hK]
  exact le_ciInf fun c => H c c.2

theorem le_gauge {r : ℝ} (H : ∀ c : ℚ_[p], InBall t A n c b → r ≤ ‖c‖) : r ≤ gauge p t A n b := by
  simpa using h.le_mul_gauge zero_le_one (r := r) (n := n) (b := b) (by simpa using H)

def seminorm (n : ℕ) : Seminorm ℚ_[p] B :=
  .ofSMulLE (gauge p t A n) (gauge_of_dvd (dvd_zero _))
    (fun _ _ => sub_le_iff_le_add.1 <| h.le_gauge fun _ hc => sub_le_comm.1 <|
      h.le_gauge fun _ hd => by
        obtain ⟨e, he, H⟩ := h.inBall_add hc hd
        linarith [he.gauge_le])
    fun d _ => h.le_mul_gauge (norm_nonneg _) fun _ hc => by
      simpa using ((inBall_smul (c := d) A.one_mem).mul hc).gauge_le

theorem seminorm_gal (n : ℕ) (g : LocalGroup p) (b : B) :
    h.seminorm n (gal g b) = h.seminorm n b := by
  have key (g b) : h.seminorm n (gal g b) ≤ h.seminorm n b := by
    refine h.le_gauge fun c ⟨a, ha, e⟩ => InBall.gauge_le ⟨_, h.gal_mem g a ha, ?_⟩
    have : t ∣ gal g t := by rw [h.gal_t, Algebra.smul_def]; exact dvd_mul_left _ _
    exact (pow_dvd_pow_of_dvd this n).trans (by simpa using map_dvd (gal g) e)
  exact (key g b).antisymm (by simpa using key g⁻¹ (gal g b))

theorem norm_θ_le_of_inBall (hb : InBall t A (n + 1) c b) : ‖θ b‖ ≤ ‖c‖ := by
  obtain ⟨a, ha, e⟩ := hb
  have := (h.θ_eq_zero _).2 ((dvd_pow_self t n.succ_ne_zero).trans e)
  rw [map_sub, sub_eq_zero] at this
  rw [this, map_smul, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (h.norm_θ_le a ha)

theorem seminorm_pow_mul_le (n m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b, h.seminorm (n + m) (t ^ m * b) ≤ K * h.seminorm n b := by
  obtain ⟨ξ, hξ, ht, -⟩ := h.generator
  obtain ⟨u, hu⟩ := pow_dvd_pow_of_dvd ht.dvd m
  obtain ⟨d, hd⟩ := h.exists_inBall n u
  refine ⟨‖d‖, norm_nonneg _, fun b => h.le_mul_gauge (norm_nonneg _) fun c hc => ?_⟩
  rw [hu, mul_assoc, ← norm_mul]
  exact ((hd.mul hc).shift (A.pow_mem hξ m) (pow_dvd_pow_of_dvd ht.symm.dvd m)).gauge_le

theorem seminorm_one_le (b : B) : h.seminorm 1 b ≤ p * ‖θ b‖ := by
  obtain ⟨c, hc, a, ha, e⟩ := h.exists_smul_lift (θ b)
  exact (InBall.gauge_le ⟨a, ha, by simpa using h.dvd_sub e.symm⟩).trans hc

theorem inBall_pow_sub_pow {x y : B} (hx : x ∈ A) (hy : y ∈ A) (H : ‖θ x - θ y‖ ≤ ‖(p : ℂ_[p])‖)
    (k n : ℕ) : InBall t A n ((p : ℚ_[p]) ^ k) (x ^ p ^ (k + n) - y ^ p ^ (k + n)) := by
  lift x to A using hx
  lift y to A using hy
  obtain ⟨a, ha, e⟩ := h.exists_θ_eq ((θ x - θ y) / p)
    (by rw [norm_div]; exact div_le_one_of_le₀ H (norm_nonneg _))
  lift a to A using ha
  have ht : t ∣ (x - y - p * a : A) := by
    push_cast
    refine h.dvd_sub ?_
    rw [map_sub, map_mul, map_natCast, e, mul_div_cancel₀ _ (NeZero.ne _)]
  have hxy : x ≡ y [SMOD Ideal.span {(p : A)} ⊔ Ideal.span {x - y - p * a}] :=
    SModEq.sub_mem.2 (Ideal.mem_span_singleton_sup.2
      ⟨a, _, Ideal.mem_span_singleton_self _, by ring⟩)
  have := Ideal.sup_pow_add_le_pow_sup_pow <| Ideal.pow_le_pow_right (k + n).le_succ <|
    SModEq.sub_mem.1 (hxy.pow_pow_add_one (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) _)
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton_sup, Ideal.mem_span_singleton] at this
  obtain ⟨u, _, ⟨v, rfl⟩, huv⟩ := this
  refine ⟨u, u.2, (pow_dvd_pow_of_dvd ht n).trans ⟨v, ?_⟩⟩
  have := congrArg Subtype.val huv
  rw [Algebra.smul_def, map_pow, map_natCast]
  push_cast at this ⊢
  linear_combination -this

theorem exists_lift_almost_fixed (n : ℕ) (z : ℂ_[p]) {ε : ℝ} (hε : 0 < ε) :
    ∃ b, θ b = z ∧ ∀ᶠ g in 𝓝 1, h.seminorm n (gal g b - b) < ε := by
  obtain ⟨c, -, a, ha, rfl⟩ := h.exists_smul_lift z
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (Padic.norm_p_lt_one (p := p))).norm.const_mul ‖c‖).eventually_lt_const (u := ε)
      (by simpa using hε)).exists
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (θ a) (NeZero.pos (p ^ (k + n)))
  obtain ⟨x, hx, rfl⟩ := h.exists_θ_eq w ((pow_le_one_iff_of_nonneg (norm_nonneg _)
    (NeZero.ne (p ^ (k + n)))).1 (by rw [← norm_pow, hw]; exact h.norm_θ_le a ha))
  refine ⟨c • x ^ p ^ (k + n), by rw [map_smul, map_smul, map_pow, hw], ?_⟩
  have := (continuous_act_prod.comp (Continuous.prodMk_left (θ x))).tendsto 1
  filter_upwards [Metric.tendsto_nhds.1 this _ (norm_pos_iff.2 (NeZero.ne (p : ℂ_[p])))] with g hg
  rw [map_smul, map_pow, ← smul_sub, map_smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_lt hk
  exact (h.inBall_pow_sub_pow (h.gal_mem g x hx) hx
    (by simpa [h.θ_gal, dist_eq_norm] using hg.le) k n).gauge_le

theorem tendsto_seminorm (n : ℕ) (b : B) :
    Tendsto (fun g => h.seminorm n (gal g b - b)) (𝓝 1) (𝓝 0) := by
  induction n generalizing b with
  | zero => exact tendsto_const_nhds.congr fun g => (gauge_of_dvd (by simp)).symm
  | succ n ih =>
    obtain ⟨K, hK, H⟩ := h.seminorm_pow_mul_le n 1
    have key (y : B) : Tendsto (fun g => h.seminorm (n + 1) (gal g (t * y) - t * y)) (𝓝 1) (𝓝 0) := by
      have hχ := tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_cyclotomic (p := p)).tendsto 1)
      have := ((ih y).add (hχ.mul_const (h.seminorm n y))).const_mul K
      rw [zero_mul, add_zero, mul_zero, cyclotomic_one] at this
      refine squeeze_zero (fun _ => apply_nonneg _ _) (fun g => ?_) this
      have e : gal g (t * y) - t * y = t ^ 1 * (gal g y - y + (cyclotomic g - 1) • gal g y) := by
        simp only [map_mul, h.gal_t, Algebra.smul_def, map_sub, map_one]
        ring
      rw [e, ← h.seminorm_gal n g y, ← map_smul_eq_mul]
      exact (H _).trans (mul_le_mul_of_nonneg_left (map_add_le_add _ _ _) hK)
    refine tendsto_order.2 ⟨fun _ hr => .of_forall fun _ => hr.trans_le (apply_nonneg _ _),
      fun ε hε => ?_⟩
    obtain ⟨x, hx, hg⟩ := h.exists_lift_almost_fixed (n + 1) (θ b) (half_pos hε)
    obtain ⟨y, hy⟩ := h.dvd_sub hx.symm
    filter_upwards [hg, (key y).eventually_lt_const (half_pos hε)] with g h₁ h₂
    rw [sub_eq_iff_eq_add.1 hy, map_add, add_sub_add_comm]
    exact (map_add_le_add _ _ _).trans_lt (by linarith)

end

theorem norm_θ_le_seminorm_pow_mul (h : IsLattice gal θ t A) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ b, ‖θ b‖ ≤ K * h.seminorm (n + 1) (t ^ n * b) := by
  obtain ⟨ξ, -, ht, hξ⟩ := h.generator
  have key (c : ℚ_[p]) (b : B) (H : InBall t A (n + 1) c (ξ ^ n * b)) : ‖θ b‖ ≤ ‖c‖ := by
    induction n with
    | zero => simpa using h.norm_θ_le_of_inBall H
    | succ n ih =>
      obtain ⟨a, ha, e⟩ := H
      obtain ⟨a', ha', e'⟩ : ∃ a' ∈ A, c • a = ξ * c • a' := by
        have := (h.θ_eq_zero _).2 ((dvd_pow_self t (Nat.succ_ne_zero _)).trans e)
        obtain rfl | h0 : c = 0 ∨ θ a = 0 := by simpa [(h.θ_eq_zero ξ).2 ht.symm.dvd] using this
        · exact ⟨0, A.zero_mem, by simp⟩
        · obtain ⟨a', ha', rfl⟩ := hξ a ha h0
          exact ⟨a', ha', (mul_smul_comm _ _ _).symm⟩
      rw [e', pow_succ' t, pow_succ' ξ, mul_assoc, ← mul_sub] at e
      exact ih ⟨a', ha', (mul_dvd_mul_iff_left h.t_ne_zero).1 (e.trans (ht.mul_right _).dvd)⟩
  obtain ⟨u, hu⟩ := ht.pow_pow (n := n)
  have hu₀ : 0 < ‖θ u‖ := norm_pos_iff.2 (u.isUnit.map θ).ne_zero
  refine ⟨_, inv_pos.2 hu₀, fun b => ?_⟩
  rw [le_inv_mul_iff₀ hu₀, ← norm_mul, ← map_mul, ← hu, mul_assoc]
  exact h.le_gauge fun c => key c _

end IsLattice

theorem IsLattice.exists_seminorm {gal : LocalGroup p →* (B ≃ₐ[ℚ_[p]] B)} {θ : B →ₐ[ℚ_[p]] ℂ_[p]}
    {t : B} {A : Subring B} (h : IsLattice gal θ t A) (n : ℕ) : ∃ ν : Seminorm ℚ_[p] B,
    (∀ g b, ν (gal g b) = ν b) ∧ (∀ b, Tendsto (fun g => ν (gal g b - b)) (𝓝 1) (𝓝 0)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ b, ‖θ b‖ ≤ c * ν b) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ z, ∃ b, θ b = z ∧ ν b ≤ c * ‖z‖) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ b, ‖θ b‖ ≤ c * ν (t ^ n * b) ∧ ν (t ^ n * b) ≤ c * ‖θ b‖ := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  refine ⟨h.seminorm (n + 1), h.seminorm_gal _, h.tendsto_seminorm _, ⟨1, one_pos, fun b => ?_⟩,
    ⟨p, hp, fun z => ?_⟩, ?_⟩
  · rw [one_mul]
    exact h.le_gauge fun _ => h.norm_θ_le_of_inBall
  · obtain ⟨c, hc, a, ha, e⟩ := h.exists_smul_lift z
    exact ⟨_, e, (inBall_smul ha).gauge_le.trans hc⟩
  · obtain ⟨K, hK, H⟩ := h.norm_θ_le_seminorm_pow_mul n
    obtain ⟨K', hK', H'⟩ := h.seminorm_pow_mul_le 1 n
    refine ⟨max K (K' * p), lt_max_of_lt_left hK, fun b => ⟨?_, ?_⟩⟩
    · exact (H b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _))
    · rw [add_comm]
      grw [H', h.seminorm_one_le, ← mul_assoc, ← le_max_right]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham

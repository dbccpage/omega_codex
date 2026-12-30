import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Coefficients
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
open ArtinSoluble.CA IsLocalRing Polynomial Filter
variable {p : ℕ} {Λ : Type} [CommRing Λ] [IsDomain Λ]

theorem dvd_pow (O : Type) [CommRing O] [IsScal p O] [Algebra O Λ] [Module.Finite O Λ] (a : Λ) (ne : a ≠ 0) : ∃ k, a ∣ (p : Λ) ^ k := by
  obtain ⟨ϖ, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨k, e⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (Ideal.comap_ne_bot_of_integral_mem ne (Ideal.mem_span_singleton_self a) (Algebra.IsIntegral.isIntegral (R := O) a)) i
  rw [← Ideal.span_singleton_pow, ← i.maximalIdeal_eq] at e
  exact ⟨k, by simpa [Ideal.mem_span_singleton] using e.ge (Ideal.pow_mem_pow IsScal.p_mem k)⟩

variable [IsCNL Λ]

theorem hensel (G : Λ[X]) {α c} (m : c ∈ maximalIdeal Λ) (h : G.eval α = G.derivative.eval α ^ 2 * c) : ∃ β, G.eval β = 0 ∧ c ∣ β - α := by
  obtain ⟨W, e⟩ : ∃ W : Λ[X], ∀ y, G.eval (y + α) = (W.eval y * y + G.derivative.eval α) * y + G.eval α := ⟨(taylor α G).divX.divX, fun y => by
    conv_lhs => rw [← taylor_eval, ← divX_mul_X_add (taylor α G), ← divX_mul_X_add (taylor α G).divX]
    simp only [eval_add, eval_mul, eval_C, eval_X, coeff_divX, zero_add, taylor_coeff_zero, taylor_coeff_one]⟩
  generalize G.derivative.eval α = a at *
  obtain ⟨N, V, deg, rev⟩ : ∃ (N : ℕ) (V : Λ[X]), V.natDegree ≤ N ∧ ∀ w y, w * y = 1 → V.eval w * y ^ N = W.eval (-a * c * y) :=
    ⟨_, _, (W.comp (C (-a * c) * X)).reverse_natDegree_le, fun w y e =>
      let _ : Invertible y := ⟨w, e, (mul_comm _ _).trans e⟩; (eval₂_reverse_mul_pow (.id Λ) y _).trans (by simp)⟩
  obtain ⟨w, r, k⟩ := HenselianRing.is_henselian (I := maximalIdeal Λ) (X ^ (N + 1 + 1) + (C c * V - X ^ (N + 1)))
    (monic_X_pow_add (degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((natDegree_sub_le_of_le ((natDegree_C_mul_le _ _).trans deg) (natDegree_X_pow_le _)).trans_lt (by omega)))))
    1 (by simpa using Ideal.mul_mem_right (V.eval 1) _ m) (by convert isUnit_one; simp [Ideal.Quotient.eq_zero_iff_mem.2 m])
  obtain ⟨y, u⟩ := (isUnit_of_mem_nonunits_one_sub_self w (sub_mem_comm_iff.1 k)).exists_right_inv
  refine ⟨-a * c * y + α, ?_, -a * y, by ring⟩
  have : w ^ 2 - w + c * W.eval (-a * c * y) = 0 := by
    simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow] at r
    linear_combination y ^ N * r - c * rev w y u - (w ^ 2 - w) * pow_mul_pow_eq_one N u
  rw [e, h]; linear_combination a ^ 2 * c * (y ^ 2 * this - (w * y + 1 - y) * u)

variable (hp : (p : Λ) ∈ maximalIdeal Λ)
include hp

theorem tors_eq [pr : Fact p.Prime] [CharZero Λ] {k} (pos : 0 < k) {x y : Λ} (u : IsUnit y) (d : (p : Λ) ^ 2 ∣ x - y) (e : x ^ k = y ^ k) : x = y := by
  induction k using induction_on_primes generalizing x y with
  | zero => cases pos
  | one => simpa using e
  | prime_mul l k q ih =>
    have := ih (Nat.pos_of_mul_pos_left pos) (u.pow l) (d.trans (sub_dvd_pow_sub_pow x y l)) (by simpa only [pow_mul] using e)
    rw [← sub_eq_zero, ← geom_sum₂_mul] at this
    refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun z => hp ?_)
    have := (u.pow _).dvd_mul_right.1 ((dvd_geom_sum₂_iff_of_dvd_sub (n := l) d).1 (z ▸ dvd_zero _))
    obtain rfl | ne := eq_or_ne p l
    · exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 q.ne_zero)).1 (by rwa [mul_one, ← sq]))
    · exact (Nat.Coprime.cast ((Nat.coprime_primes pr.1 q).2 ne)).isUnit_of_dvd ((dvd_pow_self _ two_ne_zero).trans this)

variable (dv : ∀ a : Λ, a ≠ 0 → ∃ k, a ∣ (p : Λ) ^ k)
include dv

theorem ne_open {a : Λ} (ne : a ≠ 0) : ∀ᶠ m in atTop, ∀ x, (p : Λ) ^ m ∣ x - a → x ∣ a := by
  obtain ⟨k, b, e⟩ := dv a ne
  filter_upwards [eventually_ge_atTop (k + 1)] with m l x d
  obtain ⟨c, h⟩ := (pow_dvd_pow _ l).trans d
  rw [show x = (1 - -b * c * p) * a by linear_combination h + p * c * e, (isUnit_one_sub_self_of_mem_nonunits _ (Ideal.mul_mem_left _ _ hp)).mul_left_dvd]

theorem root_open {F : Λ[X]} {α} (r : F.eval α = 0) (ne : F.derivative.eval α ≠ 0) (m : ℕ) :
    ∀ᶠ k in atTop, ∀ G, C ((p : Λ) ^ k) ∣ G - F → ∃ β, G.eval β = 0 ∧ (p : Λ) ^ m ∣ β - α := by
  obtain ⟨j, d⟩ := dv _ ne
  filter_upwards [eventually_ge_atTop (j * 2 + (m + 1)), ne_open hp dv ne] with k l o G ⟨W, e⟩
  have l := pow_dvd_pow (p : Λ) l
  generalize (p : Λ) ^ k = b at *
  rw [pow_add, pow_mul] at l
  rw [sub_eq_iff_eq_add] at e
  obtain ⟨c, h⟩ : G.derivative.eval α ^ 2 * p ^ (m + 1) ∣ G.eval α :=
    (mul_dvd_mul_right (pow_dvd_pow_of_dvd ((o _ (by simp [e])).trans d) 2) _).trans (l.trans (by simp [e, r]))
  exact (hensel G (Ideal.mul_mem_left _ ((p : Λ) ^ m) (Ideal.mul_mem_left _ c hp)) (h.trans (by ring))).imp fun _ => And.imp_right dvd_of_mul_right_dvd

variable [Fact p.Prime] [CharZero Λ]

theorem tors_closed {a : Λ} (h : ∀ k > 0, a ^ k ≠ 1) : ∀ᶠ m in atTop, ∀ x, (p : Λ) ^ m ∣ x - a → ∀ k > 0, x ^ k ≠ 1 := by
  by_cases! c : ∀ x, (p : Λ) ^ 2 ∣ x - a → ∀ k > 0, x ^ k ≠ 1
  · exact (eventually_ge_atTop 2).mono fun m l x d => c x ((pow_dvd_pow _ l).trans d)
  obtain ⟨y, dy, j, pj, ey⟩ := c
  have ne : a - y ≠ 0 := sub_ne_zero.2 fun e => h j pj (e ▸ ey)
  filter_upwards [eventually_ge_atTop 2, ne_open hp dv ne] with m l o x d k pk ex
  obtain rfl : x = y := tors_eq hp (Nat.mul_pos pk pj) (.of_pow_eq_one ey pj.ne') (by simpa using ((pow_dvd_pow _ l).trans d).sub dy)
    (by rw [pow_mul, pow_mul', ex, ey, one_pow, one_pow])
  exact ne (zero_dvd_iff.1 (o 0 (by simpa using d)))

theorem ratio_open {a b : Λ} (u : IsUnit b) (h : ∀ k > 0, a ^ k ≠ b ^ k) :
    ∀ᶠ m in atTop, ∀ x y, (p : Λ) ^ m ∣ x - a → (p : Λ) ^ m ∣ y - b → ∀ k > 0, x ^ k ≠ y ^ k := by
  obtain ⟨a, rfl⟩ := u.dvd (a := a)
  filter_upwards [tors_closed hp dv (a := a) fun k l e => h k l (by rw [mul_pow, e, mul_one]), ne_open hp dv u.ne_zero] with m t o x y dx dy k l e
  have v := isUnit_of_dvd_unit (o y dy) u
  obtain ⟨x, rfl⟩ := v.dvd (a := x)
  exact t x (v.dvd_mul_left.1 (by convert dx.sub (dy.mul_left a) using 1; ring)) k l ((v.pow k).mul_left_cancel (by rw [← mul_pow, e, mul_one]))

theorem spread_open {F : Λ[X]} (u : IsUnit (F.coeff 0)) (s : F.Splits) (h : ∀ k > 0, (F.roots.map (· ^ k)).Nodup) : ∀ᶠ m in atTop, ∀ G : Λ[X], G ≠ 0 →
    G.natDegree = F.natDegree → C ((p : Λ) ^ m) ∣ G - F → G.Splits ∧ ∀ k > 0, (G.roots.map (· ^ k)).Nodup := by
  classical
  have all {P : Λ → ℕ → Prop} : (∀ a ∈ F.roots, ∀ᶠ m in atTop, P a m) → ∀ᶠ m in atTop, ∀ a ∈ F.roots, P a m := F.roots.finite_toSet.eventually_all.2
  have nd := (h 1 one_pos).of_map
  obtain ⟨m, hm⟩ := (all fun a ha => all fun b hb => eventually_imp_distrib_left.2 fun ne : a ≠ b => ratio_open hp dv (a := a) (b := b)
    (isUnit_of_dvd_unit (isRoot_of_mem_roots hb).dvd_coeff_zero u) fun k l e => ne (Multiset.inj_on_of_nodup_map (h k l) a ha b hb e)).exists
  filter_upwards [all fun a ha => root_open hp dv (isRoot_of_mem_roots ha) (fun e => (Multiset.nodup_iff_count_le_one.1 nd a).not_gt (by
    rw [count_roots, one_lt_rootMultiplicity_iff_isRoot (ne_zero_of_mem_roots ha)]; exact ⟨isRoot_of_mem_roots ha, e⟩)) m] with j o G ne deg d
  choose! β r n using fun a ha => o a ha G d
  have key (k) (l : k > 0) : ((F.roots.map β).map (· ^ k)).Nodup := by
    rw [Multiset.map_map]; exact nd.map_on fun a ha b hb e => by_contra fun ne => hm a ha b hb ne _ _ (n a ha) (n b hb) k l e
  have c : (F.roots.map β).card = G.natDegree := by rw [Multiset.card_map, deg, splits_iff_card_roots.1 s]
  rw [splits_iff_card_roots, ← Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (key 1 one_pos).of_map).2
    (Multiset.forall_mem_map_iff.2 fun a ha => (mem_roots ne).2 (r a ha))) (c ▸ G.card_roots')]
  exact ⟨c, key⟩
end ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {p : ℕ} [Fact p.Prime]
theorem norm_galois_conj (g : G0 p) (z : Qb p) : ‖g z‖ = ‖z‖ := (spectralNorm_eq_of_equiv g z).symm
theorem norm_eq_one_of_near_unit {z w : Qb p} (h : ‖z‖ = 1) (l : ‖w - z‖ < 1) : ‖w‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := w - z) (y := z) (h ▸ l.ne)
  rwa [sub_add_cancel, h, max_eq_right l.le] at this
theorem fx_prod_range_pow_apply {J J' : Subgroup (G0 p)} {σ : G0 p} (s : σ ∈ J) (s' : σ ∉ J') (nm : (J'.subgroupOf J).Normal) (ix : J'.relIndex J = p) {x : Qb p} (h : IsFixedBySubgroup₅ J' x) : IsFixedBySubgroup₅ J (∏ i ∈ Finset.range p, (σ ^ i) x) := by
  let H := (MulAction.stabilizer (G0 p) (∏ i ∈ Finset.range p, (σ ^ i) x)).subgroupOf J
  have l : J'.subgroupOf J ≤ H := fun g m => (map_prod g.1 _ _).trans (Finset.prod_congr rfl fun i _ => (σ ^ i).symm_apply_eq.1 (h _ (nm.conj_mem' g m (⟨σ, s⟩ ^ i))))
  have m : (⟨σ, s⟩ : J) ∈ H := (map_prod σ _ _).trans (by
    by_cases o : x = 0
    · simp [o]
    have e : (σ ^ p) x = x := by
      have := (J'.subgroupOf J).pow_index_mem ⟨σ, s⟩
      rw [show (J'.subgroupOf J).index = p from ix] at this
      exact h _ this
    have := Finset.prod_range_succ' (fun i => (σ ^ i) x) p
    rw [Finset.prod_range_succ, e] at this
    simpa [pow_succ', o] using this.symm)
  have e := (Subgroup.relIndex_mul_index l).trans ix
  rcases (Nat.Prime.eq_one_or_self_of_dvd Fact.out _ ⟨_, e.symm⟩) with u | u
  · exact (s' (Subgroup.relIndex_eq_one.1 u m)).elim
  · rw [u, mul_eq_left₀ (Fact.out : p.Prime).ne_zero, Subgroup.index_eq_one] at e
    exact fun g n => e.ge (show (⟨g, n⟩ : J) ∈ ⊤ from trivial)
theorem normSurjective_of_restrictedRamification (l1 : L1) (l2 : L2) (tr : InertiaUniformizerNormPower) (l5 : L5) (n2 : N2) : NormSurjective := by
  intro p _ G o G' l o' σ s s' nm ix
  have n2 := n2 p G o G' l o' σ s s' nm ix
  obtain ⟨π, -, u⟩ := l2 p G o
  obtain ⟨π', -, u'⟩ := l2 p G' o'
  have e := tr p G o G' l o' π π' u u'
  rw [ix] at e
  have fx := @fx_prod_range_pow_apply p _ _ (G' ⊓ PadicInertiaSubgroup₂ p) σ s (fun m => s' m.1) nm ix
  have hp : p.Prime := Fact.out
  let P : Qb p → Prop := fun a => ∃ x, IsFixedBySubgroup₅ (G' ⊓ PadicInertiaSubgroup₂ p) x ∧ ∏ i ∈ Finset.range p, (σ ^ i) x = a
  have p1 : ∀ x a, IsFixedBySubgroup₅ (G' ⊓ PadicInertiaSubgroup₂ p) x → x ≠ 0 → P (a / ∏ i ∈ Finset.range p, (σ ^ i) x) → P a := by
    rintro x a h x0 ⟨y, k, t⟩
    refine ⟨y * x, fun g m => by rw [map_mul, h g m, k g m], ?_⟩
    simp only [map_mul, Finset.prod_mul_distrib]
    rw [t, div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => (_root_.map_ne_zero _).2 x0)]
  have p2 : ∀ y, IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) y → ∏ i ∈ Finset.range p, (σ ^ i) y = y ^ p := fun y h => by
    rw [Finset.prod_congr rfl fun i _ => h _ (pow_mem s i), Finset.prod_const, Finset.card_range]
  have p3 : ∀ y, IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) y → IsFixedBySubgroup₅ (G' ⊓ PadicInertiaSubgroup₂ p) y := fun y h g m => h g ⟨l m.1, m.2⟩
  have dv : ∀ a b, IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) a → IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) b → IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) (a / b) := fun a b h k g m => by rw [map_div₀, h g m, k g m]
  have sb : ∀ a b, IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) a → IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) b → IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) (a - b) := fun a b h k g m => by rw [map_sub, h g m, k g m]
  have π0 := norm_pos_iff.2 u.2.1
  have p4 : ∀ k a, IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) a → ‖a - 1‖ < 1 → ‖a - 1‖ * ‖π‖ ^ k ≤ ‖(p : Qb p)‖ ^ 3 → P a := fun k => by
    induction k with
    | zero =>
      intro a h _ b
      obtain ⟨y, y1, -, y2⟩ := l5 p 1 1 a hp.not_dvd_one (by simpa using b)
      exact ⟨y, p3 y fun g m => y2 g (h g m), by rw [p2 y fun g m => y2 g (h g m), ← y1]; simp⟩
    | succ k ih =>
      intro a h c b
      by_cases a0 : a - 1 = 0
      · exact ⟨1, fun g _ => map_one g, by simp [sub_eq_zero.1 a0]⟩
      have h1 := sb a 1 h fun g _ => map_one g
      obtain ⟨x, x1, x2⟩ := n2 _ a0 h1 c
      rw [add_sub_cancel] at x2
      have w := norm_eq_one_of_near_unit (norm_eq_one_of_near_unit norm_one c) (x2.trans c)
      have w0 := norm_pos_iff.1 (w ▸ one_pos : 0 < ‖∏ i ∈ Finset.range p, (σ ^ i) x‖)
      have t : ‖a / ∏ i ∈ Finset.range p, (σ ^ i) x - 1‖ = ‖∏ i ∈ Finset.range p, (σ ^ i) x - a‖ := by rw [div_sub_one w0, norm_div, w, div_one, norm_sub_rev]
      refine p1 x a x1 (by rintro rfl; simp [hp.ne_zero] at w0) (ih _ (dv _ _ h (fx x1)) (t ▸ x2.trans c) (le_trans ?_ b))
      rw [t, pow_succ', ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      by_cases z : ∏ i ∈ Finset.range p, (σ ^ i) x - a = 0
      · rw [z, norm_zero]; positivity
      obtain ⟨m, hm⟩ := u.2.2.2 _ z (sb _ _ (fx x1) h)
      obtain ⟨n, hn⟩ := u.2.2.2 _ a0 h1
      rw [hm, hn] at x2 ⊢
      rw [← zpow_add_one₀ π0.ne']
      exact zpow_le_zpow_right_of_le_one₀ π0 u.2.2.1.le ((zpow_lt_zpow_iff_right_of_lt_one₀ π0 u.2.2.1).1 x2)
  have p5 : ∀ a, IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) a → ‖a‖ = 1 → P a := fun a h c => by
    obtain ⟨ζ, ⟨⟨n, n1, n2⟩, z⟩, -⟩ := (l1 p).2.1 a c
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (((Nat.Prime.coprime_iff_not_dvd hp).2 n1).coprime_dvd_right (orderOf_dvd_of_pow_eq_one n2))
    have f : IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) ζ := fun g m => (_root_.mem_fixingSubgroup_iff _).1 m.2 ζ ⟨n, n1, n2⟩
    have f' : IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) (ζ ^ m) := fun g m => by rw [map_pow, f g m]
    have w := norm_eq_one_of_near_unit c (norm_sub_rev a ζ ▸ z)
    have w0 := norm_pos_iff.1 (w ▸ one_pos : 0 < ‖ζ‖)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero : (p : Qb p) ≠ 0)) 3) u.2.2.1
    have t : ‖a / ζ - 1‖ < 1 := by rwa [div_sub_one w0, norm_div, w, div_one]
    refine p1 _ a (p3 _ f') (pow_ne_zero _ w0) ?_
    rw [p2 _ f', pow_right_comm, hm]
    exact p4 k _ (dv _ _ h f) t ((mul_le_of_le_one_left (by positivity) t.le).trans hk.le)
  intro a h
  by_cases a0 : a = 0
  · exact ⟨0, fun g _ => map_zero g, by simp [a0, hp.ne_zero]⟩
  obtain ⟨n, hn⟩ := u.2.2.2 a a0 h
  have f : IsFixedBySubgroup₅ (G' ⊓ PadicInertiaSubgroup₂ p) (π' ^ n) := fun g m => by rw [map_zpow₀, u'.1 g m]
  refine p1 _ a f (zpow_ne_zero _ u'.2.1) (p5 _ (dv _ _ h (fx f)) ?_)
  simp only [norm_div, norm_prod, norm_galois_conj, Finset.prod_const, Finset.card_range, norm_zpow]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← e, ← hn, div_self (norm_ne_zero_iff.2 a0)]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients

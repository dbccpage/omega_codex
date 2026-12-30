import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.IntegerRing

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField PowerSeries IsLocalRing
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem h0_mul {f g : (Qb p)⟦X⟧} {r : ℝ} (a : ∀ n, ‖coeff n f‖ ≤ 1) (b : ∀ n, ‖coeff n g‖ ≤ r) (n : ℕ) : ‖coeff n (f * g)‖ ≤ r := by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (b 0)) fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (a _)).trans (b _)
theorem h0_fd (c : Qb p) : FiniteDimensional ℚ_[p] ℚ_[p]⟮c⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
variable (p) in
def h0R : Subring (Qb p)⟦X⟧ where
  carrier := {f | (∀ n, ‖coeff n f‖ ≤ 1) ∧ ∃ K : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K ∧ ∀ n, coeff n f ∈ K}
  mul_mem' := fun ⟨a, K, _, k⟩ ⟨b, M, _, m⟩ => ⟨h0_mul a b, K ⊔ M, inferInstance, fun n => by
    rw [coeff_mul]
    exact sum_mem fun i _ => mul_mem (le_sup_left (a := K) (k _)) (le_sup_right (a := K) (m _))⟩
  add_mem' := fun ⟨a, K, _, k⟩ ⟨b, M, _, m⟩ => ⟨fun n => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a n) (b n)), K ⊔ M, inferInstance, fun n => by
    rw [map_add]
    exact add_mem (le_sup_left (a := K) (k _)) (le_sup_right (a := K) (m _))⟩
  one_mem' := ⟨fun n => by rw [coeff_one]; split_ifs <;> simp, ⊥, inferInstance, fun n => by rw [coeff_one]; split_ifs <;> simp⟩
  zero_mem' := ⟨by simp, ⊥, inferInstance, by simp⟩
  neg_mem' := fun ⟨a, K, f, k⟩ => ⟨by simpa using a, K, f, by simpa using k⟩
theorem h0_C {c : Qb p} (h : ‖c‖ ≤ 1) : C c ∈ h0R p :=
  ⟨fun n => by rw [coeff_C]; split_ifs <;> simp [h], _, h0_fd c, fun n => by rw [coeff_C]; split_ifs; exacts [mem_adjoin_simple_self _ c, zero_mem _]⟩
theorem h0_X : X ∈ h0R p := ⟨fun n => by rw [coeff_X]; split_ifs <;> simp, ⊥, inferInstance, fun n => by rw [coeff_X]; split_ifs <;> simp⟩
theorem h0_der {f} (h : f ∈ h0R p) : CompatibilityTheory.PowerSeries.derivative (Qb p) f ∈ h0R p := by
  obtain ⟨a, K, d, k⟩ := h
  refine ⟨fun n => ?_, K, d, fun n => ?_⟩ <;> rw [coeff_derivative, ← Nat.cast_succ]
  · rw [norm_mul]
    exact mul_le_one₀ (a _) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  · exact mul_mem (k _) (_root_.natCast_mem _ _)
theorem h0_adj {f} (h : f ∈ h0R p) : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => coeff n f)) := by
  obtain ⟨-, K, _, k⟩ := h
  exact FiniteDimensional.of_injective (inclusion (adjoin_le_iff.2 (by rintro _ ⟨n, rfl⟩; exact k n) : _ ≤ K)).toLinearMap (RingHom.injective _)
theorem h0_sc {f : (Qb p)⟦X⟧} {c : Qb p} (a : ∀ n, ‖c‖ * ‖coeff n f‖ ≤ 1) (d : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => coeff n f))) : C c * f ∈ h0R p := by
  have := h0_fd c
  refine ⟨fun n => by rw [coeff_C_mul, norm_mul]; exact a n, ℚ_[p]⟮c⟯ ⊔ adjoin ℚ_[p] (Set.range fun n => coeff n f), inferInstance, fun n => ?_⟩
  rw [coeff_C_mul]
  exact mul_mem (le_sup_left (a := ℚ_[p]⟮c⟯) (mem_adjoin_simple_self _ c)) (le_sup_right (a := ℚ_[p]⟮c⟯) (subset_adjoin _ _ ⟨n, rfl⟩))
theorem h0_sum {g} (h : g ∈ h0R p) {c : Qb p} (c1 : ‖c‖ < 1) {b : Qb p} (m : C b + (X - C c) * g ∈ h0R p) : HasSum (fun n => coeff n (C b + (X - C c) * g) * c ^ n) b := by
  have k : ∀ n, ∑ j ∈ Finset.range (n + 1), coeff j (C b + (X - C c) * g) * c ^ j - b = -(coeff n g * c ^ (n + 1)) := fun n => by
    induction n with
    | zero => simp [mul_comm]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_sub_right_comm, ih, sub_mul, map_add, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_C, if_neg n.succ_ne_zero]
      ring
  refine (hasSum_iff_tendsto_nat_of_summable_norm ((summable_geometric_of_lt_one (norm_nonneg c) c1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)).2
    ((tendsto_add_atTop_iff_nat 1).1 (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) c1))))
  · rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (m.1 n)
  · rw [k, norm_neg, norm_mul, norm_pow, pow_succ]
    exact (mul_le_of_le_one_left (by positivity) (h.1 n)).trans (mul_le_of_le_one_right (by positivity) c1.le)
theorem h0_ring (K : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] K] : ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : IsAdicComplete (maximalIdeal O) O)
    (j : O →+* Qb p), (∀ g : O⟦X⟧, map j g ∈ h0R p) ∧ (∀ x ∈ K, ‖x‖ ≤ 1 → ∃ a, j a = x) ∧ (∀ a, ‖j a‖ ≤ 1) ∧ ∀ a, a ∈ maximalIdeal O ↔ ‖j a‖ < 1 := by
  obtain ⟨-, ⟨O, h⟩, k⟩ := MarkedLine.powerDivisibleElementsFinite_holds p K
  obtain ⟨a, b, -⟩ := k O h
  refine ⟨O, _, inferInstance, a, b, K.val.toRingHom.comp O.subtype, fun g => ⟨fun n => (h _).1 (coeff n g).2, K, inferInstance, fun n => (coeff n g).1.2⟩,
    fun x m o => ⟨⟨⟨x, m⟩, (h _).2 o⟩, rfl⟩, fun a => (h _).1 a.2, fun a => ?_⟩
  rw [O.valuation_lt_one_iff, G.valuation_lt_one_iff_eq_zero_or_inv_notMem, h]
  show _ ↔ ‖a.1‖ < 1
  by_cases o : a.1 = 0
  · simp [o]
  · rw [or_iff_right o, not_le, norm_inv, one_lt_inv₀ (norm_pos_iff.2 o)]
theorem h0_div {f} (h : f ∈ h0R p) {c : Qb p} (c1 : ‖c‖ < 1) : ∃ b, ∃ g ∈ h0R p, f = C b + (X - C c) * g := by
  obtain ⟨a, K, _, k⟩ := h
  have := h0_fd c
  obtain ⟨O, _, _, _, _, j, r, s, -, m⟩ := h0_ring (K ⊔ ℚ_[p]⟮c⟯)
  choose t e using fun n => s _ (le_sup_left (a := K) (k n)) (a n)
  obtain ⟨c, rfl⟩ := s _ (le_sup_right (a := K) (mem_adjoin_simple_self _ c)) c1.le
  have o : map (residue O) (X - C c) = X := by rw [map_sub, map_X, map_C, (residue_eq_zero_iff c).2 ((m c).2 c1), map_zero, sub_zero]
  obtain ⟨q, ρ, l, u⟩ := (mk t).exists_isWeierstrassDivision (g := X - C c) (o ▸ X_ne_zero)
  rw [show map (Ideal.Quotient.mk (maximalIdeal O)) (X - C c) = X from o, order_X] at l
  rw [Polynomial.eq_C_of_degree_le_zero (p := ρ) (Nat.WithBot.lt_one_iff_le_zero.1 (by simpa using l)), Polynomial.coe_C] at u
  refine ⟨j (ρ.coeff 0), _, r q, ?_⟩
  rw [show f = map j (mk t) from ext fun n => by simp [e], u]
  simp [add_comm]
def h0P {E : Type} [CommRing E] [Algebra (Qb p) E] (x : E) (l : Multiset (Qb p)) : E := (l.map fun c => x - algebraMap _ E c).prod
theorem norm_root_lt_one_of_monic {Q : Polynomial (Qb p)} (m : Q.Monic) (h : ∀ i < Q.natDegree, ‖Q.coeff i‖ < 1) {r} (o : Q.eval r = 0) : ‖r‖ < 1 := by
  by_contra! n
  have r0 : 0 < ‖r‖ := one_pos.trans_le n
  rw [m.as_sum] at o
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at o
  have := (NormedField.valuation (K := Qb p)).map_sum_lt (s := Finset.range Q.natDegree) (f := fun i => Q.coeff i * r ^ i) (g := ‖r ^ Q.natDegree‖₊) (by simp [norm_pos_iff.1 r0]) fun i u => by
    show ‖_‖ < ‖_‖
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_lt_of_lt_one_left (by positivity) (h i (Finset.mem_range.1 u))).trans_le (pow_le_pow_right₀ n (Finset.mem_range.1 u).le)
  rw [← neg_eq_of_add_eq_zero_right o, Valuation.map_neg] at this
  exact this.false
theorem h0_fac {f} (h : f ∈ h0R p) (f0 : f ≠ 0) : ∃ (n : ℕ) (l : Multiset (Qb p)), ∃ u ∈ h0R p, ∃ w ∈ h0R p, u * w = 1 ∧ (∀ c ∈ l, ‖c‖ < 1) ∧ (∀ k, ‖coeff k f‖ ≤ ‖coeff n f‖) ∧ f = C (coeff n f) * h0P X l * u := by
  obtain ⟨a, K, _, k⟩ := h
  obtain ⟨O, _, _, _, _, j, r, s, j1, m⟩ := h0_ring K
  choose t e using fun n => s _ (k n) (a n)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (wellFounded_dvdNotUnit (α := O)).has_min (Set.range t) (Set.range_nonempty _)
  have hd : ∀ k, t n ∣ t k := fun k => by
    by_contra h
    exact hn _ ⟨k, rfl⟩ (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left h) h)
  choose b hb using hd
  have hab : f = C (coeff n f) * map j (mk b) := ext fun k => by rw [coeff_C_mul, coeff_map, coeff_mk, ← e, ← e, ← map_mul, ← hb]
  have hc : t n ≠ 0 := fun h => f0 (by rw [hab, ← e, h]; simp)
  have hb1 : b n = 1 := mul_left_cancel₀ hc (by rw [← hb, mul_one])
  obtain ⟨Q, u, H⟩ := (mk b).exists_isWeierstrassFactorization fun h0 => by
    have := congrArg (coeff n) h0
    simp [hb1] at this
  obtain ⟨w, hw⟩ := H.isUnit.exists_right_inv
  have q := H.isDistinguishedAt.monic.map j
  refine ⟨n, (Q.map j).roots, _, r u, _, r w, by rw [← map_mul, hw, map_one], fun c o => norm_root_lt_one_of_monic q (fun i l => ?_) (Polynomial.isRoot_of_mem_roots o), fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (m _).1 (H.isDistinguishedAt.mem (H.isDistinguishedAt.monic.natDegree_map j ▸ l))
  · rw [← e, ← e, hb k, map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (j1 _)
  · refine hab.trans ?_
    rw [H.eq_mul, map_mul, mul_assoc, ← Polynomial.polynomial_map_coe]
    congr 2
    refine (congrArg Polynomial.coeToPowerSeries.ringHom ((IsAlgClosed.splits _).eq_prod_roots_of_monic q)).trans ?_
    rw [map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun c _ => by simp)
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {s : F} {Γ : Subalgebra (Qb p) (F × (Qb p)⟦X⟧)}
theorem h0_d (r : ℝ) : ∃ d : Qb p, d ≠ 0 ∧ ‖d‖ ≤ 1 ∧ ‖d‖ * r ≤ 1 := by
  have h : 0 < max 1 r := one_pos.trans_le (le_max_left _ _)
  obtain ⟨d, a, b⟩ := NormedField.exists_norm_lt (Qb p) (inv_pos.2 h)
  have := (mul_le_mul_of_nonneg_right b.le h.le).trans_eq (inv_mul_cancel₀ h.ne')
  exact ⟨d, norm_pos_iff.1 a, (le_mul_of_one_le_right a.le (le_max_left _ _)).trans this, (mul_le_mul_of_nonneg_left (le_max_right _ _) a.le).trans this⟩
variable (v L s Γ) in
structure h0G : Prop where
  na : IsNonarchimedean v
  vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖
  mem : ∀ z ∈ Γ, z.1 ∈ L
  sx : (s, X) ∈ Γ
  vs : v s = 1
  le1 : ∀ z ∈ Γ, z.2 ∈ h0R p → v z.1 ≤ 1
  fn : ∀ z ∈ Γ, z.1 = 0 ↔ z.2 = 0
  can : ∀ z, ∀ y ∈ Γ, y.1 ≠ 0 → z * y ∈ Γ → z ∈ Γ
  cov : ∀ a ∈ L, ∃ y ∈ Γ, ∃ z ∈ Γ, y.2 ∈ h0R p ∧ z.2 ∈ h0R p ∧ y.1 ≠ 0 ∧ a * y.1 = z.1
variable (Γ) in
def h0A : Subring F := (Γ.toSubring ⊓ (h0R p).comap (RingHom.snd _ _)).map (RingHom.fst _ _)
theorem fst_mem_expansionRing {z} (a : z ∈ Γ) (b : z.2 ∈ h0R p) : z.1 ∈ h0A Γ := ⟨z, ⟨a, b⟩, rfl⟩
theorem h0_cG (c : Qb p) : (algebraMap _ F c, C c) ∈ Γ := Γ.algebraMap_mem c
theorem algebraMap_mem_expansionRing {c : Qb p} (h : ‖c‖ ≤ 1) : algebraMap _ F c ∈ h0A Γ := fst_mem_expansionRing (h0_cG c) (h0_C h)
theorem h0_gam (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {A} (h : HasIsometricExpansion v L A s) : ∃ Γ, h0G v L s Γ ∧ ∀ a ∈ A, v a ≤ 1 → a ∈ h0A Γ := by
  obtain ⟨hL, hc, hf, hs, φ, sx, h⟩ := h
  have up : ∀ (a : A) n, ‖coeff n (φ a)‖ ≤ v a := fun a n => (h a).2.1.2 ⟨n, rfl⟩
  have inj : ∀ a : A, φ a = 0 → a = 0 := fun a e => by
    obtain ⟨n, o⟩ := (h a).2.1.1
    exact Subtype.ext (v.eq_zero.1 (by simpa [e] using o.symm))
  let Γ : Subalgebra (Qb p) (F × (Qb p)⟦X⟧) :=
    { carrier := {z | ∃ b e : A, b ≠ 0 ∧ e.1 = z.1 * b ∧ φ e = z.2 * φ b}
      mul_mem' := fun {x y} ⟨b, e, o, u, w⟩ ⟨b', e', o', u', w'⟩ => ⟨b * b', e * e', mul_ne_zero o o', by simp only [Subring.coe_mul, u, u', Prod.fst_mul]; ring, by simp only [map_mul, w, w', Prod.snd_mul]; ring⟩
      add_mem' := fun {x y} ⟨b, e, o, u, w⟩ ⟨b', e', o', u', w'⟩ => ⟨b * b', e * b' + e' * b, mul_ne_zero o o', by simp only [Subring.coe_mul, Subring.coe_add, u, u', Prod.fst_add]; ring,
        by simp only [map_mul, map_add, w, w', Prod.snd_add]; ring⟩
      algebraMap_mem' := fun c => by
        obtain ⟨d, d0, d1, d2⟩ := h0_d (p := p) ‖c‖
        refine ⟨⟨_, hc d d1⟩, ⟨_, hc (c * d) (by rwa [norm_mul, mul_comm])⟩, fun e => d0 (by simpa using congrArg Subtype.val e), map_mul _ c d, ?_⟩
        rw [(h _).1 _ rfl, (h _).1 _ rfl, map_mul]
        rfl }
  have g : ∀ a : A, (a.1, φ a) ∈ Γ := fun a => ⟨1, a, one_ne_zero, by simp, by simp⟩
  refine ⟨Γ, ⟨na, vc, ?_, sx ▸ g ⟨s, hs⟩, ?_, ?_, ?_, ?_, fun a m => ?_⟩, fun a m o => fst_mem_expansionRing (g ⟨a, m⟩) ?_⟩
  · rintro z ⟨b, e, o, u, -⟩
    rw [← mul_div_cancel_right₀ z.1 (fun k => o (Subtype.ext k) : b.1 ≠ 0), ← u]
    exact div_mem (hL _ e.2) (hL _ b.2)
  · obtain ⟨n, o⟩ := (h ⟨s, hs⟩).2.1.1
    exact le_antisymm (o.ge.trans (by simpa only [sx] using h0_X.1 n)) (by simpa [sx] using up ⟨s, hs⟩ 1)
  · rintro z ⟨b, e, o, u, w⟩ m
    obtain ⟨n, k⟩ := (h e).2.1.1
    have := k.ge.trans (by simpa only [w] using h0_mul m.1 (up b) n)
    rwa [u, map_mul, mul_le_iff_le_one_left (v.pos fun k => o (Subtype.ext k))] at this
  · rintro z ⟨b, e, o, u, w⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [show e = 0 from Subtype.ext (by simpa [k] using u), map_zero] at w
      exact (mul_eq_zero.1 w.symm).resolve_right (mt (inj b) o)
    · rw [inj e (by simpa [k] using w)] at u
      exact (mul_eq_zero.1 u.symm).resolve_right fun k => o (Subtype.ext k)
  · rintro z y ⟨b, e, o, u, w⟩ y0 ⟨b', e', o', u', w'⟩
    refine ⟨e * b', e' * b, mul_ne_zero (fun k => ?_) o', by simp only [Subring.coe_mul, u, u', Prod.fst_mul]; ring, by simp only [map_mul, w, w', Prod.snd_mul]; ring⟩
    rw [k] at u
    exact mul_ne_zero y0 (fun k => o (Subtype.ext k)) u.symm
  · obtain ⟨b, bm, b0, k⟩ := hf a m
    obtain ⟨d, d0, -, d2⟩ := h0_d (p := p) (max (v b) (v (a * b)))
    refine ⟨_, mul_mem (h0_cG d) (g ⟨b, bm⟩), _, mul_mem (h0_cG d) (g ⟨_, k⟩), h0_sc (fun n => le_trans ?_ d2) (h _).2.2, h0_sc (fun n => le_trans ?_ d2) (h _).2.2,
      mul_ne_zero ((_root_.map_ne_zero _).2 d0) b0, mul_left_comm _ _ _⟩
    exacts [mul_le_mul_of_nonneg_left ((up _ n).trans (le_max_left _ _)) (norm_nonneg _), mul_le_mul_of_nonneg_left ((up _ n).trans (le_max_right _ _)) (norm_nonneg _)]
  · simpa using h0_sc (c := 1) (fun n => by simpa using (up ⟨a, m⟩ n).trans o) (h _).2.2
theorem h0_cons {E : Type} [CommRing E] [Algebra (Qb p) E] (x : E) (c : Qb p) (l) : h0P x (c ::ₘ l) = (x - algebraMap _ E c) * h0P x l := by simp [h0P]
theorem h0_zero {E : Type} [CommRing E] [Algebra (Qb p) E] (x : E) : h0P x (0 : Multiset (Qb p)) = 1 := by simp [h0P]
theorem derivation_eval_two_chain_rule (P : Polynomial (Polynomial (Qb p))) : ∃ Q : Polynomial (Polynomial (Qb p)), ∀ (x y : F × (Qb p)⟦X⟧) (E : Type) [CommRing E] [Algebra (Qb p) E] (π : F × (Qb p)⟦X⟧ →ₐ[Qb p] E) (d : Derivation (Qb p) E E),
    d (π (P.eval₂ (Polynomial.aeval x).toRingHom y)) = π (Q.eval₂ (Polynomial.aeval x).toRingHom y) * d (π x) + π (P.derivative.eval₂ (Polynomial.aeval x).toRingHom y) * d (π y) := by
  induction P using Polynomial.induction_on' with
  | add P P' a b =>
    obtain ⟨Q, a⟩ := a
    obtain ⟨Q', b⟩ := b
    refine ⟨Q + Q', fun x y E _ _ π d => ?_⟩
    simp only [map_add, Polynomial.eval₂_add, a, b]
    ring
  | monomial n q =>
    refine ⟨Polynomial.monomial n q.derivative, fun x y E _ _ π d => ?_⟩
    simp only [Polynomial.derivative_monomial, Polynomial.eval₂_monomial, map_mul, map_pow, map_natCast, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply, d.leibniz, d.leibniz_pow,
      d.comp_aeval_eq, smul_eq_mul, nsmul_eq_mul]
    ring
theorem h0_sep (al : Algebra.IsAlgebraic (Qb p)⟮s⟯ F) (d0 : D s ≠ 0) (a : F) : ∃ P : Polynomial (Polynomial (Qb p)), P.eval₂ (Polynomial.aeval s).toRingHom a = 0 ∧ P.derivative.eval₂ (Polynomial.aeval s).toRingHom a ≠ 0 := by
  have t : Transcendental (Qb p) s := fun o => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible o.isIntegral))
    exact d0 (D.map_algebraMap c)
  have k : ∀ n (P : Polynomial (Polynomial (Qb p))), P.natDegree = n → P ≠ 0 → P.eval₂ (Polynomial.aeval s).toRingHom a = 0 →
      ∃ P : Polynomial (Polynomial (Qb p)), P.eval₂ (Polynomial.aeval s).toRingHom a = 0 ∧ P.derivative.eval₂ (Polynomial.aeval s).toRingHom a ≠ 0 := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro P rfl P0 e
      have o : P.natDegree ≠ 0 := fun o => by
        rw [Polynomial.eq_C_of_natDegree_eq_zero o] at e P0
        exact P0 (by rw [transcendental_iff.1 t _ (Polynomial.eval₂_C _ _ |>.symm.trans e), map_zero])
      by_cases u : P.derivative.eval₂ (Polynomial.aeval s).toRingHom a = 0
      · exact ih _ (Polynomial.natDegree_derivative_lt o) _ rfl (mt Polynomial.derivative_eq_zero.1 o) u
      · exact ⟨P, e, u⟩
  have := isAlgebraic_adjoin_iff.1 (al.1 a)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  obtain ⟨Q, Q0, e⟩ := this
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective (Polynomial.aeval s).rangeRestrict.toRingHom (AlgHom.rangeRestrict_surjective _) Q
  exact k _ P rfl (fun o => Q0 (by rw [o, Polynomial.map_zero])) (by rw [Polynomial.aeval_def, Polynomial.eval₂_map] at e; exact e)
theorem h0G.der (H : h0G v L s Γ) (al : Algebra.IsAlgebraic (Qb p)⟮s⟯ F) (d0 : D s ≠ 0) {z} (m : z ∈ Γ) : (D z.1 / D s, CompatibilityTheory.PowerSeries.derivative (Qb p) z.2) ∈ Γ := by
  obtain ⟨P, e, o⟩ := h0_sep al d0 z.1
  obtain ⟨Q, k⟩ := derivation_eval_two_chain_rule (F := F) P
  have g : ∀ P : Polynomial (Polynomial (Qb p)), P.eval₂ (Polynomial.aeval (s, X)).toRingHom z ∈ Γ := fun P => by
    rw [Polynomial.eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 H.sx) (Polynomial.aeval_mem_adjoin_singleton _ _)) (pow_mem m _)
  have f : ∀ P : Polynomial (Polynomial (Qb p)), (P.eval₂ (Polynomial.aeval (s, (X : (Qb p)⟦X⟧))).toRingHom z).1 = P.eval₂ (Polynomial.aeval s).toRingHom z.1 := fun P =>
    (Polynomial.hom_eval₂ P _ (RingHom.fst _ _) z).trans (by
      congr 1
      exact RingHom.ext fun q => (Polynomial.aeval_algHom_apply (AlgHom.fst (Qb p) F (Qb p)⟦X⟧) (s, X) q).symm)
  rw [← f] at e o
  have k1 := k (s, X) z F (AlgHom.fst _ _ _) D
  have k2 := k (s, X) z _ (AlgHom.snd _ _ _) (CompatibilityTheory.PowerSeries.derivative (Qb p))
  simp only [AlgHom.fst_apply, AlgHom.snd_apply, e, (H.fn _ (g P)).1 e, map_zero, derivative_X] at k1 k2
  refine H.can _ _ (g _) o ?_
  convert neg_mem (g Q) using 1
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_mul, Prod.fst_neg]
    field_simp
    linear_combination -k1
  · simp only [Prod.snd_mul, Prod.snd_neg]
    linear_combination -k2
end ProPGrothendieck.CurveTowers.T.B

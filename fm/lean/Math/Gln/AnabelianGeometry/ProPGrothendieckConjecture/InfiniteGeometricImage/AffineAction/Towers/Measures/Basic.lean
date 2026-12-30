import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.MeasureStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
private theorem orderOf_dvd_finsum_of_mul_right_invariant {G R : Type} [Group G] [Finite G] [CommRing R] (F : G → R) (g : G) (h : ∀ q, F (q * g) = F q) :
    (orderOf g : R) ∣ ∑ᶠ q, F q := by
  let K : Subgroup G :=
    { carrier := {k | ∀ q, F (q * k) = F q}
      mul_mem' := fun {a b} ha hb q => by rw [← mul_assoc, hb, ha]
      one_mem' := fun q => by rw [mul_one]
      inv_mem' := fun {a} ha q => by rw [← ha (q * a⁻¹), inv_mul_cancel_right] }
  have := Fintype.ofFinite G
  have := Fintype.ofFinite K
  have := Fintype.ofFinite (G ⧸ K)
  have b : Function.Bijective fun c : (G ⧸ K) × K => (c.1.out * c.2 : G) := by
    refine ⟨fun ⟨c, k⟩ ⟨c', k'⟩ e => ?_, fun q => ⟨((q : G ⧸ K), ⟨(q : G ⧸ K).out⁻¹ * q, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩), by simp⟩⟩
    have e : c.out * (k : G) = c'.out * (k' : G) := e
    have t : ((c.out * (k : G) : G) : G ⧸ K) = ((c'.out * (k' : G) : G) : G ⧸ K) := congrArg _ e
    rw [QuotientGroup.mk_mul_of_mem _ k.2, QuotientGroup.mk_mul_of_mem _ k'.2, QuotientGroup.out_eq', QuotientGroup.out_eq'] at t
    subst t
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  rw [finsum_eq_sum_of_fintype, ← b.sum_comp, Fintype.sum_prod_type]
  have s : ∀ c : G ⧸ K, ∑ k : K, F (c.out * k) = (Nat.card K : R) * F c.out := fun c => by
    rw [Finset.sum_congr rfl fun k _ => k.2 c.out]; simp
  simp only [s, ← Finset.mul_sum]
  exact (Nat.cast_dvd_cast (K.orderOf_dvd_natCard h)).mul_right _
private theorem orderOf_dvd_finsum_of_mul_left_invariant {G R : Type} [Group G] [Finite G] [CommRing R] (F : G → R) (g : G) (h : ∀ q, F (g * q) = F q) :
    (orderOf g : R) ∣ ∑ᶠ q, F q := by
  rw [← finsum_comp_equiv (Equiv.inv G), ← orderOf_inv]
  exact orderOf_dvd_finsum_of_mul_right_invariant _ g⁻¹ fun q => by simp [h]
private theorem towerMeasure_key {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] [MeasureValuedCocycles.Pf O] {V : ℕ → Subgroup O} (c : IsOpenNormalChain p V)
    {μ : ℕ → O → ℤ_[p]} (m : IsChainMeasure₂ V μ) (i : ℕ) (x w : O) (wi : w ∈ V i) (wn : w ∉ ⨅ i, V i)
    (h : (∀ j v, μ j (x * v * w) = μ j (x * v)) ∨ ∀ j v, μ j (x * (w * v)) = μ j (x * v)) : μ i x = 0 := by
  obtain ⟨pp, -, an, no, tf⟩ := c
  by_contra z
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit (PadicInt.prime_p (p := p)).not_isUnit z
  refine hn ?_
  have hp : p.Prime := Fact.out
  have t : w ^ p ^ (n + 1) ∉ ⨅ i, V i := fun a => wn (tf w _ (pow_ne_zero _ hp.ne_zero) a)
  obtain ⟨j0, hj0⟩ : ∃ j, w ^ p ^ (n + 1) ∉ V j := by simpa [Subgroup.mem_iInf] using t
  have ij : i ≤ max i j0 := le_max_left _ _
  have hj : w ^ p ^ (n + 1) ∉ V (max i j0) := fun a => hj0 (an.antitone (le_max_right _ _) a)
  generalize max i j0 = j at ij hj
  have le : V j ≤ V i := an.antitone ij
  have := (no j).1
  have : Finite (O ⧸ V j) := Subgroup.quotient_finite_of_isOpen _ (no j).2
  have : (V j).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [(m i x).2 j ij]
  have key : ∀ v : V i, μ j (x * (((v : V i ⧸ (V j).subgroupOf (V i)).out : V i) : O)) = μ j (x * v) := fun v => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul ((V j).subgroupOf (V i)) v
    rw [hu, Subgroup.coe_mul, ← mul_assoc]
    exact (m j _).1 _ u.2
  have od : p ^ (n + 1) ∣ orderOf ((⟨w, wi⟩ : V i) : V i ⧸ (V j).subgroupOf (V i)) := by
    obtain ⟨a, ha⟩ := pp (V j) (no j).2 (no j).1
    have d : orderOf ((⟨w, wi⟩ : V i) : V i ⧸ (V j).subgroupOf (V i)) ∣ p ^ a :=
      (orderOf_dvd_natCard _).trans (ha ▸ Dvd.intro _ (Subgroup.relIndex_mul_index le))
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp).1 d
    rw [he]
    refine pow_dvd_pow _ (le_of_not_gt fun l => hj ?_)
    have o := orderOf_dvd_iff_pow_eq_one.1 (he ▸ pow_dvd_pow p l.le)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at o
    exact o
  have od' : (p : ℤ_[p]) ^ (n + 1) ∣ (orderOf ((⟨w, wi⟩ : V i) : V i ⧸ (V j).subgroupOf (V i)) : ℤ_[p]) := by
    exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) od
  rcases h with h | h
  · refine od'.trans (orderOf_dvd_finsum_of_mul_right_invariant _ _ fun q => ?_)
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_mul, key, key, Subgroup.coe_mul, ← mul_assoc]
    exact h j v
  · refine od'.trans (orderOf_dvd_finsum_of_mul_left_invariant _ _ fun q => ?_)
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_mul, key, key, Subgroup.coe_mul]
    exact h j v
theorem fixedMeasuresVanish_holds : FixedMeasuresVanish := fun p _ O _ _ _ V _ c μ y m yn h => by
  funext i x
  show μ i x = 0
  have no := c.2.2.2.1
  have := (no i).1
  have : Finite (O ⧸ V i) := Subgroup.quotient_finite_of_isOpen _ (no i).2
  have : (V i).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have wi : y ^ (V i).index ∈ V i := Subgroup.pow_index_mem _ y
  have wn : y ^ (V i).index ∉ ⨅ i, V i := fun t => yn (c.2.2.2.2 y _ Subgroup.FiniteIndex.index_ne_zero t)
  rcases h with h | h
  · have hk : ∀ (k : ℕ) j z, μ j (y ^ k * z) = μ j z := fun k j z => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_assoc, h, ih]
    have N : (⨅ i, V i).Normal := Subgroup.normal_iInf_normal fun i => (no i).1
    refine towerMeasure_key c m i x (x⁻¹ * y ^ (V i).index * x) ((no i).1.conj_mem' _ wi x) (fun t => wn ?_) (Or.inr fun j v => ?_)
    · simpa [mul_assoc] using N.conj_mem _ t x
    · rw [← hk (V i).index j (x * v)]; simp [mul_assoc]
  · have hk : ∀ (k : ℕ) j z, μ j (z * y ^ k) = μ j z := fun k j z => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, h, ih]
    exact towerMeasure_key c m i x _ wi wn (Or.inl fun j v => hk _ j _)
end ProPGrothendieck.SO.A.B

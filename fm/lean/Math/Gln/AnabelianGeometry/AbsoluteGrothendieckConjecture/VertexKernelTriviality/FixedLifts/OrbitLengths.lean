import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements02

namespace AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality

theorem relIndex_mul_pow_dvd_stabilizer_index {p : ℕ} (hp : p.Prime) {H : Type} [Group H] {V : Type} [MulAction H V] (N A : Subgroup H)
    [N.Normal] (σ : H) (c j : ℕ) (hT : Subgroup.zpowers σ ⊔ N = ⊤) (v : V) (h1 : σ ^ p ^ j • v = v)
    (h2 : ∀ y ∈ N, y • v = v → y ∈ A) (h3 : ∀ y ∈ N, (y * σ ^ p ^ c) • v ≠ v) :
    A.relIndex N * p ^ (c + 1) ∣ (MulAction.stabilizer H v).index := by
  have hst : ∀ K : Subgroup H, (MulAction.stabilizer H v).relIndex K = (MulAction.orbit K v).ncard := by
    intro K
    rw [← MulAction.index_stabilizer]
    rfl
  have ho : MulAction.orbit (N ⊔ MulAction.stabilizer H v : Subgroup H) v = MulAction.orbit N v := by
    ext u
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hx
      refine ⟨⟨y, hy⟩, ?_⟩
      change y • v = (y * z) • v
      rw [mul_smul, MulAction.mem_stabilizer_iff.1 hz]
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨⟨x, Subgroup.mem_sup_left hx⟩, rfl⟩
  have hz : ∀ g : H, ∀ K : Subgroup H, ∀ _ : K.Normal, N ≤ K → (g : H ⧸ K) ∈ Subgroup.zpowers (σ : H ⧸ K) := by
    intro g K _ hK
    have hg : g ∈ Subgroup.zpowers σ ⊔ N := by rw [hT]; trivial
    obtain ⟨y, ⟨i, rfl⟩, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
    rw [QuotientGroup.mk_mul_of_mem _ (hK hz)]
    exact ⟨i, (QuotientGroup.mk_zpow K σ i).symm⟩
  haveI hL : (N ⊔ MulAction.stabilizer H v).Normal := ⟨fun x hx g => by
    obtain ⟨i, hi⟩ := hz x N inferInstance le_rfl
    obtain ⟨k, hk⟩ := hz g N inferInstance le_rfl
    have hc : ((x : H ⧸ N)) = ((g * x * g⁻¹ : H) : H ⧸ N) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← hi, ← hk]
      group
    have := Subgroup.mul_mem _ hx (Subgroup.mem_sup_left (QuotientGroup.eq.1 hc))
    rwa [mul_inv_cancel_left] at this⟩
  rw [← Subgroup.relIndex_mul_index (le_sup_right : MulAction.stabilizer H v ≤ N ⊔ MulAction.stabilizer H v),
    hst, ho, ← hst]
  refine mul_dvd_mul (Subgroup.index_dvd_of_le fun y hy => h2 y y.2 hy) ?_
  have he : orderOf (σ : H ⧸ (N ⊔ MulAction.stabilizer H v)) = (N ⊔ MulAction.stabilizer H v).index :=
    orderOf_eq_card_of_forall_mem_zpowers fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact hz g _ hL le_sup_left
  have hd : orderOf (σ : H ⧸ (N ⊔ MulAction.stabilizer H v)) ∣ p ^ j := by
    rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_sup_right h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 hd
  rw [← he, hk]
  refine pow_dvd_pow p ?_
  by_contra hn
  have h4 : orderOf (σ : H ⧸ (N ⊔ MulAction.stabilizer H v)) ∣ p ^ c := by
    rw [hk]; exact pow_dvd_pow p (by omega)
  rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h4
  obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup_of_normal_left.1 h4
  refine h3 y⁻¹ (N.inv_mem hy) ?_
  rw [← e, inv_mul_cancel_left]
  exact hz

theorem orbitLength_count (p : ℕ) [Fact p.Prime] : Cnt_Cut p := by
  intro H _ V _ _ N A _ σ c j φ _ hT h1 hφ h2 h3
  classical
  letI : Fintype (MulAction.orbitRel.Quotient H V) := Fintype.ofFinite _
  rw [← Finset.sum_fiberwise Finset.univ (fun v : V => (Quotient.mk'' v : MulAction.orbitRel.Quotient H V)) φ]
  refine Finset.dvd_sum fun ω _ => ?_
  obtain ⟨v, rfl⟩ := Quotient.exists_rep ω
  have hm : ∀ u : V, u ∈ Finset.univ.filter (fun u : V =>
      (Quotient.mk'' u : MulAction.orbitRel.Quotient H V) = ⟦v⟧) ↔ u ∈ MulAction.orbit H v := by
    intro u
    rw [Finset.mem_filter, ← MulAction.orbitRel_apply]
    exact ⟨fun h => Quotient.exact h.2, fun h => ⟨Finset.mem_univ _, Quotient.sound h⟩⟩
  rw [Finset.sum_congr rfl (g := fun _ : V => φ v) fun u hu => by
    obtain ⟨h, rfl⟩ := (hm u).1 hu
    exact hφ h v]
  rw [Finset.sum_const, nsmul_eq_mul]
  refine Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 ?_) _
  have := relIndex_mul_pow_dvd_stabilizer_index (Fact.out : p.Prime) N A σ c j hT v (h1 v) (h2 v) (h3 v)
  rw [MulAction.index_stabilizer] at this
  rwa [← Set.ncard_coe_finset, Set.ext hm]

end AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts

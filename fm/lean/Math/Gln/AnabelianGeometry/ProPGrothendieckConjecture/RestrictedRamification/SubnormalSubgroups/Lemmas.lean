import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.SubnormalSubgroups.NormalChain

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.G
open ProPGrothendieck.MeasureValuedCocycles
section
variable {G R : Type} [Group G] [AddCommGroup R]
theorem additiveOn_apply_one {U : Subgroup G} {φ : G → R} (ad : IsAdditiveOn₂ U φ) : φ 1 = 0 := by
  have := ad 1 U.one_mem 1 U.one_mem
  rw [mul_one] at this
  exact left_eq_add.1 this
theorem isAdditiveOn_inv {U : Subgroup G} {φ : G → R} (ad : IsAdditiveOn₂ U φ) {x : G} (hx : x ∈ U) : φ x⁻¹ = - φ x := by
  have := ad x hx x⁻¹ (U.inv_mem hx)
  rw [mul_inv_cancel, additiveOn_apply_one ad] at this
  exact eq_neg_of_add_eq_zero_right this.symm
theorem isAdditiveOn_pow {U : Subgroup G} {φ : G → R} (ad : IsAdditiveOn₂ U φ) {x : G} (hx : x ∈ U) (n : ℕ) : φ (x ^ n) = n • φ x := by
  induction n with
  | zero => simp [additiveOn_apply_one ad]
  | succ n ih => rw [pow_succ, ad _ (U.pow_mem hx n) _ hx, ih, succ_nsmul]
def additiveOnKer (U : Subgroup G) (φ : G → R) (ad : IsAdditiveOn₂ U φ) : Subgroup G where
  carrier := {x | x ∈ U ∧ φ x = 0}
  mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by rw [ad a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
  one_mem' := ⟨U.one_mem, additiveOn_apply_one ad⟩
  inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by rw [isAdditiveOn_inv ad ha.1, ha.2, neg_zero]⟩
theorem relIndex_inf_dvd_relIndex (S T U : Subgroup G) [U.Normal] [U.FiniteIndex] : S.relIndex (U ⊓ T) ∣ S.relIndex T := by
  have h1 := Subgroup.relIndex_inf_mul_relIndex S U T
  have h2 := Subgroup.relIndex_inf_mul_relIndex U S T
  rw [inf_comm U S] at h2
  have h3 : U.relIndex (S ⊓ T) ∣ U.relIndex T := by
    rw [← Subgroup.relIndex_sup_right (S ⊓ T) U, ← Subgroup.relIndex_sup_right T U]
    exact ⟨_, (Subgroup.relIndex_mul_relIndex U (S ⊓ T ⊔ U) (T ⊔ U) le_sup_right (sup_le_sup_right inf_le_right U)).symm⟩
  obtain ⟨d, hd⟩ := h3
  have h0 : U.relIndex (S ⊓ T) ≠ 0 := fun h =>
    Subgroup.FiniteIndex.index_ne_zero (H := U) (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_index_of_normal U (S ⊓ T)))
  refine ⟨d, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) ?_⟩
  rw [h2, ← h1, hd]; ring
theorem kills_inf_of_not_dvd_relIndex (p : ℕ) (H A U V : Subgroup G) [U.Normal] [U.FiniteIndex] [V.Normal] (le : V ≤ U) (φ : G → R) (ad : IsAdditiveOn₂ U φ)
    (kV : VanishesOnSubgroup V φ) (kH : VanishesOnSubgroup (H ⊓ U) φ) (hp : p.Prime) (hn : ¬ p ∣ (H ⊔ V).relIndex (A ⊔ V))
    (tor : ∀ x ∈ U, ∃ k : ℕ, p ^ k • φ x = 0) : VanishesOnSubgroup (A ⊓ U) φ := by
  intro x hx
  have hQ : (H ⊔ V) ⊓ U ≤ additiveOnKer U φ ad := by
    intro y hy
    refine ⟨hy.2, ?_⟩
    have h0 : y ∈ ((H ⊔ V : Subgroup G) : Set G) := hy.1
    rw [Subgroup.mul_normal] at h0
    obtain ⟨h, hh, v, hv, rfl⟩ := Set.mem_mul.1 h0
    have hU : h ∈ U := by
      have := U.mul_mem hy.2 (U.inv_mem (le hv))
      simpa using this
    rw [ad h hU v (le hv), kH h ⟨hh, hU⟩, kV v hv, add_zero]
  have nK : ((additiveOnKer U φ ad).subgroupOf (U ⊓ (A ⊔ V))).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have hg : (g : G) ∈ U := g.2.1
    refine ⟨U.mul_mem (U.mul_mem hg hn.1) (U.inv_mem hg), ?_⟩
    show φ ((g : G) * n * (g : G)⁻¹) = 0
    rw [ad _ (U.mul_mem hg hn.1) _ (U.inv_mem hg), ad _ hg _ hn.1, hn.2, isAdditiveOn_inv ad hg]
    abel⟩
  have hxP : x ∈ U ⊓ (A ⊔ V) := ⟨hx.2, Subgroup.mem_sup_left hx.1⟩
  have h1 : x ^ (additiveOnKer U φ ad).relIndex (U ⊓ (A ⊔ V)) ∈ additiveOnKer U φ ad :=
    Subgroup.pow_index_mem ((additiveOnKer U φ ad).subgroupOf (U ⊓ (A ⊔ V))) (⟨x, hxP⟩ : ↥(U ⊓ (A ⊔ V)))
  have h2 : (additiveOnKer U φ ad).relIndex (U ⊓ (A ⊔ V)) • φ x = 0 := by
    rw [← isAdditiveOn_pow ad hx.2]; exact h1.2
  have h3 : (additiveOnKer U φ ad).relIndex (U ⊓ (A ⊔ V)) ∣ (H ⊔ V).relIndex (A ⊔ V) := by
    refine (Subgroup.relIndex_dvd_of_le_left (U ⊓ (A ⊔ V)) hQ).trans ?_
    have : ((H ⊔ V) ⊓ U).relIndex (U ⊓ (A ⊔ V)) = (H ⊔ V).relIndex (U ⊓ (A ⊔ V)) := by
      rw [← Subgroup.inf_relIndex_right, ← Subgroup.inf_relIndex_right (H ⊔ V), inf_assoc,
        inf_eq_right.2 (inf_le_left : U ⊓ (A ⊔ V) ≤ U)]
    rw [this]; exact relIndex_inf_dvd_relIndex _ _ _
  obtain ⟨k, hk⟩ := tor x hx.2
  have c : Nat.Coprime ((additiveOnKer U φ ad).relIndex (U ⊓ (A ⊔ V))) (p ^ k) :=
    Nat.Coprime.pow_right k (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hn (h.trans h3)))
  have h4 := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2) (addOrderOf_dvd_of_nsmul_eq_zero hk)
  rw [c.gcd_eq_one, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h4
  exact h4
end
theorem padicComplex_norm_prime_lt_one₃ (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  have h : (p : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] p := by simp
  rw [h, norm_algebraMap', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
theorem sy_holds₂ : SylowToGroup := by
  intro p _ G _ _ _ H A U sl
  have nU : U.toSubgroup.Normal := U.isNormal'
  have fU : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨fun j φ ad ⟨V0, k0⟩ kH => ?_, fun φ vh kH => ?_⟩
  · obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (V0 : Set G) ∩ (U : Set G))
      (V0.isOpen.inter U.isOpen) ⟨V0.one_mem, U.one_mem⟩
    have nV : V.toSubgroup.Normal := V.isNormal'
    exact kills_inf_of_not_dvd_relIndex p H A U.toSubgroup V.toSubgroup (fun x hx => (hV hx).2) φ ad (fun x hx => k0 x (hV hx).1) kH Fact.out (sl V)
      fun x _ => ⟨j, by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  · obtain ⟨oU, co, ad, -⟩ := vh
    intro x hx
    by_contra hne
    have hε : 0 < ‖φ x‖ := norm_pos_iff.2 hne
    let D : AddSubgroup ℂ_[p] :=
      { carrier := {y | ‖y‖ < ‖φ x‖}
        add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)
        zero_mem' := by simpa using hε
        neg_mem' := fun {a} ha => by simpa using ha }
    have adψ : IsAdditiveOn₂ U.toSubgroup (fun g => (QuotientAddGroup.mk (φ g) : ℂ_[p] ⧸ D)) := fun a ha b hb => by
      show (QuotientAddGroup.mk (φ (a * b)) : ℂ_[p] ⧸ D) = _
      rw [ad a ha b hb]; rfl
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (U := (U.toSubgroup : Set G) ∩ φ ⁻¹' Metric.ball 0 ‖φ x‖) (co.isOpen_inter_preimage oU Metric.isOpen_ball)
      ⟨U.one_mem, by simpa [additiveOn_apply_one ad] using hε⟩
    have nV : V.toSubgroup.Normal := V.isNormal'
    have key := kills_inf_of_not_dvd_relIndex p H A U.toSubgroup V.toSubgroup (fun y hy => (hV hy).1) _ adψ
      (fun y hy => (QuotientAddGroup.eq_zero_iff _).2 (show ‖φ y‖ < ‖φ x‖ by simpa using (hV hy).2))
      (fun y hy => by
        show (QuotientAddGroup.mk (φ y) : ℂ_[p] ⧸ D) = 0
        rw [kH y hy]; rfl) Fact.out (sl V) (fun y _ => ?_) x hx
    · exact lt_irrefl _ (show ‖φ x‖ < ‖φ x‖ from (QuotientAddGroup.eq_zero_iff _).1 key)
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < ‖φ y‖ + 1)) (padicComplex_norm_prime_lt_one₃ p)
      refine ⟨k, (QuotientAddGroup.eq_zero_iff (p ^ k • φ y)).2 (show ‖p ^ k • φ y‖ < ‖φ x‖ from ?_)⟩
      rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow]
      have h1 := (lt_div_iff₀ (by positivity : 0 < ‖φ y‖ + 1)).1 hk
      nlinarith [pow_nonneg (norm_nonneg (p : ℂ_[p])) k]
theorem subnormal_self (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : Subgroup G) : IsPrimeToPIndex p A A := fun V => by
  rw [Subgroup.relIndex_self]; exact (Fact.out : p.Prime).not_dvd_one
end ProPGrothendieck.RestrictedRamification.G

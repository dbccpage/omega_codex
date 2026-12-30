import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.Corestriction

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable {G M : Type} [Group G] [AddCommGroup M]

theorem on_cor_pull {Φ' : Type} [Group Φ'] {R B U : Subgroup G} (hR : R.Normal) (hRU : R ≤ U)
    (θ : Φ' →* G) (hB : ∀ y, θ y ∈ B) (hon : ∀ y ∈ B, ∃ z, y * (θ z)⁻¹ ∈ R)
    [Finite (Φ' ⧸ U.comap θ)] {β : G → M} (hβ : ∀ u ∈ U, ∀ r ∈ R, β (u * r * u⁻¹) = β r)
    {r : Φ'} (hr : θ r ∈ R) :
    cor B U β (θ r) = ∑ᶠ q : Φ' ⧸ U.comap θ, β (θ ((Quotient.out q)⁻¹ * r * Quotient.out q)) := by
  have := Fintype.ofFinite (Φ' ⧸ U.comap θ)
  have hb : Function.Bijective fun q : Φ' ⧸ U.comap θ =>
      ((⟨θ (Quotient.out q), hB _⟩ : B) : B ⧸ U.subgroupOf B) := by
    constructor
    · intro q1 q2 h
      have h' : (θ (Quotient.out q1))⁻¹ * θ (Quotient.out q2) ∈ U := (on_mk_eq _ _).1 h
      refine (QuotientGroup.out_eq' q1).symm.trans (Eq.trans ?_ (QuotientGroup.out_eq' q2))
      rw [QuotientGroup.eq, Subgroup.mem_comap, map_mul, map_inv]
      exact h'
    · intro Q
      obtain ⟨z, hz⟩ := hon _ (Quotient.out Q : B).2
      refine ⟨(z : Φ' ⧸ U.comap θ), ?_⟩
      refine Eq.trans ((on_mk_eq _ (Quotient.out Q : B)).2 ?_) (QuotientGroup.out_eq' Q)
      have h1 : (Quotient.out (z : Φ' ⧸ U.comap θ))⁻¹ * z ∈ U.comap θ :=
        QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
      rw [Subgroup.mem_comap, map_mul, map_inv] at h1
      have h2 := U.mul_mem h1 (hRU (on_conj_mem hR (θ z) hz))
      convert h2 using 1
      simp only []
      group
  rw [on_cor_tr hR hβ _ (fun q => hB _) hb hr, finsum_eq_sum_of_fintype]
  simp only [map_mul, map_inv]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M]

theorem on_fin_sub [CompactSpace G] {H : Subgroup G} (hH : IsOpen (H : Set G)) (K : Subgroup G) :
    Finite (K ⧸ H.subgroupOf K) := by
  have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finite_quotient_of_finiteIndex

theorem on_cor_inv [ContinuousAdd M] {R B U : Subgroup G} (hR : R.Normal)
    [Finite (B ⧸ U.subgroupOf B)] {β : G → M} (hβ : Inv R U β) : Inv R B (cor B U β) := by
  have := Fintype.ofFinite (B ⧸ U.subgroupOf B)
  have hc : ∀ r, cor B U β r = ∑ q : B ⧸ U.subgroupOf B,
      β (((Quotient.out q : B) : G)⁻¹ * r * (Quotient.out q : B)) := fun r => by
    rw [cor, finsum_eq_sum_of_fintype]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [funext hc]
    exact continuousOn_finsetSum _ fun q _ => hβ.1.1.comp
      ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      fun r hr => on_conj_mem hR _ hr
  · intro r hr r' hr'
    rw [hc, hc, hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← hβ.1.2 _ (on_conj_mem hR _ hr) _ (on_conj_mem hR _ hr')]
    congr 1
    group
  · intro u hu r hr
    have hσ : ∀ q : B ⧸ U.subgroupOf B, u⁻¹ * (Quotient.out q : B) ∈ B :=
      fun q => B.mul_mem (B.inv_mem hu) (Quotient.out q : B).2
    have he : (fun q : B ⧸ U.subgroupOf B => ((⟨_, hσ q⟩ : B) : B ⧸ U.subgroupOf B)) =
        fun q => (⟨u, hu⟩ : B)⁻¹ • q := by
      funext q
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have hb : Function.Bijective
        fun q : B ⧸ U.subgroupOf B => ((⟨_, hσ q⟩ : B) : B ⧸ U.subgroupOf B) := by
      rw [he]; exact MulAction.bijective _
    rw [on_cor_tr hR hβ.2 _ hσ hb hr, hc]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    group

theorem on_fam_cor [CompactSpace G] {R : Subgroup G} {U : ℕ → Subgroup G}
    {b : ℕ → G → M} (hT : IsCofinalOpenNormalTower R U) (hF : Fam R U b) {B : Subgroup G} {j : ℕ} (hj : U j ≤ B) :
    ∀ k, j ≤ k → ∀ r ∈ R, cor B (U k) (b k) r = cor B (U j) (b j) r := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro r _; rfl
  | succ k hjk ih =>
    intro r hr
    have hUk : U k ≤ B := (antitone_nat_of_succ_le (fun i => (hT.2.2.2.1 i).2.2.1) hjk).trans hj
    have := on_fin_sub (hT.2.2.2.1 k).2.1 B
    have := on_fin_sub (hT.2.2.2.1 (k + 1)).2.1 (U k)
    rw [← ih r hr, on_cor_trans hT.1 hUk (hT.2.2.2.1 k).2.2.1 (hF.1 (k + 1)).2 hr]
    exact finsum_congr fun q => (hF.2 k _ (on_conj_mem hT.1 _ hr)).symm

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

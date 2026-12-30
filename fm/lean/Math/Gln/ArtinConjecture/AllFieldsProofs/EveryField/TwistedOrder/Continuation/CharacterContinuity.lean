import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinSoluble ArtinSoluble.L IsLocalRing Filter Topology

theorem pow_prime_sub_one_mem {R : Type} [CommRing R] (p : ℕ) (I : Ideal R) (hp : (p : R) ∈ I) {y : R} {j : ℕ}
    (hy : y - 1 ∈ I ^ j) (hyI : y - 1 ∈ I) : y ^ p - 1 ∈ I ^ (j + 1) := by
  rw [← geom_sum_mul, pow_succ']
  refine Ideal.mul_mem_mul ?_ hy
  have hs : ∑ i ∈ Finset.range p, y ^ i = ∑ i ∈ Finset.range p, (y ^ i - 1) + (p : R) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [hs]
  refine I.add_mem (I.sum_mem fun i _ => ?_) hp
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow y 1 i
  rw [one_pow] at hc
  rw [hc]
  exact I.mul_mem_right c hyI

theorem pow_prime_pow_sub_one_mem {R : Type} [CommRing R] (p : ℕ) (I : Ideal R) (hp : (p : R) ∈ I) {y : R}
    (hy : y - 1 ∈ I) : ∀ k : ℕ, y ^ (p ^ k) - 1 ∈ I ^ (k + 1)
  | 0 => by simpa using hy
  | k + 1 => by
    have ih := pow_prime_pow_sub_one_mem p I hp hy k
    rw [show p ^ (k + 1) = p ^ k * p from pow_succ p k, pow_mul]
    exact pow_prime_sub_one_mem p I hp ih (Ideal.pow_le_self (Nat.succ_ne_zero k) ih)

theorem isOpen_powRange {p : ℕ} {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (n : ℕ) (hn : 0 < n) :
    IsOpen (((powMonoidHom n : G →* G).range : Subgroup G) : Set G) := by
  have : IsTopologicalGroup G := IsFiniteZpModule.isTopologicalGroup
  have : CompactSpace G := IsFiniteZpModule.compactSpace
  have : TotallyDisconnectedSpace G := IsFiniteZpModule.totallyDisconnectedSpace
  have : T1Space G := ⟨fun x => by
    rw [← totallyDisconnectedSpace_iff_connectedComponent_singleton.1 inferInstance x]
    exact isClosed_connectedComponent⟩
  set H : Subgroup G := (powMonoidHom n : G →* G).range with hH
  have hcl : IsClosed (H : Set G) := by
    have : (H : Set G) = Set.range fun g : G => g ^ n := by
      ext x; simp [hH]
    rw [this]
    exact (isCompact_range (continuous_pow n)).isClosed
  have : IsClosed (H : Set G) := hcl
  have : T3Space (G ⧸ H) := QuotientGroup.instT3Space H
  obtain ⟨s, hs⟩ := (IsFiniteZpModule.fg : ∃ s : Finset G, Dense ((Subgroup.closure (s : Set G) : Subgroup G) : Set G))
  set π := QuotientGroup.mk' H
  set K : Subgroup (G ⧸ H) := Subgroup.closure (π '' (s : Set G)) with hK
  have hKfg : Group.FG K := by
    rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
    exact ⟨_, rfl, (s.finite_toSet.image _)⟩
  have htor : ∀ q : G ⧸ H, q ^ n = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨g, rfl⟩
  have hKtor : IsMulTorsion K := fun x =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Subtype.ext (by simpa using htor (x : G ⧸ H))⟩
  have : Finite K := CommGroup.finite_of_fg_isMulTorsion K hKtor
  have hKfin : (K : Set (G ⧸ H)).Finite := Set.toFinite _
  have hKd : Dense (K : Set (G ⧸ H)) := by
    have h1 : (K : Set (G ⧸ H)) = π '' ((Subgroup.closure (s : Set G) : Subgroup G) : Set G) := by
      rw [hK, ← MonoidHom.map_closure, Subgroup.coe_map]
    rw [h1]
    exact DenseRange.dense_image (QuotientGroup.mk'_surjective H).denseRange QuotientGroup.continuous_mk hs
  have huniv : (K : Set (G ⧸ H)) = Set.univ := by
    rw [← hKd.closure_eq, hKfin.isClosed.closure_eq]
  have : Finite (G ⧸ H) := by
    rw [← Set.finite_univ_iff, ← huniv]; exact hKfin
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex H hcl

theorem p_mem_maximalIdeal (p : ℕ) {R : Type} [CommRing R] [IsLocalRing R] [PComplete p R] : (p : R) ∈ maximalIdeal R := by
  have : IsAdicComplete (Ideal.span {(p : R)}) R := PComplete.out
  have h := IsAdicComplete.le_jacobson_bot (Ideal.span {(p : R)}) (Ideal.subset_span rfl)
  rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h

theorem continuous_point_char {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {R : Type}
    [CommRing R] [IsLocalRing R] [PComplete p R] {A : Type} [NormedField A] (ι : R →+* A)
    (hι : ∃ M ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (k : ℕ), ∀ a ∈ maximalIdeal R ^ k, ‖ι a‖ ≤ M * ρ ^ k)
    (a₂ : G →* Rˣ) (small : ∀ g, (a₂ g).1 - 1 ∈ maximalIdeal R) :
    Continuous fun g => ι (a₂ g) := by
  have : IsTopologicalGroup G := IsFiniteZpModule.isTopologicalGroup
  obtain ⟨M, ρ, h0, h1, hb⟩ := hι
  let φ : G →* A := ι.toMonoidHom.comp ((Units.coeHom R).comp a₂)
  have hφ : ∀ g, φ g = ι (a₂ g) := fun _ => rfl
  suffices h : Continuous φ from h
  refine continuous_of_continuousAt_one φ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun k : ℕ => M * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  have hp : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  have hU := isOpen_powRange (G := G) (p ^ N) hp
  filter_upwards [hU.mem_nhds (one_mem _)] with g hg
  obtain ⟨h, rfl⟩ := hg
  rw [map_one, dist_eq_norm]
  have hmem := pow_prime_pow_sub_one_mem p (maximalIdeal R) (p_mem_maximalIdeal p) (small h) N
  have he : φ (powMonoidHom (p ^ N) h) - 1 = ι ((a₂ h : R) ^ (p ^ N) - 1) := by
    simp [φ, map_sub]
  rw [he]
  exact (hb (N + 1) _ hmem).trans_lt (hN (N + 1) (Nat.le_succ N))

end ArtinAllFieldsProofs.RetractionTameTwist

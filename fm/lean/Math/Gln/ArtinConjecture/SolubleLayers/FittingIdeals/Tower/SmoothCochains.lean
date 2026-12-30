import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.DiscreteModules
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.Devissage
namespace ArtinSoluble.R.LayerTower
open DiscreteCohomology

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K H : Subgroup G}
  {α : Type} [TopologicalSpace α]

theorem exists_retract (H : Subgroup G) (U : OpenNormalSubgroup G) :
    ∃ r : K → K, IsLocallyConstant r ∧ (∀ x, (r x : G) ∈ H) ∧
      ∀ x : K, (x : G) ∈ H → ((x⁻¹ * r x : K) : G) ∈ U := by
  have : ∀ q : G ⧸ U.toSubgroup, ∃ y : K, (y : G) ∈ H ∧
      ∀ x : K, (x : G) ∈ H → ((x : G) : G ⧸ U.toSubgroup) = q → (x : G)⁻¹ * y ∈ U.toSubgroup := by
    intro q
    by_cases h : ∃ y : K, (y : G) ∈ H ∧ ((y : G) : G ⧸ U.toSubgroup) = q
    · obtain ⟨y, hy, rfl⟩ := h
      exact ⟨y, hy, fun x _ e => QuotientGroup.eq.1 e⟩
    · exact ⟨1, one_mem _, fun x hx e => (h ⟨x, hx, e⟩).elim⟩
  choose r h1 h2 using this
  have := QuotientGroup.discreteTopology (N := U.toSubgroup) U.isOpen
  exact ⟨fun x => r (x : G), (IsLocallyConstant.of_discrete r).comp_continuous
    (QuotientGroup.continuous_mk.comp continuous_subtype_val), fun x => h1 _, fun x hx => h2 _ x hx rfl⟩

theorem exists_continuous {f : K → α} (h : SmoothOn H f) :
    ∃ f' : K → α, Continuous f' ∧ ∀ x : K, (x : G) ∈ H → f' x = f x := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨r, hr, h1, h2⟩ := exists_retract (K := K) H U
  refine ⟨f ∘ r, (hr.comp f).continuous, fun x hx => ?_⟩
  simpa using hU x (x⁻¹ * r x) hx (mul_mem (inv_mem hx) (h1 x)) (h2 x hx)

theorem exists_continuous₂ {f : K → K → α} (h : SmoothOn₂ H f) :
    ∃ f' : K → K → α, Continuous (Function.uncurry f') ∧
      ∀ x y : K, (x : G) ∈ H → (y : G) ∈ H → f' x y = f x y := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨r, hr, h1, h2⟩ := exists_retract (K := K) H U
  refine ⟨fun x y => f (r x) (r y),
    ((hr.comp_continuous continuous_fst).comp₂ (hr.comp_continuous continuous_snd) f).continuous,
    fun x y hx hy => ?_⟩
  simpa using hU x y (x⁻¹ * r x) (y⁻¹ * r y) hx hy (mul_mem (inv_mem hx) (h1 x))
    (mul_mem (inv_mem hy) (h1 y)) (h2 x hx) (h2 y hy)

variable [DiscreteTopology α] [CompactSpace G]

theorem eventually_mul_eq {f : G → α} (hf : Continuous f) : ∀ᶠ u in nhds (1 : G), ∀ a, f (a * u) = f a := by
  have h : IsOpen {z : G × G | f (z.2 * z.1) = f z.2} :=
    (isOpen_discrete {z : α × α | z.1 = z.2}).preimage (f := fun z : G × G => (f (z.2 * z.1), f z.2)) (by fun_prop)
  simpa using (isCompact_univ (X := G)).eventually_forall_of_forall_eventually (x₀ := (1 : G))
    (P := fun u a => f (a * u) = f a) fun a _ => h.mem_nhds (by simp)

variable [TotallyDisconnectedSpace G]

theorem exists_sub_nhds {s : Set K} (hs : s ∈ nhds 1) :
    ∃ U : OpenNormalSubgroup G, ∀ u : K, (u : G) ∈ U → u ∈ s := by
  obtain ⟨t, ht, hts⟩ := (mem_nhds_induced _ _ _).1 hs
  obtain ⟨o, hot, ho, h1⟩ := mem_nhds_iff.1 ht
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  exact ⟨U, fun u hu => hts (hot (hU hu))⟩

theorem smoothOn_of_continuous [CompactSpace K] {f : K → α} (hf : Continuous f) : SmoothOn H f := by
  obtain ⟨U, hU⟩ := exists_sub_nhds (eventually_mul_eq hf)
  exact ⟨U, fun a u _ _ hu => hU u hu a⟩

theorem smoothOn₂_of_continuous [CompactSpace K] {f : K → K → α}
    (hf : Continuous (Function.uncurry f)) : SmoothOn₂ H f := by
  obtain ⟨s, hs, t, ht, h⟩ := mem_nhds_prod_iff.1 (eventually_mul_eq hf)
  obtain ⟨U, hU⟩ := exists_sub_nhds (Filter.inter_mem hs ht)
  exact ⟨U, fun a b u v _ _ _ _ hu hv => @h (u, v) ⟨(hU u hu).1, (hU v hv).2⟩ (a, b)⟩
end

section
variable {G M : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [AddCommGroup M]
  [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

variable (G) in
theorem exists_finite_stable (hM : ∀ m : M, IsOfFinAddOrder m) {s : Set M} (hs : s.Finite) :
    ∃ A : AddSubgroup M, (A : Set M).Finite ∧ s ⊆ A ∧ ∀ g : G, ∀ a ∈ A, g • a ∈ A := by
  let t : Set M := ⋃ m ∈ s, Set.range fun g : G => g • m
  have : Finite t := hs.biUnion fun m _ => (isCompact_range (by fun_prop)).finite_of_discrete
  refine ⟨AddSubgroup.closure t, ?_, fun m hm => AddSubgroup.subset_closure
    (Set.mem_biUnion hm ⟨1, one_smul _ _⟩), fun g a ha => ?_⟩
  · exact AddCommGroup.finite_of_fg_torsion (AddSubgroup.closure t) fun a => by
      obtain ⟨n, hn, h⟩ := (hM a).exists_nsmul_eq_zero
      exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, Subtype.ext h⟩
  · refine (AddSubgroup.closure_le ((AddSubgroup.closure t).comap (DistribSMul.toAddMonoidHom M g))).2 ?_ ha
    intro x hx
    obtain ⟨m, hm, h, rfl⟩ := Set.mem_iUnion₂.1 hx
    exact AddSubgroup.subset_closure (Set.mem_biUnion hm ⟨g * h, mul_smul _ _ _⟩)

theorem LocCond.exists_finite [IsTopologicalGroup G] {X : Type} [MulAction G X] {𝒟 : X → Subgroup G}
    {Z T : Set X} {B : Subgroup G} {c : G → G → M} {Λ : X → Set (G → M)} {N : AddSubgroup M}
    (h : LocCond 𝒟 Z B N c Λ) (hN : ∀ g : G, ∀ a ∈ N, g • a ∈ N) (hcN : ∀ x ∈ B, ∀ y ∈ B, c x y ∈ N)
    (hM : ∀ m : M, IsOfFinAddOrder m) (hT : T.Finite) (hTZ : T ⊆ Z)
    (hZ : ∀ v ∈ Z, ∃ g ∈ B, ∃ t ∈ T, g • t = v) (hle : ∀ v, 𝒟 v ≤ B)
    (hconj : ∀ g ∈ B, ∀ v, ∀ x ∈ 𝒟 (g • v), g⁻¹ * x * g ∈ 𝒟 v)
    (hcc : Continuous (Function.uncurry c)) (hc : IsTwoCocycleOn₂ B c) :
    ∃ A ≤ N, (A : Set M).Finite ∧ (∀ g : G, ∀ a ∈ A, g • a ∈ A) ∧ (∀ x ∈ B, ∀ y ∈ B, c x y ∈ A) ∧
      ∀ B' ≤ B, LocCond 𝒟 Z B' A c Λ := by
  choose! b hb hbc hbN hbd using h.exists_mem
  obtain ⟨A, hA, hs, hst⟩ := exists_finite_stable G hM ((isCompact_range hcc).finite_of_discrete.union
    (hT.biUnion fun t ht => (isCompact_range (hbc t (hTZ ht))).finite_of_discrete))
  have hcA : ∀ x ∈ B, ∀ y ∈ B, c x y ∈ A ⊓ N := fun x hx y hy => ⟨hs (.inl ⟨(x, y), rfl⟩), hcN x hx y hy⟩
  refine ⟨A ⊓ N, inf_le_right, hA.inter_of_left _, fun g a ha => ⟨hst g a ha.1, hN g a ha.2⟩, hcA, fun B' hB' => ⟨fun v hv => ?_,
    fun v hv b hb g hg m hm => h.conj v hv b hb g (hB' hg) m hm.2⟩⟩
  obtain ⟨g, hg, t, ht, rfl⟩ := hZ v hv
  have htZ := hTZ ht
  refine ⟨transp c g 0 (b t), h.conj t htZ _ (hb t htZ) g hg 0 (zero_mem _) _ fun _ _ => rfl,
    continuous_transp hcc g 0 (hbc t htZ), fun x hx => ?_, fun x hx y hy =>
    d1_transp ⟨one_smul G, fun x _ y _ => mul_smul x y⟩ hc hg (hle _ hx) (hle _ hy) 0
      (hbd t htZ _ (hconj g hg t x hx) _ (hconj g hg t y hy))⟩
  rw [transp, smul_zero, add_zero, sub_zero]
  have k := hconj g hg t x hx
  exact sub_mem (add_mem ⟨hst _ _ (hs (.inr (Set.mem_biUnion ht ⟨_, rfl⟩))), hN _ _ (hbN t htZ _ k)⟩
    (hcA _ (hle _ hx) _ hg)) (hcA _ hg _ (hle _ k))
end

end ArtinSoluble.R.LayerTower

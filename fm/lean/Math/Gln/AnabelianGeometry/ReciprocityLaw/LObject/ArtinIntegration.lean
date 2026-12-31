import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Topology

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Artin
open Filter Topology Function CompletedGroupRing

section lifts
variable {X P : Type} [TopologicalSpace X] [AddCommGroup P] [TopologicalSpace P]

structure IsCosetFamily (S : Set (X × P)) : Prop where
  isClosed : IsClosed S
  nonempty : ∀ x, ∃ p, (x, p) ∈ S
  translate : ∀ {x y p q r}, (x, p) ∈ S → (x, q) ∈ S → (y, r) ∈ S → (y, p - q + r) ∈ S

variable [CompactSpace P] {S : Set (X × P)}

theorem IsCosetFamily.exists_minimal (h : IsCosetFamily S) : ∃ T ⊆ S, Minimal IsCosetFamily T := by
  refine zorn_superset_nonempty {T | IsCosetFamily T} (fun c hc chain ne => ⟨⋂₀ c,
    ⟨isClosed_sInter fun T hT => (hc hT).isClosed, fun x => ?_,
      fun hp hq hr T hT => (hc hT).translate (hp T hT) (hq T hT) (hr T hT)⟩,
    fun _ => Set.sInter_subset_of_mem⟩) S h
  have := ne.to_subtype
  have closed (T : c) : IsClosed {p | (x, p) ∈ T.1} := (hc T.2).isClosed.preimage (by fun_prop)
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun T : c => {p | (x, p) ∈ T.1}) (fun T U => (chain.total T.2 U.2).elim
      (fun h => ⟨T, subset_rfl, fun _ hp => h hp⟩) fun h => ⟨U, fun _ hp => h hp, subset_rfl⟩)
    (fun T => (hc T.2).nonempty x) (fun T => (closed T).isCompact) closed
  exact ⟨p, fun T hT => Set.mem_iInter.1 hp ⟨T, hT⟩⟩

variable [IsTopologicalAddGroup P]

theorem IsCosetFamily.exists_section_mod (h : IsCosetFamily S) (U : OpenAddSubgroup P) :
    ∃ c : X → P, Continuous c ∧ ∀ x, ∃ p, (x, p) ∈ S ∧ p - c x ∈ U := by
  let T (x : X) (c : P) : Prop := ∃ p, (x, p) ∈ S ∧ p - c ∈ U
  have le {x y p q} (hp : (x, p) ∈ S) (hq : (y, q) ∈ S) (hU : q - p ∈ U) : T x ≤ T y :=
    fun c ⟨r, hr, hc⟩ => ⟨_, h.translate hr hp hq, by convert add_mem hU hc using 1; abel⟩
  have hT : IsLocallyConstant T := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have near : ∀ᶠ y in 𝓝 x, ∀ q ∈ Set.univ, (y, q) ∈ S → T x q := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
      by_cases hp : (x, p) ∈ S
      · have : IsOpen {z : X × P | p - z.2 ∈ U} := U.isOpen.preimage (by fun_prop)
        filter_upwards [this.mem_nhds (x := (x, p)) (by simp)] with z hz _ using ⟨p, hp, hz⟩
      · filter_upwards [h.isClosed.compl_mem_nhds hp] with z hz h using (hz h).elim
    filter_upwards [near] with y hy
    obtain ⟨q, hq⟩ := h.nonempty y
    obtain ⟨p, hp, hU⟩ := hy q trivial hq
    exact (le hq hp hU).antisymm (le hp hq (sub_mem_comm_iff.1 hU))
  exact ⟨_, (hT.comp Classical.epsilon).continuous, fun x =>
    Classical.epsilon_spec (p := T x) ((h.nonempty x).imp fun p hp => ⟨p, hp, by simp⟩)⟩

variable [TotallyDisconnectedSpace P]

variable (P) in
theorem nonarchimedean_of_profinite : NonarchimedeanAddGroup P where
  is_nonarchimedean U hU := by
    obtain ⟨V, hVU, hV, h⟩ := mem_nhds_iff.1 hU
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalAddSubgroup_sub_open_nhds_of_zero hV h
    exact ⟨N.toOpenAddSubgroup, hN.trans hVU⟩

theorem exists_continuous_lift {Q : Type} [AddCommGroup Q] [TopologicalSpace Q] [T2Space Q]
    (f : P →+ Q) (hf : Continuous f) {g : X → Q} (hg : Continuous g) (h : ∀ x, ∃ p, f p = g x) :
    ∃ σ : X → P, Continuous σ ∧ ∀ x, f (σ x) = g x := by
  obtain ⟨S, le, hS, minimal⟩ := IsCosetFamily.exists_minimal (S := {z : X × P | f z.2 = g z.1})
    ⟨isClosed_eq hf.snd' hg.fst', h, by simp +contextual⟩
  have unique {x p q} (hp : (x, p) ∈ S) (hq : (x, q) ∈ S) : p = q := by
    by_contra ne
    obtain ⟨U, hU⟩ := (nonarchimedean_of_profinite P).is_nonarchimedean _
      (compl_singleton_mem_nhds (sub_ne_zero.2 ne).symm)
    obtain ⟨c, hc, ex⟩ := hS.exists_section_mod U
    have : IsCosetFamily (S ∩ {z | z.2 - c z.1 ∈ U}) :=
      ⟨hS.isClosed.inter (U.isClosed.preimage (by fun_prop)), ex, fun hp hq hr =>
        ⟨hS.translate hp.1 hq.1 hr.1, by
          simpa [add_sub_assoc] using U.add_mem (U.sub_mem hp.2 hq.2) hr.2⟩⟩
    have le := minimal this Set.inter_subset_left
    exact hU (a := p - q) (by simpa using U.sub_mem (le hp).2 (le hq).2) rfl
  choose σ hσ using hS.nonempty
  have graph : σ.graph = S := Set.ext fun ⟨x, p⟩ => ⟨fun (h : σ x = p) => h ▸ hσ x, unique (hσ x)⟩
  exact ⟨σ, continuous_of_isClosed_graph (graph ▸ hS.isClosed), fun x => le (hσ x)⟩

end lifts

variable {ℓ : ℕ} [Fact ℓ.Prime] {G V ι : Type} [Group G] [TopologicalSpace G] [AddCommGroup V]

theorem mem_of_isClosed (U : AddSubgroup (CompletedGroupRing ℓ G))
    (hU : IsClosed (U : Set (CompletedGroupRing ℓ G))) (h : ∀ g, of ℓ g ∈ U) : ∀ a, a ∈ U :=
  induction_closed hU h (fun _ _ => U.add_mem) fun c a ha =>
    PadicInt.denseRange_intCast.induction_on (p := fun c => c • a ∈ U) c (hU.preimage (by fun_prop))
      fun n => (Int.cast_smul_eq_zsmul ℤ_[ℓ] n a).symm ▸ U.zsmul_mem ha n

theorem additive_ext [TopologicalSpace V] [T2Space V] {u v : CompletedGroupRing ℓ G → V}
    (hu : Continuous u) (hv : Continuous v) (u_add : ∀ a b, u (a + b) = u a + u b)
    (v_add : ∀ a b, v (a + b) = v a + v b) (h : ∀ g, u (of ℓ g) = v (of ℓ g)) : ∀ a, u a = v a :=
  mem_of_isClosed ((AddMonoidHom.mk' u u_add).eqLocus (.mk' v v_add)) (isClosed_eq hu hv) h

theorem pi_additive_ext [TopologicalSpace V] [T2Space V] [Finite ι] [DecidableEq ι]
    {u v : (ι → CompletedGroupRing ℓ G) → V} (hu : Continuous u) (hv : Continuous v)
    (u_add : ∀ a b, u (a + b) = u a + u b) (v_add : ∀ a b, v (a + b) = v a + v b)
    (h : ∀ i g, u (Pi.single i (of ℓ g)) = v (Pi.single i (of ℓ g))) : ∀ a, u a = v a :=
  DFunLike.congr_fun (AddMonoidHom.functions_ext V (.mk' u u_add) (.mk' v v_add) fun i =>
    have hi := continuous_single (A := fun _ => CompletedGroupRing ℓ G) i
    additive_ext (hu.comp hi) (hv.comp hi)
      (by simp [Pi.single_add, u_add]) (by simp [Pi.single_add, v_add]) (h i))

variable (ℓ) [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [UniformSpace V]
  [IsUniformAddGroup V] [NonarchimedeanAddGroup V] [CompleteSpace V] [T2Space V] [Module ℤ_[ℓ] V]
  [ContinuousSMul ℤ_[ℓ] V]

theorem exists_integral {f : G → V} (hf : Continuous f) :
    ∃ L : CompletedGroupRing ℓ G →ₜ+ V, ∀ g, L (of ℓ g) = f g := by
  have : Nonempty (OpenNormalSubgroup G) := ⟨wholeGroup G⟩
  let I (N : OpenNormalSubgroup G) := integral ℓ N fun q => f q.out
  have approx (U : Set V) (hU : U ∈ 𝓝 0) : ∀ᶠ N in atBot, ∀ g, I N (of ℓ g) - f g ∈ U := by
    have near : ∀ᶠ n in 𝓝 (1 : G), ∀ g ∈ Set.univ, f (g * n) - f g ∈ U :=
      isCompact_univ.eventually_forall_of_forall_eventually fun g _ =>
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_mem hU
    obtain ⟨W, hW, isOpen, one⟩ := eventually_nhds_iff.1 near
    obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
    filter_upwards [eventually_le_atBot M] with N hN g
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup g
    simpa only [I, integral_of, hn] using hW n (hM (hN n.2)) g trivial
  have cauchy : UniformCauchySeqOn (fun N a => I N a) atBot Set.univ := by
    rw [UniformCauchySeqOn, uniformity_eq_comap_nhds_zero]
    rintro _ ⟨W, hW, le⟩
    obtain ⟨U, hU⟩ := NonarchimedeanAddGroup.is_nonarchimedean W hW
    filter_upwards [(approx _ U.mem_nhds_zero).prod_mk (approx _ U.mem_nhds_zero)] with N hN a _
    exact le <| hU (mem_of_isClosed (U.toAddSubgroup.comap (I N.2 - I N.1).toAddMonoidHom)
      (U.isClosed.preimage (I N.2 - I N.1).continuous)
      (fun g => by simpa using U.sub_mem (hN.2 g) (hN.1 g)) a)
  choose L hL using fun a => cauchy_map_iff_exists_tendsto.1 (cauchy.cauchy_map (Set.mem_univ a))
  refine ⟨⟨addMonoidHomOfTendsto L I (tendsto_pi_nhds.2 hL), ?_⟩, fun g =>
    tendsto_nhds_unique (hL _) (tendsto_sub_nhds_zero_iff.1 fun U hU =>
      (approx U hU).mono fun _ h => h g)⟩
  exact (tendstoUniformlyOn_univ.1 (cauchy.tendstoUniformlyOn_of_tendsto fun a _ => hL a)).continuous
    (.of_forall fun N => (I N).continuous)

theorem exists_pi_integral [Fintype ι] [DecidableEq ι] (f : ι → G → V) (hf : ∀ i, Continuous (f i)) :
    ∃ L : (ι → CompletedGroupRing ℓ G) →ₜ+ V, ∀ i g, L (Pi.single i (of ℓ g)) = f i g := by
  choose L hL using fun i => exists_integral ℓ (hf i)
  refine ⟨⟨.mk' (fun u => ∑ i, L i (u i)) (by simp [Finset.sum_add_distrib]),
    continuous_finsetSum _ fun i _ => by fun_prop⟩, fun i g => ?_⟩
  exact (Fintype.sum_eq_single i fun j hj => by simp [hj]).trans (by simp [hL])

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Artin

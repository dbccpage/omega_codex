import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent.PrimitiveElement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Stalks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.SoftComplexes.MayerVietoris
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
namespace Desc
variable {k : ℤ} {x : Pt p R} {φ : AlexanderSpanierDeRhamCochain p R}
theorem proper_pt (f : R →ₐ[ℂ_[p]] S) (y : Pt p S) (h : y.comap f ∈ Z) : IsProper f {y} Z :=
  ⟨Set.mapsTo_singleton.2 h, fun _ _ _ => ((Set.finite_singleton _).inter_of_left _).isCompact⟩

theorem bij_dense {Ω : Type} [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω] (g : R →ₐ[ℂ_[p]] Ω) (e : .of g = x)
    (h : ∀ z, ∀ ε > 0, ∃ a b, x b ≠ 0 ∧ ‖z - g a / g b‖ < ε) : deRhamComplex.Bij deRhamComplex (AlexanderSpanierDeRhamCochain.map g) {x} k {.of (.id _ _)} k := by
  subst e
  refine Pt.DenseAt.bij (x := .of (.id _ _)) (fun z ε pos => ?_) k
  obtain ⟨a, b, ne, l⟩ := h z ε pos
  have ne : g b ≠ 0 := norm_ne_zero_iff.1 ne
  rw [sub_div' ne, norm_div, div_lt_iff₀ (norm_pos_iff.2 ne), mul_comm] at l
  exact ⟨a, b, l⟩
theorem bij_ev : deRhamComplex.Bij deRhamComplex (AlexanderSpanierDeRhamCochain.map x.ev) {x} k {.of (.id _ _)} k := bij_dense _ x.of_ev fun z _ => x.exists_frac_near z
theorem bij_toBar : deRhamComplex.Bij deRhamComplex (AlexanderSpanierDeRhamCochain.map x.toBar) {.of (.id _ _)} k {.of (.id _ _)} k := bij_dense _ rfl fun z _ pos =>
  (x.dense_toBar.exists_dist_lt z pos).imp fun _ l => ⟨1, by simpa [dist_eq_norm] using l⟩
theorem proper_alg : IsProper (IsScalarTower.toAlgHom ℂ_[p] x.H x.Alg) {.of (.id _ _)} {.of (.id _ _)} := proper_pt _ _ (Pt.ext (by simp))

theorem bar_inj (c : deRhamComplex.Closed {x} k φ) (h : deRhamComplex.Exact {.of (.id _ _)} k (AlexanderSpanierDeRhamCochain.map x.bar φ)) : deRhamComplex.Exact {x} k φ := by
  have a := bij_ev.closed _ c
  have b := a.map proper_alg
  rw [Pt.bar, ← AlexanderSpanierDeRhamCochain.map_map, ← AlexanderSpanierDeRhamCochain.map_map, bij_toBar.exact _ b, AnalyticGerms₂.exact_iff b, AlexanderSpanierDeRhamCochain.val_map, Set.mem_singleton_iff.1 (proper_alg.maps rfl)] at h
  exact (bij_ev.exact _ c).1 ((AnalyticGerms₂.exact_iff a).2 (alg_inj (L := x.Alg) h))

theorem bar_surj {ψ : AlexanderSpanierDeRhamCochain p x.Bar} (c : deRhamComplex.Closed {.of (.id _ _)} k ψ) (inv : ∀ σ, deRhamComplex.Exact {.of (.id _ _)} k (AlexanderSpanierDeRhamCochain.map (x.gal σ) ψ - ψ)) :
    ∃ φ, deRhamComplex.Closed {x} k φ ∧ deRhamComplex.Exact {.of (.id _ _)} k (ψ - AlexanderSpanierDeRhamCochain.map x.bar φ) := by
  obtain ⟨χ, c, e⟩ := bij_toBar.surj _ c
  obtain ⟨ω, cl, ex⟩ := alg_surj (H := x.H) (AnalyticGerms₂.cl_val c) fun σ => by
    let τ := σ.toAlgHom.restrictScalars ℂ_[p]
    have q : (Pt.of (.id _ _)).comap τ = .of (.id _ _) := Pt.ext (pt_unique (H := x.H) _ (by simp [τ]))
    have c := (c.map (proper_pt τ _ q)).sub c
    have := (AnalyticGerms₂.exact_iff c).1 <| (bij_toBar.exact _ c).1 <| by
      convert ((inv σ).add e).sub (e.map (proper_pt _ _ (x.isCover_bar.stable σ rfl))) using 1
      simp only [map_sub, AlexanderSpanierDeRhamCochain.map_map, show (x.gal σ).comp x.toBar = x.toBar.comp τ from AlgHom.ext (x.gal_toBar σ)]
      abel
    rwa [AlexanderSpanierCochain₃.val_sub, AlexanderSpanierDeRhamCochain.val_map, q] at this
  have a := AnalyticGerms₂.IsClosedGerm.form (x := .of (.id ℂ_[p] x.H)) cl
  obtain ⟨φ, b, e'⟩ := bij_ev.surj _ a
  refine ⟨φ, b, ?_⟩
  simpa only [Pt.bar, map_sub, sub_add_sub_cancel, AlexanderSpanierDeRhamCochain.map_map] using
    e.add ((((AnalyticGerms₂.exact_iff (c.sub (a.map proper_alg))).2 ex).add (e'.map proper_alg)).map (proper_pt x.toBar _ rfl))

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ : Γ →* S →ₐ[ℂ_[p]] S} {ψ : AlexanderSpanierDeRhamCochain p S} (h : IsCover ρ f Z' Z) (hx : x ∈ Z)
include h hx
theorem fibre_inj (c : deRhamComplex.Closed {x} k φ) (e : deRhamComplex.Exact (above f Z' {x}) k (AlexanderSpanierDeRhamCochain.map f φ)) : deRhamComplex.Exact {x} k φ := by
  obtain ⟨α, m, q⟩ := h.lift _ x.bar (by rwa [x.of_bar])
  refine bar_inj c ?_
  rw [← q, ← AlexanderSpanierDeRhamCochain.map_map]
  exact e.map (proper_pt _ _ ⟨m, (congrArg Pt.of q).trans x.of_bar⟩)

variable [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ] [CompactSpace Γ]
omit h hx in
theorem exists_open {U : Set Γ} (m : U ∈ 𝓝 1) : ∃ N : OpenSubgroup Γ, ∀ γ ∈ N, γ ∈ U :=
  let ⟨N, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 m)
  ⟨N.1, fun _ m => interior_subset (le m)⟩

theorem fibre_exact {𝒞 : Cx (Pt p S) (AlexanderSpanierDeRhamCochain p S)} (soft : 𝒞.IsSoft) (c : 𝒞.Closed (above f Z' {x}) k ψ) (e : ∀ y ∈ above f Z' {x}, 𝒞.Exact {y} k ψ) :
    𝒞.Exact (above f Z' {x}) k ψ := by
  have K := h.isProper.compact {x} (by simpa) isCompact_singleton
  have orb (y) (m : y ∈ above f Z' {x}) : Continuous (fun γ => y.comap (ρ γ)) ∧ Set.range (fun γ => y.comap (ρ γ)) = above f Z' {x} :=
    ⟨(continuousOn h.toIsAction Set.inter_subset_left K).comp_continuous (.prodMk_left y) fun _ => ⟨trivial, m⟩,
      Set.Subset.antisymm (Set.range_subset_iff.2 fun γ => ⟨h.stable γ m.1, (act_base h y γ).trans m.2⟩) fun z n => h.fibre m.1 n.1 (m.2.trans n.2.symm)⟩
  generalize above f Z' {x} = F at *
  have sp : IsSpace F := fun _ _ => ⟨_, le_rfl, K, self_mem_nhdsWithin⟩
  have cl {V} (c : IsClosed (F ∩ V)) : ClosedIn (F ∩ V) F := ⟨_, c, by simp⟩
  suffices ∃ V, F ⊆ V ∧ IsClosed (F ∩ V) ∧ IsClosed (F \ V) ∧ ∃ b, 𝒞.Chain F (k - 1) b ∧ 𝒞.NullOn (F ∩ V) (ψ - 𝒞.d b) from
    let ⟨_, le, _, _, b, ch, n⟩ := this; ⟨c.deg, b, ch, fun y m => n y ⟨m, le m⟩⟩
  refine K.induction_on (p := fun s => ∃ V, s ⊆ V ∧ IsClosed (F ∩ V) ∧ IsClosed (F \ V) ∧ ∃ b, 𝒞.Chain F (k - 1) b ∧ 𝒞.NullOn (F ∩ V) (ψ - 𝒞.d b))
    ⟨∅, le_rfl, by simp, by simpa using K.isClosed, 0, SoftComplexes.chain_zero, fun _ m => m.2.elim⟩ (fun _ _ le ⟨V, a, b⟩ => ⟨V, le.trans a, b⟩) ?_ fun y m => ?_
  · rintro _ _ ⟨V, le, u, v, b, ch, n⟩ ⟨V', le', u', v', b', ch', n'⟩
    obtain ⟨g, ch, l, r⟩ := SoftComplexes.glue soft sp (cl u) (cl (V := Vᶜ) v) (SoftComplexes.chain_res ch (cl u)) (SoftComplexes.chain_res ch' (cl v)) fun _ m => (m.2.2 m.1.2).elim
    refine ⟨V ∪ V', Set.union_subset_union le le', Set.inter_union_distrib_left .. ▸ u.union u', Set.diff_inter_diff ▸ v.inter v', g, ch, fun y m => ?_⟩
    by_cases i : y ∈ V
    · exact SoftComplexes.meq (add_mem (n y ⟨m.1, i⟩) (soft.d_null _ _ (l y ⟨m.1, i⟩)))
    · exact SoftComplexes.meq (add_mem (n' y ⟨m.1, m.2.resolve_left i⟩) (soft.d_null _ _ (r y ⟨m.1, i⟩)))
  obtain ⟨b, ch, n⟩ := SoftComplexes.exists_prim soft sp (by simpa) (e y m)
  obtain ⟨ct, rng⟩ := orb y m
  obtain ⟨N, le⟩ := exists_open (ct.tendsto' 1 y (act_one y) ((soft.isOpen_null _ _ (c.sub (SoftComplexes.closed_d soft ch)).deg).mem_nhds (n y rfl)))
  have key (V : Set (Pt p S)) (s : ∀ z : Pt p S, ∀ γ ∈ N, z.comap (ρ γ) ∈ V → z ∈ V) : IsClosed (F ∩ V) := by
    rw [← rng, ← Set.image_preimage_eq_range_inter]
    refine ct.isClosedMap _ ⟨isOpen_iff_mem_nhds.2 fun γ m => ?_⟩
    rw [← map_mul_left_nhds_one, mem_map]
    exact mem_of_superset N.mem_nhds_one fun δ a b => m (s _ δ a (by rwa [act_act]))
  let V := {z : Pt p S | ∀ γ ∈ N, ψ - 𝒞.d b ∈ 𝒞.null (z.comap (ρ γ))}
  have v := key Vᶜ fun z γ a => mt fun m δ b => by rw [act_act]; exact m _ (mul_mem a b)
  exact ⟨V, mem_nhdsWithin.2 ⟨_, v.isOpen_compl, fun m => m.2 le, fun _ m => by_contra fun n => m.1 ⟨m.2, n⟩⟩, V, le_rfl,
    key V fun z γ a m δ b => by simpa only [act_act, mul_inv_cancel_left] using m _ (mul_mem (inv_mem a) b), v, b, ch,
    fun z m => by simpa only [act_one] using m.2 1 (one_mem _)⟩

theorem fibre_surj (c : deRhamComplex.Closed (above f Z' {x}) k ψ) (inv : ∀ γ, deRhamComplex.Exact (above f Z' {x}) k (AlexanderSpanierDeRhamCochain.map (ρ γ) ψ - ψ)) :
    ∃ φ, deRhamComplex.Closed {x} k φ ∧ deRhamComplex.Exact (above f Z' {x}) k (ψ - AlexanderSpanierDeRhamCochain.map f φ) := by
  obtain ⟨α, m, q⟩ := h.lift _ x.bar (by rwa [x.of_bar])
  have key {Ω : Geo p} (β : S →ₐ[ℂ_[p]] Ω) (n : .of β ∈ above f Z' {x}) (i : x.Bar →ₐ[ℂ_[p]] Ω) (a : Pt.of i = .of (.id _ _)) (b : i.comp x.bar = β.comp f) :
      deRhamComplex.Exact {.of (.id _ _)} k (AlexanderSpanierDeRhamCochain.map i (AlexanderSpanierDeRhamCochain.map α ψ) - AlexanderSpanierDeRhamCochain.map β ψ) := by
    obtain ⟨γ, e, -⟩ := h.orbit Ω β (i.comp α) n.1 (by rw [← Pt.comap_of, a]; exact m) (by rw [AlgHom.comp_assoc, q, b])
    simpa only [map_sub, AlexanderSpanierDeRhamCochain.map_map, e] using (inv γ).map (proper_pt β (.of (.id _ _)) n)
  have n : .of α ∈ above f Z' {x} := ⟨m, (congrArg Pt.of q).trans x.of_bar⟩
  obtain ⟨φ, a, e⟩ := bar_surj (c.map (proper_pt α _ n)) fun σ => key α n _ (Pt.ext (x.norm_gal σ)) (by rw [q, x.isCover_bar.fix])
  have c := c.sub (a.map (f := f) ⟨fun _ m => m.2, fun V _ c =>
    (h.isProper.compact {x} (by simpa) isCompact_singleton).inter_right (c.isClosed.preimage (Pt.continuous_comap f))⟩)
  refine ⟨φ, a, fibre_exact h hx isSoft_deRham c fun y m => bar_inj (c.restrict ⟨{y}, isClosed_singleton, by simpa⟩) ?_⟩
  rw [← y.of_bar] at m
  obtain ⟨i, u, v⟩ := x.isCover_bar.lift _ (y.bar.comp f) m.2
  simpa only [map_sub, AlexanderSpanierDeRhamCochain.map_map, v, sub_sub_sub_cancel_left] using (e.map (proper_pt i (.of (.id _ _)) u)).sub (key _ m i u v)
end Desc
end ArtinSoluble.L.BerkovichSpaces

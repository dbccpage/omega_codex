import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part11
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Statement


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Filter Topology Module Matrix ProPGrothendieck.IR

theorem sd_of_atEveryPrime (fa : FormsOnDisc) (ta : TAAtEveryPrime) : StableLatticesLargeAtEveryPrime := fun p hp Y U g x oU sf e S c pl => ⟨0, fun n O _ h _ τ ⟨le, hO, cτ, sτ, lo⟩ _ E _ _ _ α ca _ si B B0 ks => by
  have o1 : IsOpen (O.subgroupOf U : Set U) := Subgroup.isOpen_of_mem_nhds _ (g := 1) ((eventually_all.2 fun i => ((continuous_apply i).comp (continuous_toAdd.comp pl.1)).continuousAt.eventually_mem
    (show Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) ∈ 𝓝 ((e 1).toAdd i) by rw [map_one]; exact Metric.closedBall_mem_nhds 0 (zpow_pos (Nat.cast_pos.2 hp.out.pos) _))).mono fun y v => (hO y).2 fun i =>
      Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (mem_closedBall_zero_iff.1 (v i))))
  have oO : IsOpen (O : Set Y.Q) := Subgroup.map_subgroupOf_eq_of_le le ▸ oU.isOpenMap_subtype_val _ o1
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen oO).isCompact
  obtain ⟨v, vB, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot B0
  obtain ⟨y₀, e₀⟩ := sτ (.ofAdd v)
  have := mt (lo y₀ (Subgroup.inclusion le y₀) rfl).2 (e₀ ▸ v0)
  push Not at this
  obtain ⟨ψ, k, gd, d₀, m₀, n₀⟩ := this
  have k1 : ∀ y, ψ (Subgroup.inclusion le y) = 1 := fun y => k y.2
  have cψ : Continuous ψ := IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun y => mem_of_superset ((o1.preimage (continuous_const_mul y⁻¹)).mem_nhds (by simp)) fun z v => show ψ z = ψ y by
    rw [← mul_inv_cancel_left y z, map_mul, show ψ (y⁻¹ * z) = 1 from k v, mul_one])
  have rk := ((ta p Y U g x oU sf).2.2.1 ψ cψ).2 gd.1
  have g2 := sf.1
  have : Module.Finite ℂ_[p] (ContinuousTwistedCocycles ψ) := Module.finite_of_finrank_pos (by omega)
  have nr : ∀ᶠ e in 𝓝 1, ∀ y, α e y * y⁻¹ ∈ O := by
    simpa using isCompact_univ.eventually_forall_of_forall_eventually (P := fun e y => α e y * y⁻¹ ∈ O) fun y _ => (ca.mul continuous_snd.inv).continuousAt.eventually_mem (oO.mem_nhds (by simp))
  obtain ⟨T, t1, t2, t3⟩ := mem_nhds_iff.1 (nr.and ks)
  obtain ⟨G, hG⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one t2 t3
  let W := ContinuousTwistedCocycles ψ ⊓ LinearMap.ker (LinearMap.funLeft ℂ_[p] ℂ_[p] fun y : {y : O // (τ y).toAdd ∈ B} => Subgroup.inclusion le y.1)
  have eW := (si ψ ⟨k, gd⟩ G.toOpenSubgroup W (Submodule.span_le.2 (Set.singleton_subset_iff.2 ⟨Submodule.subset_span ⟨cψ.sub continuous_const, fun u v => by simp; ring⟩, funext fun y => sub_eq_zero.2 (k1 _)⟩)) inf_le_left fun e o j hj d m => by
    obtain ⟨a1, a2⟩ := t1 (hG o)
    refine ⟨Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m.1).1.comp (continuous_induced_rng.2 (((ca.comp (.prodMk_right e)).comp continuous_subtype_val).congr fun y => (hj y).1.symm)), fun u v => ?_⟩, funext fun y => ?_⟩
    · rw [Function.comp, show j (u * v) = j u * j v from Subtype.ext (by simp [(hj _).1]), (continuous_and_cocycle_of_mem_Zc₂ m.1).2, (hj u).2]; rfl
    · have q : α e y.1 ∈ O := by simpa using mul_mem (a1 y.1) y.1.2
      exact (congrArg d (Subtype.ext (hj _).1)).trans (congrFun m.2 ⟨⟨_, q⟩, a2 y.1 _ rfl y.2⟩)).resolve_right fun q => n₀ (congrFun (q.ge m₀).2 ⟨y₀, e₀ ▸ vB⟩)
  let b := Module.finBasis ℤ_[p] B
  choose y hy using fun i => sτ (.ofAdd (b i).1)
  let Φ := LinearMap.funLeft ℂ_[p] ℂ_[p] (fun i => Subgroup.inclusion le (y i)) ∘ₗ (ContinuousTwistedCocycles ψ).subtype
  have l1 : (LinearMap.ker Φ).map (ContinuousTwistedCocycles ψ).subtype ≤ TwistedCoboundaries ψ := le_trans (by
    rintro _ ⟨d, m, rfl⟩
    obtain ⟨ξ, q⟩ := (fa p h O τ (d.1 ∘ Subgroup.inclusion le) cτ sτ).1.1 ⟨Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ d.2).1.comp (continuous_subtype_val.subtype_mk _), fun u v => by simp [(continuous_and_cocycle_of_mem_Zc₂ d.2).2, k1]⟩,
      fun z o => (lo z _ rfl).1 o ψ k gd _ d.2⟩
    refine ⟨d.2, funext fun z => (q z.1).trans ?_⟩
    rw [show zC p ∘ (τ z.1).toAdd = ∑ i, zC p (b.repr ⟨_, z.2⟩ i) • zC p ∘ (τ (y i)).toAdd from funext fun s => by
      simpa [hy, -Basis.sum_repr] using congrArg (fun w : B => zC p (w.1 s)) (b.sum_repr ⟨_, z.2⟩).symm, dotProduct_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, ← q]; exact smul_eq_zero_of_right _ (congrFun m i)) eW.le
  have : Module.Finite ℂ_[p] (TwistedCoboundaries ψ) := .span_singleton _ _
  have l2 := (Submodule.finrank_map_subtype_eq _ _).ge.trans ((Submodule.finrank_mono l1).trans (finrank_span_le_card _))
  have l3 := (LinearMap.range Φ).finrank_le.trans_eq (Module.finrank_fin_fun _)
  have := Φ.finrank_range_add_finrank_ker
  rw [Set.toFinset_singleton, Finset.card_singleton] at l2
  omega⟩

end ProPGrothendieck.MonodromyTensorLemmas.P

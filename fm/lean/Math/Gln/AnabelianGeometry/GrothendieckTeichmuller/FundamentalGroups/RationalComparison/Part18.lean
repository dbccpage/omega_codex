import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
noncomputable section
open Classical
namespace PadicSections.GrothendieckTeichmullerTheory
namespace R

private theorem isClosed_profiniteFundamentalGroup {Y : Type} [TopologicalSpace Y] (x : Y) : IsClosed (ProfiniteFundamentalGroup x : Set (G Y)) :=
  Subgroup.isClosed_topologicalClosure _

private theorem profinitePathMap_mem_profiniteFundamentalGroup {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) {x : Y} {g : G Y}
    (h : g ∈ ProfiniteFundamentalGroup x) : profinitePathMap f g ∈ ProfiniteFundamentalGroup (f x) := mem_Pi.2 (P.map f (mem_Pi.1 h))

private def PairedPathGroupHom (e : El) {K J S : Type} [Finite K] [Finite J] [TopologicalSpace S]
    (a : C(S, X K)) (b : C(S, X J)) : G S →* G (MM K) × G (MM J) :=
  MonoidHom.prod ((profinitePathMap (e.Wm K)).toMonoidHom.comp (profinitePathMap a).toMonoidHom)
    ((profinitePathMap (e.Wm J)).toMonoidHom.comp (profinitePathMap b).toMonoidHom)

private theorem pr_image_eq_map_pairedPathGroupHom (e : El) {K J S : Type} [Finite K] [Finite J] [TopologicalSpace S]
    (a : C(S, X K)) (b : C(S, X J)) (s : S) :
    e.pr a b '' (ProfiniteFundamentalGroup s : Set (G S)) = (((ProfiniteFundamentalGroup s).map (PairedPathGroupHom e a b) : Subgroup _) : Set _) :=
  by rw [Subgroup.coe_map]; rfl

private theorem continuous_pairedPathGroupHom (e : El) {K J S : Type} [Finite K] [Finite J] [TopologicalSpace S]
    (a : C(S, X K)) (b : C(S, X J)) : Continuous (PairedPathGroupHom e a b) :=
  ((profinitePathMap (e.Wm K)).continuous.comp (profinitePathMap a).continuous).prodMk ((profinitePathMap (e.Wm J)).continuous.comp (profinitePathMap b).continuous)

private theorem forget_Wm_eq_of_fst_eq (e : El) {K J : Type} [Finite K] [Finite J] (x : X K) (y : X J) (h : x.1.1 = y.1.1) :
    fg (Function.Embedding.inl : Fin 3 ↪ Fin 3 ⊕ K) (e.Wm K x) =
      fg (Function.Embedding.inl : Fin 3 ↪ Fin 3 ⊕ J) (e.Wm J y) := by
  obtain ⟨c, hc, hx⟩ := e.cov.rep K x
  obtain ⟨d, hd, hy⟩ := e.cov.rep J y
  rw [hx, hy, fg_mk, fg_mk]
  congr 1
  apply Subtype.ext
  funext k
  show c.1 (Sum.inl k) = d.1 (Sum.inl k)
  rw [hc, hd]
  simp [h]

theorem rc_n1 (l : BaseFacts) : N1 := by
  intro e K J S _ _ _ a b s hab
  rw [pr_image_eq_map_pairedPathGroupHom]
  set H := (ProfiniteFundamentalGroup s).map (PairedPathGroupHom e a b) with hH
  have hHc : IsClosed (H : Set (G (MM K) × G (MM J))) := by
    rw [hH, Subgroup.coe_map]
    exact ((isClosed_profiniteFundamentalGroup s).isCompact.image (continuous_pairedPathGroupHom e a b)).isClosed
  have hD : IsClosed {q : G (MM K) × G (MM J) | ∀ g ∈ (H : Set (G (MM K) × G (MM J))), q * g * q⁻¹ ∈ H ∧ q⁻¹ * g * q ∈ H} := by
    have : {q : G (MM K) × G (MM J) | ∀ g ∈ (H : Set (G (MM K) × G (MM J))), q * g * q⁻¹ ∈ H ∧ q⁻¹ * g * q ∈ H} =
        ⋂ g ∈ (H : Set (G (MM K) × G (MM J))), {q | q * g * q⁻¹ ∈ H ∧ q⁻¹ * g * q ∈ H} := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [this]
    exact isClosed_biInter fun g _ => (hHc.preimage (by fun_prop)).inter (hHc.preimage (by fun_prop))
  refine ⟨?_, ?_, ?_⟩
  · exact ((isClosed_profiniteFundamentalGroup _).preimage continuous_fst).inter (((isClosed_profiniteFundamentalGroup _).preimage continuous_snd).inter
      ((isClosed_eq ((profinitePathMap _).continuous.comp continuous_fst) ((profinitePathMap _).continuous.comp continuous_snd)).inter hD))
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := Subgroup.mem_map.1 hg
    refine ⟨profinitePathMap_mem_profiniteFundamentalGroup _ (profinitePathMap_mem_profiniteFundamentalGroup a hr), profinitePathMap_mem_profiniteFundamentalGroup _ (profinitePathMap_mem_profiniteFundamentalGroup b hr), ?_, fun g' hg' => ⟨?_, ?_⟩⟩
    · show profinitePathMap (fg .inl) (profinitePathMap (e.Wm K) (profinitePathMap a r)) = profinitePathMap (fg .inl) (profinitePathMap (e.Wm J) (profinitePathMap b r))
      simp only [← profinitePathMap_comp]
      exact congrArg (fun f => profinitePathMap f r) (ContinuousMap.ext fun z => forget_Wm_eq_of_fst_eq e (a z) (b z) (hab z))
    · exact H.mul_mem (H.mul_mem hg hg') (H.inv_mem hg)
    · exact H.mul_mem (H.mul_mem (H.inv_mem hg) hg') hg
  · intro h1 h2 q hq q' hq' h11
    obtain ⟨-, hq2, hqf, hqn⟩ := hq
    obtain ⟨-, hq2', hqf', hqn'⟩ := hq'
    have hy : q'.2⁻¹ * q.2 = 1 := by
      refine h2 _ ((ProfiniteFundamentalGroup _).mul_mem ((ProfiniteFundamentalGroup _).inv_mem hq2') hq2) ?_ ?_
      · rw [map_mul, map_inv, ← hqf', ← hqf, h11, inv_mul_cancel]
      · intro g hg
        have hm : q'⁻¹ * (q * g * q⁻¹) * q' * g⁻¹ ∈ H :=
          H.mul_mem (hqn' _ (hqn g hg).1).2 (H.inv_mem hg)
        have he : q'⁻¹ * (q * g * q⁻¹) * q' * g⁻¹ =
            (1, (q'.2⁻¹ * q.2) * g.2 * (q'.2⁻¹ * q.2)⁻¹ * g.2⁻¹) := by
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_mul, Prod.fst_inv, h11]; group
          · simp only [Prod.snd_mul, Prod.snd_inv]; group
        rw [he] at hm
        have e1 := h1 _ hm
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at e1
        exact e1
    exact Prod.ext h11 (inv_mul_eq_one.1 hy).symm

end R
end PadicSections.GrothendieckTeichmullerTheory

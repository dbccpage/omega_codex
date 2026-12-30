import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.SimpleUnderOpenSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part05
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part02


noncomputable section

namespace ProPGrothendieck.BigImage₂
open Matrix Module ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M Multiplicative
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)

theorem simpleUnderOpenSubgroups_of_premises_atEveryPrime (fk : ConeFrameCocyclesAtEveryPrime) (sg : NormalSubgroupSimpleOrScalarAtEveryPrime) (s2 : S.S2AtEveryPrime) (ys : CommonScalarOnFinitePointsAtEveryPrime) (w6 : W6AtEveryPrime) : SimpleUnderOpenSubgroupsAtEveryPrime := by
  intro p hp G _ _ _ W X kw g7 h2
  have h13 : 13 ≤ X.h := by omega
  have hd : (2 * X.U.g - 2) ^ 2 < 2 * (X.h - 2) ^ 2 := h2 ▸ lt_two_mul_self (pow_pos (by omega) 2)
  have nm := w6 p G W X (by omega)
  have ck : IsClosed (X.g.ker : Set G) := by convert isClosed_iInter fun a => isClosed_eq (X.ad a).1 (continuous_const (y := a)); ext; simp [LinearEquiv.ext_iff]
  have : CompactSpace X.g.ker := isCompact_iff_compactSpace.1 ck.isCompact
  have : MeasureValuedCocycles.Pf X.g.ker := {}
  have la := X.ak (T := fun k _ _ _ _ _ _ _ _ _ _ _ a _ _ => LinearIndependent k a) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l _ _ _ => l) (ni_of_genus_lt_atEveryPrime X fk (by omega))
  classical
  obtain ⟨m, m0, si⟩ := powersToOpenSubgroups_holds_atEveryPrime p X.U
  obtain ⟨cα, cτ, sτ, o4, -, hx, hρ, hd', -⟩ := X.ok
  have tk : ∀ e ∈ X.g.ker, ∀ y, X.τ (X.α e y) = X.τ y := fun e o y => toAdd.injective (by rw [(o4 y).2, show X.g e = 1 from o]; rfl)
  have pp : ActsThroughProP p (X.α.comp X.g.ker.subtype) := actsThroughProP_of_tendsto (fun y => cα.comp (continuous_subtype_val.prodMk continuous_const)) fun e => VirtuallySolubleAction.tendsto_aut_pow_apply (fun N o _ => X.U.pro ⟨N, o⟩) X.U.sf ⟨X.ca e, by simp, fun u _ => ⟨1, trivial, fun f c => by
    have : Nonempty (Fin X.h) := ⟨⟨0, by omega⟩⟩
    obtain ⟨ξ, o⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((la.span_eq_top_of_card_eq_finrank (by simp [h2, two_mul])).ge (Submodule.mem_top (x := f ∘ X.x)))
    rw [cocycle_ext_generators_atEveryPrime hx (χ := 1) (c := f) (c' := fun y => ∑ i, ξ i * zC p ((X.τ y).toAdd i)) (Submodule.subset_span ⟨continuousOn_univ.1 c.2.1, fun a b => (c.2.2.2 a trivial b trivial).2⟩)
      (Submodule.subset_span ⟨by have := continuous_padicInt_to_padicComplex₆ (p := p); fun_prop, by simp [mul_add, Finset.sum_add_distrib]⟩) (o ▸ funext fun l => by simp [FdAtEveryPrime.a])]
    simp [tk _ e.2]⟩⟩
  refine (sg p G W X (.normalClosure ((· ^ m) '' X.g.ker)) inferInstance (Subgroup.normalClosure_le_normal (Set.image_subset_iff.2 fun e o => pow_mem o m)) hd nm).elim
    (Exists.imp fun T => And.imp_right fun h ψ c k t O F f1 f2 f3 => si X.g.ker (X.α.comp X.g.ker.subtype) (cα.comp (continuous_subtype_val.prodMap continuous_id)) pp ψ c (fun F f1 f2 f3 => h ψ c k t F f1 f2 fun e o _ => ?_) (O.comap X.g.ker.subtype continuous_subtype_val) F f1 f2 fun e o => f3 e ⟨e.2, o⟩) fun h => ?_
  · have q : ∀ e ∈ X.g.ker, ψ ∘ X.α e = ψ := fun e o => funext fun y => by
      rw [Function.comp, ← mul_inv_cancel_left y (X.α e y), map_mul, k (y⁻¹ * X.α e y) (by simp [tk e o])]; simp
    have r : ∀ e ∈ X.g.ker, ∀ c ∈ F, c ∘ X.α (e ^ m) ∈ F := fun e o => f3 _ ⟨⟨e, o⟩, q e o, rfl⟩ (q _ (pow_mem o m))
    have s : ∀ e ∈ Group.conjugatesOfSet ((· ^ m) '' (X.g.ker : Set G)), ∃ a ∈ X.g.ker, e = a ^ m := fun e o => by
      obtain ⟨_, ⟨a, u, rfl⟩, v⟩ := Group.mem_conjugatesOfSet_iff.1 o
      obtain ⟨b, rfl⟩ := isConj_iff.1 v
      exact ⟨_, X.g.normal_ker.conj_mem a u b, conj_pow.symm⟩
    refine Subgroup.closure_induction'' (p := fun e _ => ∀ c ∈ F, c ∘ X.α e ∈ F) (fun e o => let ⟨a, u, v⟩ := s e o; v ▸ r a u) (fun e o => let ⟨a, u, v⟩ := s e o; by rw [v, ← inv_pow]; exact r _ (inv_mem u))
      (by simp) (fun a b _ _ u v c z => by rw [map_mul]; exact v _ (u c z)) o
  have g2 := X.U.sf.1
  let ε : Fin (2 * X.U.g - 2 + 2) ≃ Fin X.U.g ⊕ Fin X.U.g := (finCongr (by omega)).trans finSumFinEquiv.symm
  have op : ∀ ψ ∈ S.DiscFiniteOrderPoints X.τ, IsOpen (ψ.ker : Set X.U.Q) ∧ X.τ.ker ≤ ψ.ker := fun ψ ⟨n, u⟩ => ⟨ψ.ker.isOpen_of_mem_nhds (g := 1) ((Filter.eventually_all.2 fun i => ((continuous_apply i).comp (continuous_toAdd.comp cτ)).continuousAt.eventually_mem
    (show Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) ∈ nhds ((X.τ 1).toAdd i) by rw [map_one]; exact Metric.closedBall_mem_nhds 0 (zpow_pos (Nat.cast_pos.2 hp.out.pos) _))).mono fun y v => u y fun i =>
      Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (mem_closedBall_zero_iff.1 (v i)))), fun y o => u y fun i => by simp [show X.τ y = 1 from o]⟩
  have lc : ∀ ψ ∈ S.DiscFiniteOrderPoints X.τ, ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p X.U.Q := fun ψ o => (IsLocallyConstant.iff_eventually_eq _).2 fun y => Filter.mem_of_superset (((op ψ o).1.preimage (continuous_const_mul y⁻¹)).mem_nhds (by simp)) fun z v => show ψ z = ψ y by
    rw [← mul_inv_cancel_left y z, map_mul, show ψ (y⁻¹ * z) = 1 from v, mul_one]
  obtain ⟨ψ, d, n1, g, e, z⟩ := s2 p X.U.Q X.h _ X.τ (X.x ∘ ε) X.U.odd h13 (by omega) cτ sτ (mem_closed_subgroup_of_generators_mem₆_atEveryPrime X.U (Subgroup.closure _).topologicalClosure (Subgroup.isClosed_topologicalClosure _) fun i =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨ε.symm i, by simp [hx]⟩)) (fun ψ o => by
      obtain ⟨-, f2, -, f4, -⟩ := fk p G W X
      obtain ⟨ev, tq, e⟩ := (f2 ψ).1 o
      have b := (f4 ev tq).2
      rw [← e] at b
      let L := LinearMap.funLeft ℂ_[p] ℂ_[p] X.x ∘ₗ (ContinuousTwistedCocycles ψ).subtype
      have u : ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ X.x = 0 → c = 0 := fun c m e => ((b 0).1 (dotProduct_zero _)).unique ⟨m, e⟩ ⟨zero_mem _, rfl⟩
      have rk := (LinearMap.finrank_range_of_inj (f := L) ((injective_iff_map_eq_zero _).2 fun c e => Subtype.ext (u _ c.2 e))).symm
      have cd : finrank ℂ_[p] (Fin X.U.g ⊕ Fin X.U.g → ℂ_[p]) = 2 * X.U.g - 2 + 2 := by simp; omega
      split_ifs with q
      · have r0 : ev ∘ X.ρ = 0 := funext fun i => by simpa [hρ, sub_eq_zero] using DFunLike.congr_fun (e.symm.trans q) (X.x i)
        have d0 : ev ∘ X.d = 0 := funext fun i => by simp [hd', RingHom.map_vecMul, r0]
        rw [rk, LinearMap.range_eq_top.2 fun w => let ⟨c, k⟩ := ((b w).1 (by rw [d0, zero_dotProduct])).exists; ⟨⟨c, k.1⟩, k.2⟩, finrank_top, cd]
      obtain ⟨ev, -, -, -, d0, b, -⟩ := exists_point_cocycle_action_atEveryPrime X fk ψ (lc ψ o) (op ψ o).2 q
      have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := dotProductBilin ℂ_[p] ℂ_[p] (ev ∘ X.d)) fun z => d0 (dotProduct_eq_zero_iff.1 (LinearMap.congr_fun z))
      rw [cd, show LinearMap.ker (dotProductBilin ℂ_[p] ℂ_[p] (ev ∘ X.d)) = LinearMap.range L from Submodule.ext fun w => (b w).trans ⟨fun ⟨c, k, j⟩ => ⟨⟨c, k⟩, j⟩, fun ⟨c, j⟩ => ⟨c.1, c.2, j⟩⟩] at this
      omega) G X.α m m0 cα (fun g y o => toAdd.injective (by simp [(o4 y).2, o])) fun T t => by
    obtain ⟨g, c, u, v⟩ := ys p X.U G X.α cα kw (insert 1 T) ((Finset.forall_mem_insert _ _ _).2 ⟨by simp, fun ψ o => (op ψ (t o)).1⟩)
    exact ⟨g, c, u, v _ (Finset.mem_insert_self _ _), fun ψ o => ⟨_, v ψ (Finset.mem_insert_of_mem o)⟩⟩
  obtain ⟨a, k⟩ := h ψ (lc ψ d) (op ψ d).2 n1 _ (Subgroup.subset_normalClosure ⟨g, LinearEquiv.ext fun v => let ⟨y, j⟩ := sτ (ofAdd v); by simpa [j] using ((o4 y).2 g).symm.trans (congrArg toAdd (congrFun e y)), rfl⟩)
  exact let ⟨c, u, v⟩ := z a; (v (k c u)).elim

end ProPGrothendieck.BigImage₂

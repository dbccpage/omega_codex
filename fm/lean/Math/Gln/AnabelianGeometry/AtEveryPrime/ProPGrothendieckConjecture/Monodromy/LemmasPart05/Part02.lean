import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part02
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part06
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Defs


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.M
open Matrix Module ProPGrothendieck.MonodromyTensorLemmas.D Multiplicative
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)

def CommonScalarOnFinitePointsAtEveryPrime : Prop := SO.ForallSurfaceGroupsAtEveryPrime fun p _ Y => ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] (α : G →* MulAut Y.Q), (Continuous fun z : G × Y.Q => α z.1 z.2) → Kw p α → ∀ T : Finset (Y.Q →* ℂ_[p]), (∀ ψ ∈ T, IsOpen (ψ.ker : Set Y.Q)) →
  ∃ (g : G) (c : ℤ_[p]ˣ), ¬ IsOfFinOrder c ∧ ∀ ψ ∈ T, S.IsScalarOnSimpleParts ψ α g (algebraMap ℚ_[p] ℂ_[p] c.1)

theorem simpleAtGeneralPoints_of_lemmas_atEveryPrime (fk : ConeFrameCocyclesAtEveryPrime) (sg : NormalSubgroupSimpleOrScalarAtEveryPrime) (s2 : S.S2AtEveryPrime) (ys : CommonScalarOnFinitePointsAtEveryPrime) : SimpleAtGeneralPointsAtEveryPrime := by
  intro p hp G _ _ _ W X kw pp h13 hd nm
  classical
  obtain ⟨m, m0, si⟩ := powersToOpenSubgroups_holds_atEveryPrime p X.U
  obtain ⟨cα, cτ, sτ, o4, -, hx, hρ, hd', -⟩ := X.ok
  have tk : ∀ e ∈ X.g.ker, ∀ y, X.τ (X.α e y) = X.τ y := fun e o y => toAdd.injective (by rw [(o4 y).2, show X.g e = 1 from o]; rfl)
  refine (sg p G W X (.normalClosure ((· ^ m) '' X.g.ker)) inferInstance (Subgroup.normalClosure_le_normal (Set.image_subset_iff.2 fun e o => pow_mem o m)) hd nm).elim
    (Exists.imp fun T => And.imp_right fun h ψ c k t => si G X.α cα pp ψ c fun F f1 f2 f3 => h ψ c k t F f1 f2 fun e o _ => ?_) fun h => ?_
  · have q : ∀ e ∈ X.g.ker, ψ ∘ X.α e = ψ := fun e o => funext fun y => by
      rw [Function.comp, ← mul_inv_cancel_left y (X.α e y), map_mul, k (y⁻¹ * X.α e y) (by simp [tk e o])]; simp
    have r : ∀ e ∈ X.g.ker, ∀ c ∈ F, c ∘ X.α (e ^ m) ∈ F := fun e o => f3 _ ⟨e, q e o, rfl⟩ (q _ (pow_mem o m))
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

end ProPGrothendieck.MonodromyTensorLemmas.M

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SurfaceGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.PowersInSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CyclotomicCharacter.InfiniteOrderOnInertia

noncomputable section
namespace ProPGrothendieck.SO.GeometricImageExamples
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
open Multiplicative Topology Filter
def ExistsCompactFiniteMultiplierGroup : Prop := ForallSurfaceGroups fun p _ Y => ∃ G : Subgroup (MulAut Y.Q), IsCompactOverInner G ∧ (In Y).relIndex G = 0 ∧ (∀ k ∈ G, ∀ u, HasMultiplier₂ k u → IsOfFinOrder u) ∧ ∃ x, HoldsForPowersOnAllLayers p G x
def SurfaceAutomorphismExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), p ≠ 2 → 2 ≤ r → ∃ (Y : ClosedProPSurfaceGroup p) (s : MulAut Y.Q) (q : _), Y.g = r ∧ HasMultiplier₂ s q ∧ ¬ IsOfFinOrder q ∧ ∀ t ∈ In Y, HasMultiplier₂ t 1 ∧ s * t * s⁻¹ * t⁻¹ ∈ In Y
variable {p : ℕ} [hp : Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
theorem exists_continuous_hom_prescribed_generators (α β : Fin Y.g → ℤ_[p]) : ∃ l : Y.Q →* Multiplicative ℤ_[p], Continuous l ∧ (∀ i, (l (Y.a i)).toAdd = α i) ∧ ∀ i, (l (Y.b i)).toAdd = β i := FinitelyGeneratedFields.et_ex Y.sf α β
theorem exists_continuous_twist_action (o : Fin Y.g) : ∃ τ : (Subgroup.zpowers (Y.a o)).topologicalClosure →* MulAut Y.Q, (Continuous fun z : _ × Y.Q => τ z.1 z.2) ∧ ∀ z, τ z ∘ Y.a = Y.a ∧ τ z ∘ Y.b = Function.update Y.b o (Y.b o * z) := by
  have cl : ∀ {D : Subgroup Y.Q}, IsClosed (D : Set Y.Q) → Y.a o ∈ D → ∀ z : (Subgroup.zpowers (Y.a o)).topologicalClosure, z.1 ∈ D := fun c m z => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 m) c z.2
  have r : ∀ z : (Subgroup.zpowers (Y.a o)).topologicalClosure, rel Y.a (Function.update Y.b o (Y.b o * z)) = 1 := fun z => by
    have c := Subgroup.mem_centralizer_singleton_iff.1 (cl (Set.isClosed_centralizer _) (Subgroup.mem_centralizer_singleton_iff.2 rfl) z)
    rw [← Y.sf.2.1, rel, rel]; congr 2; ext i
    by_cases e : i = o
    · rw [e, Function.update_self, mul_inv_rev, show Y.a o * (Y.b o * z) * (Y.a o)⁻¹ * (z.1⁻¹ * (Y.b o)⁻¹) = Y.a o * Y.b o * z * (z * Y.a o)⁻¹ * (Y.b o)⁻¹ by group, c]; group
    · rw [Function.update_of_ne e]
  choose t ht ut using fun z => HyperbolicCurves.existsUnique_hom_of_isProPSurfaceGroup Y.pro Y.sf _ _ (r z)
  have ta := fun z i => congrFun (ht z).2 (.inl i)
  have tb := fun z i => congrFun (ht z).2 (.inr i)
  simp only [Function.comp, Sum.elim_inl, Sum.elim_inr] at ta tb
  let T : _ →* Monoid.End Y.Q := ⟨⟨t, (ut 1 (.id _) ⟨continuous_id, by simp⟩).symm⟩, fun z w => (ut _ ((t z).comp (t w)) ⟨(ht z).1.comp (ht w).1, funext (by
    rintro (i | i)
    · simp [ta]
    by_cases e : i = o
    · simp [tb, e, show t z w = w from cl (D := (t z).eqLocus (.id _)) (isClosed_eq (ht z).1 continuous_id) (ta z o) w, mul_assoc]
    · simp [tb, e])⟩).symm⟩
  refine ⟨.mk' (fun z => MonoidHom.toMulEquiv (T z) (T z⁻¹) ((T.map_mul _ _).symm.trans (by simp; rfl)) ((T.map_mul _ _).symm.trans (by simp; rfl))) fun z w => MulEquiv.ext fun y => DFunLike.congr_fun (F := Y.Q →* Y.Q) (T.map_mul z w) y,
    continuous_iff_continuousAt.2 fun x W m => Filter.mem_map.2 ?_, fun z => ⟨funext (ta z), funext (tb z)⟩⟩
  obtain ⟨V, l, v, m⟩ := mem_nhds_iff.1 m
  obtain ⟨N, cN, s⟩ := C.exists_Cr_subset_of_isOpen Y (v.preimage (continuous_const_mul (t x.1 x.2))) (show t x.1 x.2 * 1 ∈ V by rw [mul_one]; exact m)
  have := C.normal_of_Cr cN
  have := N.quotient_finite_of_isOpen cN.1
  have := QuotientGroup.discreteTopology cN.1
  have lc := (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk (N := N))
  filter_upwards [(lc.comp_continuous (continuous_subtype_val.comp continuous_fst)).eventually_eq x, (lc.comp_continuous ((ht x.1).1.comp continuous_snd)).eventually_eq x] with y a b
  have : (QuotientGroup.mk' N).comp (t y.1) = (QuotientGroup.mk' N).comp (t x.1) := (HyperbolicCurves.existsUnique_hom_of_isProPSurfaceGroup (G := Y.Q ⧸ N) (fun U => (IsPGroup.iff_card.2 (Y.pro ⟨N, cN.1⟩)).index U.toSubgroup) Y.sf (QuotientGroup.mk' N ∘ Y.a) (QuotientGroup.mk' N ∘ Function.update Y.b o (Y.b o * x.1))
    ((ProSigmaSurfaceGroups.rel_comp_map _ _ _).trans (by rw [r, map_one]))).unique ⟨lc.continuous.comp (ht _).1, funext (by
      rintro (i | i)
      · simp [ta]
      by_cases e : i = o <;> simp [tb, e, show (y.1.1 : Y.Q ⧸ N) = x.1.1 from a])⟩ ⟨lc.continuous.comp (ht _).1, funext (by rintro (i | i) <;> simp [ta, tb])⟩
  exact l (show t y.1 y.2 ∈ V by simpa using s (QuotientGroup.eq.1 ((DFunLike.congr_fun this y.2).trans b).symm))
theorem existsCompactFiniteMultiplierGroup_holds : ExistsCompactFiniteMultiplierGroup := by
  intro p hp Y
  obtain ⟨o⟩ : Nonempty (Fin Y.g) := ⟨⟨0, by have := Y.sf.1; omega⟩⟩
  obtain ⟨τ, c, h⟩ := exists_continuous_twist_action Y o
  obtain ⟨l, cl, la, lb⟩ := exists_continuous_hom_prescribed_generators Y (Pi.single o 1) 0
  obtain ⟨m, cm, ma, mb⟩ := exists_continuous_hom_prescribed_generators Y 0 (Pi.single o 1)
  have := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure (Subgroup.zpowers (Y.a o))).isCompact
  let : TopologicalSpace (Y.Q ⋊[τ] _) := .induced SemidirectProduct.equivProd inferInstance
  have i : IsInducing (SemidirectProduct.equivProd (φ := τ)) := ⟨rfl⟩
  have c1 : Continuous (SemidirectProduct.left (φ := τ)) := continuous_fst.comp i.continuous
  have c2 : Continuous (SemidirectProduct.right (φ := τ)) := continuous_snd.comp i.continuous
  have : IsTopologicalGroup (Y.Q ⋊[τ] _) :=
    { continuous_mul := i.continuous_iff.2 ((c1.fst'.mul (c.comp (c2.fst'.prodMk c1.snd'))).prodMk (c2.fst'.mul c2.snd'))
      continuous_inv := i.continuous_iff.2 ((c.comp (c2.inv.prodMk c1.inv)).prodMk c2.inv) }
  have : CompactSpace (Y.Q ⋊[τ] _) := (SemidirectProduct.equivProd.toHomeomorphOfIsInducing i).symm.compactSpace
  have ct := fun z => c.comp (Continuous.prodMk_right z)
  let κ : Y.Q ⋊[τ] _ →* MulAut Y.Q := SemidirectProduct.lift conj τ fun z => MonoidHom.ext fun q => MulEquiv.ext fun y => by simp
  have hm : ∀ e, HasMultiplier₂ (κ e) (1 * 1) := fun e => C.multiplier_Hm_mul (C.hasMultiplier_conj_one e.left) ⟨ct _, fun f g cf cg => by
    have : (f (Y.a o)).toAdd * (g e.right).toAdd = (f e.right).toAdd * (g (Y.a o)).toAdd := closure_minimal (t := {z | (f (Y.a o)).toAdd * (g z).toAdd = (f z).toAdd * (g (Y.a o)).toAdd})
      (by rintro _ ⟨n, rfl⟩; simp; ring) (isClosed_eq (by fun_prop) (by fun_prop)) e.right.2
    rw [(h _).1, (h _).2, Units.val_one, one_mul, om, om]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases q : i = o
    · simp only [q, Function.update_self, map_mul, toAdd_mul]; linear_combination this
    · rw [Function.update_of_ne q]⟩
  refine ⟨κ.range, ⟨by rintro _ ⟨q, rfl⟩; exact ⟨.inl q, SemidirectProduct.lift_inl ..⟩, _, _, _, ‹_›, ‹_›, κ, (c1.fst'.mul (c.comp (c2.fst'.prodMk continuous_snd))).mul c1.fst'.inv, rfl⟩, by_contra fun n => ?_, ?_, Y.a o,
    fun q => by simpa [q] using la o, fun O n cO mO => ?_⟩
  · obtain ⟨k, k0, -, ⟨q, e⟩, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero n (a := τ ⟨_, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩) ⟨.inr _, SemidirectProduct.lift_inr ..⟩
    rw [← map_pow] at e
    simpa [la, lb, k0.ne'] using congrArg (fun y => (l y).toAdd) ((DFunLike.congr_fun e (Y.b o)).trans (congrFun (h _).2 o)).symm
  · rintro _ ⟨e, rfl⟩ u q
    have := (q.2 l m cl cm).symm.trans ((hm e).2 l m cl cm)
    rw [show u = 1 by simpa [om, la, lb, ma, mb, Pi.single_apply] using this]; exact .one
  let H : Subgroup (Y.Q ⋊[τ] _) := ⟨⟨⟨{e | e.left ∈ O}, fun a b => mul_mem a (cO.2 _ (ct _) _ b)⟩, one_mem O⟩, fun a => cO.2 _ (ct _) _ (inv_mem a)⟩
  refine ⟨H.map κ, H.map_le_range κ, ?_, ?_⟩
  · have := (H ⊔ κ.ker).quotient_finite_of_isOpen (Subgroup.isOpen_mono le_sup_left (cO.1.preimage c1))
    rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map, top_sup_eq, Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite
  rintro _ ⟨e, q, rfl⟩
  refine ⟨(C.Ke_of_Cr cO (hm e).1).2, fun f g a b => ?_⟩
  have : κ e (Y.a o ^ n) = conj e.left (Y.a o ^ n) := congrArg (conj e.left) ((map_pow (τ e.right) _ _).trans (congrArg (· ^ n) (congrFun (h e.right).1 o)))
  rw [this, show g (conj e.left _) = _ from congrFun (C.form_comp_conj b q) _, show f (conj e.left _) = _ from congrFun (C.form_comp_conj a q) _]
theorem mc_holds : SurfaceAutomorphismExample := by
  intro p _ r o h
  obtain ⟨Y, Z, e, x, -, k, -⟩ := (ProPGrothendieck.SurfaceActionWeightCriterion.weightCriterion_me_holds p r o h).2
  obtain ⟨_, ⟨s, rfl⟩, -, n⟩ := ProPGrothendieck.IR.exists_inertia_not_isOfFinOrder_cyclotomicChar o (x.2.mem_nhds (one_mem _))
  refine ⟨Y, Z.κ s, _, e, F.hm_ch_of_h2 (k s), n, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact ⟨C.hasMultiplier_conj_one q, Z.κ s q * q⁻¹, MulEquiv.ext fun y => by simp [mul_assoc]⟩
end ProPGrothendieck.SO.GeometricImageExamples

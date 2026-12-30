import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Splitting.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Lemmas

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
def IrreducibleImpliesNotSoluble : Prop := SO.ForallSurfaceGroups fun p _ Y => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun E _ _ κ => (∀ V : OpenSubgroup E, IrreducibleOnCofinalLayers p {k | ∃ e ∈ V, ∃ q : Y.Q, k = ⇑(MulAut.conj q * κ e)}) → NotSolubleOnSomeLayer p κ.range
theorem gl_mono₂ {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G G' : Set (Q → Q)} (h : G ⊆ G') (s : IrreducibleOnCofinalLayers p G) : IrreducibleOnCofinalLayers p G' := fun U =>
  let ⟨O, a, b, ψ, c, d, e⟩ := s U; ⟨O, a, b, ψ, c, d, fun W x y z => e W x y fun k ⟨⟨f, g, i⟩, j⟩ => z k ⟨⟨f, h g, i⟩, j⟩⟩
theorem irreducibleImpliesNotSoluble_of_lemmas (ns : ProPGrothendieck.VirtuallySolubleAction.SolubleNormalSubgroupFinite) (inn : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ¬ IrreducibleOnCofinalLayers p (cs (MulAut.conj : Q →* _).range)) (sm : SO.ForallSurfaceGroups fun p _ Y => ∃ N : OpenSubgroup Y.Q, ∀ k : MulAut Y.Q, Continuous k → (∀ x, x⁻¹ * k x ∈ N) → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) : IrreducibleImpliesNotSoluble := by
  intro p _ Y E _ _ _ κ c i gl
  have as {T} (t : IR.ForallSurfaceGroupAutomorphisms T) : T p Y.Q MulAut.conj.range := t p Y.Q Y.g Y.a Y.b _ Y.odd (proP_surfaceGroup Y) Y.sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨IsTopologicalGroup.continuous_conj q, fun l m _ _ => by simp [om]⟩)
  have c1 : ∀ e, Continuous (κ e) := fun e => c.comp (.prodMk_right e)
  by_contra v
  obtain ⟨N, hN⟩ := sm p Y
  obtain ⟨W, a, o, m⟩ := mem_nhds_iff.1 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e q => q⁻¹ * κ e q ∈ N) fun q _ => ((continuous_snd.inv.mul c).tendsto' _ 1 (by simp)).eventually_mem N.mem_nhds_one)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  let R := MulAut.conj.range.comap κ ⊔ V.toSubgroup
  have oR : IsOpen (R : Set E) := Subgroup.isOpen_mono le_sup_right V.isOpen
  have := isCompact_iff_compactSpace.1 (R.isClosed_of_isOpen oR).isCompact
  have i' : MulAut.conj.range ≤ (κ.comp R.subtype).range := fun k m => (i m).elim fun e o => ⟨⟨e, Subgroup.mem_sup_left (Subgroup.mem_comap.2 (o.symm ▸ m))⟩, o⟩
  have le : (κ.comp R.subtype).range ≤ κ.range := by rintro _ ⟨e, rfl⟩; exact ⟨_, rfl⟩
  have f := as ns R (κ.comp R.subtype) (c.comp (continuous_subtype_val.prodMap continuous_id)) (fun g => by
    obtain ⟨y, ⟨q, e⟩, u, m, w⟩ := Subgroup.mem_sup_of_normal_right.1 g.2
    refine ⟨c1 _, fun _ => .rfl, fun x _ => ?_⟩
    obtain ⟨v, -, k⟩ := (hN _ (c1 u) fun x => a (hV m) x trivial).2.2 x trivial
    refine ⟨v, trivial, fun f z => ?_⟩
    have a := (z.2.2.2 (q * κ u x * q⁻¹) trivial q trivial).2
    have b := (z.2.2.2 q trivial (κ u x) trivial).2
    rw [inv_mul_cancel_right, b, k f z] at a
    rw [show κ.comp R.subtype g = _ from (congrArg κ w.symm).trans (map_mul ..), ← e, MulAut.mul_apply, MulAut.conj_apply]
    simp only [Pi.one_apply] at a
    linear_combination -a) _ le_rfl i' Subgroup.le_normalizer (gl_mono₂ (by rintro _ ⟨e, m, q, rfl⟩; exact ⟨_, mul_mem (i' ⟨q, rfl⟩) ⟨⟨e, m⟩, rfl⟩, rfl⟩) (gl ⟨R, oR⟩)) fun O o => by
    obtain ⟨K, a, d, b, e⟩ := not_not.1 fun n => v ⟨O, o, n⟩
    exact ⟨K ⊓ _, inf_le_right, d, by rw [Subgroup.inf_relIndex_right]; exact mt (Subgroup.relIndex_eq_zero_of_le_right le) b, fun k m => e k (derived_le_derived_of_le₂ inf_le_left le_rfl m)⟩
  obtain ⟨H, h1, h2⟩ := SO.FiniteOrbits₃.k_C c ⊤
  obtain rfl : H = MulAut.conj.range.comap κ := Subgroup.ext fun e => (h2 e).trans (exists_congr fun q => ⟨fun o => MulEquiv.ext fun x => (o x trivial).symm, fun o x _ => o ▸ rfl⟩)
  have := R.quotient_finite_of_isOpen oR
  refine as inn (gl_mono₂ ?_ (gl ⟨MulAut.conj.range.comap κ, Subgroup.isOpen_of_mem_nhds _ ((h1.2 ?_).mono fun e => (h2 e).2)⟩))
  · rintro _ ⟨e, m, q, rfl⟩; exact ⟨_, mul_mem ⟨q, rfl⟩ m, rfl⟩
  rw [← Subgroup.relIndex_mul_index (le_sup_left : _ ≤ R), Subgroup.relIndex_comap]
  exact mul_ne_zero (by rwa [MonoidHom.range_comp, R.range_subtype] at f) R.index_ne_zero_of_finite
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve

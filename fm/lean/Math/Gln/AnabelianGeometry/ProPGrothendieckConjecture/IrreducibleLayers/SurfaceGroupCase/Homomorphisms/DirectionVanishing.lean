import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Homomorphisms.CommonKernel

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C Multiplicative
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {G : Subgroup X.E} {O U : Subgroup X.Q}
theorem zd_fr (uv : UV) (hU : IsOpen (U : Set X.Q)) : ∃ V ≤ U, IsOpen (V : Set X.Q) ∧ ∀ f : X.Q → ZMod p, IsZeroExtendedHom U f → ∀ y ∈ V, f y = 0 := by
  obtain ⟨n, x, χ, -, sf, -⟩ := exists_Uv_of_UV_of_isOpen uv U hU
  let t (f : {f : X.Q → ZMod p // IsZeroExtendedHom U f}) : U →* Multiplicative (ZMod p) := .mk' (fun x => ofAdd (f.1 x)) fun u v => congrArg ofAdd (f.2.2.2 _ u.2 _ v.2)
  have lc : ∀ f, IsLocallyConstant (t f) := fun f => (IsLocallyConstant.iff_continuous _).2 (continuous_ofAdd.comp (f.2.1.comp continuous_subtype_val))
  have : Finite {f : X.Q → ZMod p // IsZeroExtendedHom U f} := by
    refine Finite.of_injective (fun f => t f ∘ x) fun f g e => Subtype.ext (funext fun y => ?_)
    by_cases m : y ∈ U
    · have := (sf.2.2 (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp)) (t f ∘ x ∘ .inl) (t f ∘ x ∘ .inr) (by simp [rel])).unique (y₁ := t f) (y₂ := t g)
        ⟨lc f, rfl, rfl⟩ ⟨lc g, (congrArg (· ∘ Sum.inl) e).symm, (congrArg (· ∘ Sum.inr) e).symm⟩
      exact DFunLike.congr_fun this ⟨y, m⟩
    · rw [f.2.2.1 y m, g.2.2.1 y m]
  refine ⟨(⨅ f, (t f).ker).map U.subtype, Subgroup.map_subtype_le _, hU.isOpenMap_subtype_val _ ?_, ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun f => (lc f).isOpen_fiber 1
  · rintro f hf _ ⟨y, hy, rfl⟩
    exact Subgroup.mem_iInf.1 hy ⟨f, hf⟩
theorem zd_ind (l : X.F) : (O : Set X.Q).indicator l = subgroupIndicator O * l := funext fun y => by
  by_cases m : y ∈ O
  · rw [Set.indicator_of_mem m, Pi.mul_apply, subgroupIndicator_of_mem m, one_mul]
  · rw [Set.indicator_of_notMem m, Pi.mul_apply, subgroupIndicator_of_notMem m, zero_mul]
theorem zd_res (o : IsOpen (O : Set X.Q)) (le : O ≤ U) {l : X.F} (h : IsZeroExtendedHom U l) : IsZeroExtendedHom O (subgroupIndicator O * l) :=
  ⟨(subgroupIndicator_locallyConstant o).1.continuous.mul h.1, fun x m => by rw [Pi.mul_apply, subgroupIndicator_of_notMem m, zero_mul], fun x a y b => by
    simp only [Pi.mul_apply, subgroupIndicator_of_mem a, subgroupIndicator_of_mem b, subgroupIndicator_of_mem (O.mul_mem a b), one_mul, h.2.2 x (le a) y (le b)]⟩
theorem isTraceRatioConstantAlong_of_indicator_mul {S : Set (X.Q → X.Q)} {R} {l : X.F} (h : IsTraceRatioConstantAlong p S O R (subgroupIndicator O * l)) : IsTraceRatioConstantAlong p S O R l := fun ψ a b c d =>
  h ψ a b c fun y => by rw [Pi.mul_apply, subgroupIndicator_of_mem y.2, one_mul, d y]
theorem zd_core (uv : UV) (kl : SurfaceDirectionsInSeriesRing) (tt : TT) (hj : X.j.range ≤ G) (hk : G ≤ X.χ.ker) (gl : IrreducibleOnCofinalLayers p (ka G)) (hU : IsOpen (U : Set X.Q)) {l : X.F} (hl : IsZeroExtendedHom U l)
    (h : ∀ O ≤ U, IsOpenCharacteristicSubgroup O → ∀ y : O, IsTraceRatioConstantAlong p (ka G) O (IsFiniteOrderCharNontrivialAt p y) l) : l = 0 := by
  obtain ⟨V, v1, v2, v3⟩ := zd_fr uv hU
  obtain ⟨O, o1, o2, o3⟩ := exists_irreducible_layer_le gl V v2
  obtain ⟨n, x, χ, hx⟩ := exists_Uv_of_UV_of_isOpen uv O o2.1
  let i : Fin n ⊕ Fin n := .inl ⟨0, lt_of_lt_of_le two_pos hx.2.1.1⟩
  refine as_tt tt hj hk O U l o2 o3 (o1.trans v1) (fun f a y b => v3 f a y (o1 b)) hl
    ((layer_statement_on_frame kl hj hk o2 hx (x i) l ?_ (zd_ind l ▸ zd_res o2.1 (o1.trans v1) hl)).1.1 (h O (o1.trans v1) o2 _))
  rw [hx.2.2.2, Ne, add_eq_left]
  intro e
  simpa using congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) e
theorem zd_of (uv : UV) (kl : SurfaceDirectionsInSeriesRing) (tt : TT) (j1 : J1) : CommutingOperatorKillsHomology := by
  intro p _ X G c1 c2 c3 gl w ν T0 nt cm o0 U f hU hf
  obtain ⟨T, t, o, e⟩ := exists_isCompatibleOperator_isInducedOperator openImage_an_holds inducedOperatorExists_holds (cm_of openImage_an_holds layerCohomology_holds) hU nt
  rw [e T0 o0 2 f (polynomial_two_of_isOpen_of_isZeroExtendedHom hU hf)]
  refine zd_core uv kl tt c2 c3 gl hU (isZeroExtendedHom_apply_of_isCompatibleOperator hU t hf) fun O le cr y => isTraceRatioConstantAlong_of_indicator_mul ?_
  have s := sr_op nt o cr.1 (polynomialOnSubgroup_mono (subgroupIndicator_locallyConstant cr.1).2 le_rfl one_le_two) (polynomialOnSubgroup_mono (polynomial_two_of_isOpen_of_isZeroExtendedHom hU hf) le le_rfl)
  have := j1 p X G c1 c2 c3 w ν T O y _ nt cm o cr (zd_res cr.1 le hf)
  rwa [s.2.1, s.2.2 (subgroupIndicator_locallyConstant cr.1).1, zero_mul, zero_add] at this
end ProPGrothendieck.IR

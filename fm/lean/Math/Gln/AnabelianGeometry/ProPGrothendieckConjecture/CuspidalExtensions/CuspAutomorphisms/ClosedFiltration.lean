import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.FiltrationModuloConjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Topology
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F)

def continuousEndoSet (P : Type) [Group P] [TopologicalSpace P] : Set (P → P) := {f | Continuous f ∧ ∀ a b, f (a * b) = f a * f b}

theorem quotient_map_eq_of_eq_on_dense_generators {I : Type} {x : I → P} (hx : Dense (Subgroup.closure (Set.range x) : Set P)) (V : OpenNormalSubgroup P) {f f' : P → P}
    (hf : f ∈ continuousEndoSet P) (hf' : f' ∈ continuousEndoSet P) (h : ∀ i, QuotientGroup.mk' V.toSubgroup (f (x i)) = QuotientGroup.mk' V.toSubgroup (f' (x i))) (q : P) :
    QuotientGroup.mk' V.toSubgroup (f q) = QuotientGroup.mk' V.toSubgroup (f' q) :=
  DFunLike.congr_fun (locallyConstant_hom_ext_of_dense_closure hx ((QuotientGroup.mk' V.toSubgroup).comp (MonoidHom.mk' f hf.2)) ((QuotientGroup.mk' V.toSubgroup).comp (MonoidHom.mk' f' hf'.2))
    ((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp_continuous hf.1) ((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp_continuous hf'.1) (by rintro _ ⟨i, rfl⟩; exact h i)) q

theorem continuous_eval_continuousEndoSet {I : Type} [Finite I] {x : I → P} (hx : Dense (Subgroup.closure (Set.range x) : Set P)) :
    Continuous fun z : continuousEndoSet P × P => z.1.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun z O hO => ?_
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
  have h1 : ∀ᶠ w : continuousEndoSet P × P in nhds z, ∀ i, QuotientGroup.mk' V.toSubgroup (w.1.1 (x i)) = QuotientGroup.mk' V.toSubgroup (z.1.1 (x i)) :=
    Filter.eventually_all.2 fun i => ((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp_continuous (f := fun w : continuousEndoSet P × P => w.1.1 (x i))
      ((continuous_apply (x i)).comp (continuous_subtype_val.comp continuous_fst))).eventually_eq z
  have h2 := ((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp_continuous (f := fun w : continuousEndoSet P × P => z.1.1 w.2) (z.1.2.1.comp continuous_snd)).eventually_eq z
  rw [Filter.mem_map]
  filter_upwards [h1, h2] with w h1 h2
  exact hV _ (h2.symm.trans (quotient_map_eq_of_eq_on_dense_generators hx V w.1.2 z.1.2 h1 _).symm)

theorem isClosed_continuousEndoSet {I : Type} [Finite I] {x : I → P} (hx : Dense (Subgroup.closure (Set.range x) : Set P)) : IsClosed (continuousEndoSet P) := by
  refine isClosed_of_closure_subset fun f hf => ⟨?_, fun a b => ?_⟩
  · refine continuous_iff_continuousAt.2 fun q O hO => ?_
    obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
    have h0 : ∀ y, ∀ᶠ w : P → P in nhds f, QuotientGroup.mk' V.toSubgroup (w y) = QuotientGroup.mk' V.toSubgroup (f y) := fun y =>
      ((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp_continuous (f := fun w : P → P => w y) (continuous_apply y)).eventually_eq f
    have h1 : ∀ y, ∃ w ∈ continuousEndoSet P, (∀ i, QuotientGroup.mk' V.toSubgroup (w (x i)) = QuotientGroup.mk' V.toSubgroup (f (x i))) ∧
        QuotientGroup.mk' V.toSubgroup (w y) = QuotientGroup.mk' V.toSubgroup (f y) := fun y => by
      obtain ⟨w, h1, h2⟩ := mem_closure_iff_nhds.1 hf _ ((Filter.eventually_all.2 fun i => h0 (x i)).and (h0 y))
      exact ⟨w, h2, h1⟩
    obtain ⟨w, hw, h2, h3⟩ := h1 q
    rw [Filter.mem_map]
    filter_upwards [((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp_continuous hw.1).eventually_eq q] with y hy
    obtain ⟨w', hw', h4, h5⟩ := h1 y
    exact hV _ (h3.symm.trans (hy.symm.trans ((quotient_map_eq_of_eq_on_dense_generators hx V hw hw' (fun i => (h2 i).trans (h4 i).symm) y).trans h5)))
  · exact closure_minimal (t := {f : P → P | f (a * b) = f a * f b}) (fun w hw => hw.2 a b) (isClosed_eq (by fun_prop) (by fun_prop)) hf

include A in
theorem exists_dense_closure_surface_generators : ∃ x : (Fin g ⊕ Fin g) ⊕ Fin (n + 1) → P, Dense (Subgroup.closure (Set.range x) : Set P) :=
  ⟨Sum.elim (Sum.elim A.T.a A.T.b) fun i => A.T.c i (ofAdd 1), by
    rw [Set.Sum.elim_range, Set.Sum.elim_range]; exact liftingFiniteQuotients_DN_holds p g (n + 1) P A.T⟩

def autToContinuousEndo (b : lastCuspAutGroup A) : continuousEndoSet P := ⟨b.1.1, b.2.1, map_mul _⟩
@[reducible] def pointwiseAutTopology : TopologicalSpace (lastCuspAutGroup A) := TopologicalSpace.induced (autToContinuousEndo A) inferInstance
attribute [local instance] pointwiseAutTopology

theorem isInducing_autToContinuousEndo : IsInducing (autToContinuousEndo A) := ⟨rfl⟩
theorem continuous_lastCuspAutGroup_of_eval {Z : Type} [TopologicalSpace Z] (β : Z → lastCuspAutGroup A) (h : ∀ q, Continuous fun z => (β z).1.1 q) : Continuous β :=
  (isInducing_autToContinuousEndo A).continuous_iff.2 (continuous_induced_rng.2 (continuous_pi h))
theorem continuous_lastCuspAutGroup_eval : Continuous fun z : lastCuspAutGroup A × P => z.1.1.1 z.2 := by
  obtain ⟨x, hx⟩ := exists_dense_closure_surface_generators A
  exact (continuous_eval_continuousEndoSet hx).comp ((isInducing_autToContinuousEndo A).continuous.prodMap continuous_id)
theorem continuous_eval_lastCuspAutGroup (q : P) : Continuous fun b : lastCuspAutGroup A => b.1.1 q := (continuous_lastCuspAutGroup_eval A).comp (continuous_id.prodMk continuous_const)
theorem last_cusp_injective (cu : HyperbolicSurfaceCuspLemma) : Function.Injective A.c := fun _ _ h =>
  ((cu p g (n + 1) P A.T (by have := A.hyp; omega)).2.2 (Fin.last n)).1 h
theorem isEmbedding_autToContinuousEndo (cu : HyperbolicSurfaceCuspLemma) : IsEmbedding (autToContinuousEndo A) := by
  refine ⟨isInducing_autToContinuousEndo A, fun a b h => ?_⟩
  have h1 : ∀ q, a.1.1 q = b.1.1 q := congrFun (congrArg Subtype.val h)
  refine Subtype.ext (Prod.ext (MulEquiv.ext h1) (Prod.ext (MulEquiv.ext fun y => ?_) (Units.ext ?_)))
  · obtain ⟨q, rfl⟩ := A.onto y
    rw [← a.2.2.1, ← b.2.2.1, h1]
  · have := h1 (A.c 1)
    rw [a.2.2.2.1, b.2.2.2.1] at this
    simpa using last_cusp_injective A cu this

theorem exists_descent_of_map_ker_le (f : P →* P) (h : ∀ q, A.φ q = 1 → A.φ (f q) = 1) : ∃ s : F →* F, ∀ q, s (A.φ q) = A.φ (f q) :=
  ⟨A.φ.toMonoidHom.liftOfSurjective A.onto ⟨A.φ.toMonoidHom.comp f, h⟩, fun q =>
    A.φ.toMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨A.φ.toMonoidHom.comp f, h⟩ q⟩

theorem compactSpace_lastCuspAutGroup : CompactSpace (lastCuspAutGroup A) := by
  obtain ⟨x, hx⟩ := exists_dense_closure_surface_generators A
  have : CompactSpace (continuousEndoSet P) := isCompact_iff_compactSpace.1 (isClosed_continuousEndoSet hx).isCompact
  have ev := continuous_eval_continuousEndoSet hx
  have e1 : ∀ q, Continuous fun f : continuousEndoSet P => f.1 q := fun q => (continuous_apply q).comp continuous_subtype_val
  have cc := continuous_lastCusp A
  let C : Equiv.Perm (Fin (n + 1)) → Set ((continuousEndoSet P × continuousEndoSet P) × (ℤ_[p] × ℤ_[p]) × (Fin (n + 1) → P)) := fun s => {z |
    (∀ q, z.1.1.1 (z.1.2.1 q) = q) ∧ (∀ q, z.1.2.1 (z.1.1.1 q) = q) ∧ (∀ q : A.N, A.φ (z.1.1.1 q) = 1) ∧ (∀ q : A.N, A.φ (z.1.2.1 q) = 1) ∧
    z.2.1.1 * z.2.1.2 = 1 ∧ (∀ t, z.1.1.1 (A.c t) = A.c (z.2.1.1 * t)) ∧
    ∀ i, z.2.2 i * A.T.c (s i) (ofAdd z.2.1.1) * (z.2.2 i)⁻¹ = z.1.1.1 (A.T.c i (ofAdd 1))}
  have hC : ∀ s, IsClosed (C s) := fun s => by
    simp only [C, Set.setOf_and, Set.setOf_forall]
    refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter (isClosed_eq (by fun_prop) continuous_const) (.inter ?_ ?_))))) <;>
      refine isClosed_iInter fun q => isClosed_eq ?_ ?_
    · exact ev.comp (continuous_fst.fst.prodMk ((e1 q).comp continuous_fst.snd))
    · exact continuous_const
    · exact ev.comp (continuous_fst.snd.prodMk ((e1 q).comp continuous_fst.fst))
    · exact continuous_const
    · exact A.φ.continuous_toFun.comp ((e1 q).comp continuous_fst.fst)
    · exact continuous_const
    · exact A.φ.continuous_toFun.comp ((e1 q).comp continuous_fst.snd)
    · exact continuous_const
    · exact (e1 _).comp continuous_fst.fst
    · fun_prop
    · fun_prop
    · exact (e1 _).comp continuous_fst.fst
  have hK := ((isClosed_iUnion_of_finite hC).isCompact).image continuous_fst.fst
  refine ⟨(isInducing_autToContinuousEndo A).isCompact_iff.2 ?_⟩
  convert hK using 1
  ext f
  constructor
  · rintro ⟨b, -, rfl⟩
    obtain ⟨-, b2, b3, s, b4⟩ := b.2
    choose y hy using fun i => isConj_iff.1 (b4 i)
    refine ⟨((autToContinuousEndo A b, autToContinuousEndo A b⁻¹), (b.1.2.2, (b.1.2.2⁻¹ : ℤ_[p]ˣ)), y), Set.mem_iUnion.2 ⟨s, b.1.1.apply_symm_apply, b.1.1.symm_apply_apply,
      fun q => ?_, fun q => ?_, Units.mul_inv _, b3, hy⟩, rfl⟩
    · exact (b2 q).trans (by rw [show A.φ q = 1 from q.2, map_one])
    · exact (b⁻¹.2.2.1 q).trans (by rw [show A.φ q = 1 from q.2, map_one])
  · rintro ⟨⟨⟨f, f'⟩, ⟨u, v⟩, y⟩, hz, rfl⟩
    obtain ⟨s, h1, h2, h3, h4, h5, h6, h7⟩ := Set.mem_iUnion.1 hz
    obtain ⟨σ, hσ⟩ := exists_descent_of_map_ker_le A (MonoidHom.mk' f.1 f.2.2) fun q hq => h3 ⟨q, hq⟩
    obtain ⟨τ, hτ⟩ := exists_descent_of_map_ker_le A (MonoidHom.mk' f'.1 f'.2.2) fun q hq => h4 ⟨q, hq⟩
    refine ⟨⟨(⟨⟨f.1, f'.1, h2, h1⟩, f.2.2⟩, ⟨⟨σ, τ, fun w => ?_, fun w => ?_⟩, map_mul σ⟩, ⟨u, v, h5, (mul_comm _ _).trans h5⟩),
      f.2.1, fun q => (hσ q).symm, h6, s, fun i => isConj_iff.2 ⟨y i, h7 i⟩⟩, trivial, rfl⟩
    · obtain ⟨q, rfl⟩ := A.onto w
      rw [hσ, hτ]; exact congrArg A.φ (h2 q)
    · obtain ⟨q, rfl⟩ := A.onto w
      rw [hτ, hσ]; exact congrArg A.φ (h1 q)

theorem profinite_pointwise_aut (cu : HyperbolicSurfaceCuspLemma) : Pf (lastCuspAutGroup A) := by
  have := compactSpace_lastCuspAutGroup A
  have : T2Space (lastCuspAutGroup A) := (isEmbedding_autToContinuousEndo A cu).t2Space
  have hm : Continuous fun z : lastCuspAutGroup A × lastCuspAutGroup A => z.1 * z.2 :=
    continuous_lastCuspAutGroup_of_eval A _ fun q => (continuous_lastCuspAutGroup_eval A).comp (continuous_fst.prodMk ((continuous_eval_lastCuspAutGroup A q).comp continuous_snd))
  have hi : Continuous fun b : lastCuspAutGroup A => b⁻¹ := by
    refine continuous_iff_isClosed.2 fun s hs => ?_
    convert isClosedMap_snd_of_compactSpace _ ((isClosed_eq hm (continuous_const (y := 1))).inter (hs.preimage continuous_fst)) using 1
    ext b
    refine ⟨fun h => ⟨(b⁻¹, b), ⟨inv_mul_cancel b, h⟩, rfl⟩, ?_⟩
    rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact (eq_inv_of_mul_eq_one_left h1 ▸ h2 : z.2⁻¹ ∈ s)
  have : TotallyDisconnectedSpace (lastCuspAutGroup A) := (isEmbedding_autToContinuousEndo A cu).isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  exact { continuous_mul := hm, continuous_inv := hi }

theorem continuous_aut_unit_component (cu : HyperbolicSurfaceCuspLemma) : Continuous fun b : lastCuspAutGroup A => b.1.2.2 := by
  have := profinite_pointwise_aut A cu
  have h : Continuous fun b : lastCuspAutGroup A => (b.1.2.2 : ℤ_[p]) := by
    refine ((continuous_lastCusp A).isClosedEmbedding (last_cusp_injective A cu)).isEmbedding.continuous_iff.2 ?_
    convert continuous_eval_lastCuspAutGroup A (A.c 1) using 1
    funext b
    simp [b.2.2.2.1]
  exact Units.continuous_iff.2 ⟨h, h.comp continuous_inv⟩

theorem isClosed_aut_filtration (cu : HyperbolicSurfaceCuspLemma) (Λ : KernelMeasureFiltration A) (j : ℕ) : IsClosed (filtrationModLastCuspConj Λ j : Set (lastCuspAutGroup A)) := by
  have := profinite_pointwise_aut A cu
  have hK : IsClosed (trivialModFiltrationAut Λ j : Set (lastCuspAutGroup A)) := by
    have : (trivialModFiltrationAut Λ j : Set (lastCuspAutGroup A)) = ({b | b.1.2.2 = 1} ∩ ⋂ q, {b | A.φ (b.1.1 q) = A.φ q}) ∩ ⋂ q, (fun b => b.1.1 q * q⁻¹) ⁻¹' Λ.H j := by
      ext b
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
      refine and_congr_left' ⟨fun h => ⟨by rw [h]; rfl, fun q => by rw [b.2.2.1, h]; rfl⟩, fun h => Prod.ext (MulEquiv.ext fun y => ?_) h.1⟩
      obtain ⟨q, rfl⟩ := A.onto y
      exact (b.2.2.1 q).symm.trans (h.2 q)
    rw [this]
    exact ((isClosed_eq (continuous_aut_unit_component A cu) continuous_const).inter (isClosed_iInter fun q =>
      isClosed_eq (A.φ.continuous_toFun.comp (continuous_eval_lastCuspAutGroup A q)) continuous_const)).inter
      (isClosed_iInter fun q => (Λ.cl j).preimage ((continuous_eval_lastCuspAutGroup A q).mul continuous_const))
  have hI : Continuous (lastCuspConj A) := continuous_lastCuspAutGroup_of_eval A _ fun q => ((continuous_lastCusp A).mul continuous_const).mul (continuous_lastCusp A).inv
  convert isClosedMap_snd_of_compactSpace _ (hK.preimage (f := fun z : ℤ_[p] × lastCuspAutGroup A => lastCuspConj A z.1 * z.2) (by fun_prop)) using 1
  ext b
  exact ⟨fun ⟨t, h⟩ => ⟨(t, b), h, rfl⟩, fun ⟨z, h, e⟩ => ⟨z.1, e ▸ h⟩⟩
end ProPGrothendieck.CuspidalExtension

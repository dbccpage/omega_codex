import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.ValuationsAndInertia.ExtensionCore
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.ValuationsAndInertia.Frames
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup IntermediateField
abbrev RdE (X : Fd) (U : Finset X.Ω) := adjoin X.L (U : Set X.Ω)
abbrev RdK (X : Fd) (U : Finset X.Ω) := algebraicClosure (RdE X U) X.Ω
theorem exists_continuousMulEquiv_of_ker_eq {Δ A B : Type} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ] [Group A] [TopologicalSpace A] [T2Space A] [Group B] [TopologicalSpace B] [T2Space B] {f : Δ →* A} {g : Δ →* B}
    (c : Continuous f) (c' : Continuous g) (s : Function.Surjective f) (s' : Function.Surjective g) (k : f.ker = g.ker) : ∃ β : A ≃ₜ* B, ∀ x, β (f x) = g x := by
  let β := ((QuotientGroup.quotientKerEquivOfSurjective f s).symm.trans (QuotientGroup.quotientMulEquivOfEq k)).trans (QuotientGroup.quotientKerEquivOfSurjective g s')
  have e : ∀ x, β (f x) = g x := fun x => congrArg (fun y => QuotientGroup.quotientKerEquivOfSurjective g s' (QuotientGroup.quotientMulEquivOfEq k y))
    ((QuotientGroup.quotientKerEquivOfSurjective f s).symm_apply_apply x)
  exact ⟨⟨β, (c.isClosedMap.isQuotientMap c s).continuous_iff.2 (c'.congr fun x => (e x).symm),
    (c'.isClosedMap.isQuotientMap c' s').continuous_iff.2 (c.congr fun x => β.eq_symm_apply.2 (e x))⟩, e⟩
theorem isOpen_fixingSubgroup_finset (X : Fd) (S : Finset X.Ω) : IsOpen (fixingSubgroup X.G (S : Set X.Ω) : Set X.G) :=
  isOpen_of_mem_nhds _ ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun _ h => (_root_.mem_fixingSubgroup_iff _).2 h⟩)
theorem compactSpace_of_isClosed_subgroup (X : Fd) {D : Subgroup X.G} (c : IsClosed (D : Set X.G)) : CompactSpace D :=
  have := isGalois_of_isAlgClosed_of_charZero X.F
  isCompact_iff_compactSpace.1 c.isCompact
section
variable {X : Fd} {U : Finset X.Ω} {Δ : Type} [Group Δ] [TopologicalSpace Δ] {i : Δ →* X.G} (c : Continuous i) (f : ∀ g, ∀ x ∈ U, i g x = x)
include c f
theorem exists_continuous_restriction_hom₂ : ∃ ρ : Δ →* (RdK X U ≃ₐ[RdE X U] RdK X U), Continuous ρ ∧ ∀ g z, (ρ g z).1 = i g z := by
  let a : Δ → X.Ω ≃ₐ[RdE X U] X.Ω := fun g => .ofRingEquiv (f := (i g).toRingEquiv) fun z => ringEquiv_fixes_adjoin_of_fixes_generators _ _ (fun c => (i g).commutes (algebraMap X.L X.F c)) (f g) z.1 z.2
  have e : ∀ g (z : RdK X U), ((a g).restrictNormal (RdK X U) z).1 = i g z := fun g z => (a g).restrictNormal_commutes (RdK X U) z
  exact ⟨.mk' (fun g => (a g).restrictNormal (RdK X U)) fun g h => AlgEquiv.ext fun z => Subtype.ext (by rw [e, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, e]),
    RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun g z => ((c.tendsto g).eventually (RestrictedRamification.eventually_algEquiv_apply_eq₃ (i g) z.1)).mono fun s o => Subtype.ext ((e _ _).trans (o.trans (e _ _).symm)), e⟩
theorem exists_restriction_hom_isOpen_range {D O : Subgroup X.G} (cD : IsClosed (D : Set X.G)) (oO : IsOpen (O : Set X.G)) (op : X.HasOpenImageInClosureGroup U D) (le : D ⊓ O ≤ i.range) :
    ∃ ρ : Δ →* (RdK X U ≃ₐ[RdE X U] RdK X U), Continuous ρ ∧ (∀ g z, (ρ g z).1 = i g z) ∧ IsOpen (ρ.range : Set (RdK X U ≃ₐ[RdE X U] RdK X U)) := by
  classical
  have : CharZero (RdE X U) := charZero_of_injective_algebraMap (algebraMap X.L _).injective
  obtain ⟨ρ, a, b⟩ := exists_continuous_restriction_hom₂ c f
  let A := D ⊓ fixingSubgroup X.G (U : Set X.Ω)
  have := compactSpace_of_isClosed_subgroup X (D := A) (cD.inter (isClosed_of_isOpen _ (isOpen_fixingSubgroup_finset X U)))
  obtain ⟨r, a', b'⟩ := exists_continuous_restriction_hom₂ (U := U) (i := A.subtype) continuous_subtype_val fun g => (_root_.mem_fixingSubgroup_iff _).1 g.2.2
  obtain ⟨S, s1, s2⟩ := op
  have o : IsOpen (r.range : Set (RdK X U ≃ₐ[RdE X U] RdK X U)) := isOpen_of_mem_nhds _ ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.subtype _, fun γ h => by
    obtain ⟨τ, e⟩ := exists_ringEquiv_extend_of_isAlgClosed (K := X.Ω) γ.toRingEquiv
    have q : ∀ z : RdE X U, τ z = z := fun z => (e (algebraMap _ _ z)).trans (congrArg Subtype.val (γ.commutes z))
    obtain ⟨s, m, t⟩ := s2 (.ofRingEquiv (f := τ) fun y => q (algebraMap X.L _ y)) (fun x n => q ⟨x, subset_adjoin _ _ n⟩) fun x n =>
      (e ⟨x, mem_algebraicClosure_iff.2 (s1 x n)⟩).trans (congrArg Subtype.val (h _ (Finset.mem_subtype.2 n)))
    exact ⟨⟨s, m, (_root_.mem_fixingSubgroup_iff _).2 fun x n => (t x (isAlgebraic_algebraMap (⟨x, subset_adjoin _ _ n⟩ : RdE X U))).trans (q ⟨x, subset_adjoin _ _ n⟩)⟩,
      AlgEquiv.ext fun z => Subtype.ext ((b' _ _).trans ((t _ (mem_algebraicClosure_iff.1 z.2)).trans (e z)))⟩⟩)
  have o' : IsOpen (O.subgroupOf A : Set A) := oO.preimage continuous_subtype_val
  have := quotient_finite_of_isOpen _ o
  have := quotient_finite_of_isOpen _ (isOpen_mono (le_sup_left (b := r.ker)) o')
  have : ((O.subgroupOf A).map r).FiniteIndex := ⟨by rw [index_map]; exact mul_ne_zero index_ne_zero_of_finite index_ne_zero_of_finite⟩
  refine ⟨ρ, a, b, isOpen_mono ?_ (isOpen_of_isClosed_of_finiteIndex ((O.subgroupOf A).map r) ((isClosed_of_isOpen _ o').isCompact.image a').isClosed)⟩
  rintro _ ⟨g, m, rfl⟩
  obtain ⟨h, e⟩ := le ⟨g.2.1, m⟩
  exact ⟨h, AlgEquiv.ext fun z => Subtype.ext (by rw [b, b', e]; rfl)⟩
end
theorem exists_finset_fixing_mem_mul_geometric {X : Fd} {D O : Subgroup X.G} (cD : IsClosed (D : Set X.G)) (oO : IsOpen (O : Set X.G)) (op : X.HasOpenImageInClosureGroup ∅ D) :
    ∃ S : Finset X.Ω, ∀ g : X.G, (∀ x ∈ S, g x = x) → ∃ d ∈ D ⊓ O, d⁻¹ * g ∈ Ge X.F := by
  obtain ⟨ρ, -, a, o⟩ := exists_restriction_hom_isOpen_range (i := (D ⊓ O).subtype) continuous_subtype_val (by simp) cD oO op (by simp)
  obtain ⟨r, c, b⟩ := exists_continuous_restriction_hom₂ (U := ∅) (i := .id X.G) continuous_id (by simp)
  refine ((mem_nhds_one_galois_iff_exists_finset _).1 ((o.preimage c).mem_nhds ⟨1, by simp⟩)).imp fun S h g m => ?_
  obtain ⟨d, e⟩ := h g m
  exact ⟨d, d.2, (mem_Ge_iff_fixes_algebraic _ _).2 fun x n => d.1.symm_apply_eq.2 ((b g ⟨x, mem_algebraicClosure_iff.2 (n.tower_top _)⟩).symm.trans (e ▸ a d _))⟩
def IsResidueCurve {X : Fd} (u : X.Ω) {Δ : Type} [Group Δ] [TopologicalSpace Δ] (i : Δ →* X.G) (Z : Fd) (j : Z.Ω →+* X.Ω) (ρ : Δ →* Z.G) (e : Z.kb ≃+* X.kb) : Prop :=
  (P4 X.L → P4 Z.L) ∧ Z.d = 1 ∧ Continuous ρ ∧ Function.Surjective ρ ∧ (∀ g x, j (ρ g x) = i g (j x)) ∧ (∀ x, X.IsAlgebraicOverAdjoin {u} x → ∃ y, j y = x) ∧ ∀ x, (e x).1 = j x
variable {X Y : Fd} {u : X.Ω} {Δ : Type} [Group Δ] [TopologicalSpace Δ] {i : Δ →* X.G}
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_isResidueCurve [CompactSpace Δ] (c : Continuous i) (f : ∀ g, i g u = u) (t : Transcendental X.L u) {D O : Subgroup X.G} (cD : IsClosed (D : Set X.G)) (oO : IsOpen (O : Set X.G))
    (op : X.HasOpenImageInClosureGroup {u} D) (le : D ⊓ O ≤ i.range) : ∃ Z j ρ e, IsResidueCurve u i Z j ρ e := by
  have : CharZero (RdE X {u}) := charZero_of_injective_algebraMap (algebraMap X.L _).injective
  have : IsAlgClosed (RdK X {u}) := IsAlgClosure.isAlgClosed (RdE X {u})
  obtain ⟨ρ, a, b, o⟩ := exists_restriction_hom_isOpen_range (U := {u}) c (by simpa using f) cD oO op le
  obtain ⟨F, q⟩ : ∃ F : IntermediateField (RdE X {u}) (RdK X {u}), F.fixingSubgroup = ρ.range := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨ρ.range, isClosed_of_isOpen _ o⟩⟩
  have : FiniteDimensional _ F := (InfiniteGalois.isOpen_iff_finite F).1 (q ▸ o)
  have e1 : Algebra.trdeg X.L (RdE X {u}) = 1 := by
    have : Algebra.IsAlgebraic (Polynomial X.L) (RatFunc X.L) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    rw [RdE, Finset.coe_singleton, ← (RatFunc.algEquivOfTranscendental u t).trdeg_eq, ← trdeg_add_eq X.L (Polynomial X.L), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero]
  have : FaithfulSMul (RdE X {u}) F := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have e2 : Algebra.trdeg X.L F = 1 := by rw [← trdeg_add_eq X.L (RdE X {u}), e1, trdeg_eq_zero, add_zero]
  have : Algebra.EssFiniteType X.L (RdE X {u}) := essFiniteType_iff.2 ⟨_, rfl⟩
  have al : Algebra.IsAlgebraic (F.restrictScalars X.L) (RdK X {u}) := inferInstanceAs (Algebra.IsAlgebraic F _)
  let Z : Fd := { L := X.L, Ω := RdK X {u}, F := F.restrictScalars X.L, fg := essFiniteType_iff.1 (.comp X.L (RdE X {u}) F), tr := e2.trans_ne one_ne_zero }
  let j : RdK X {u} →ₐ[X.L] X.Ω := ⟨algebraMap _ _, fun _ => rfl⟩
  let r : Δ →* Z.G := .mk' (fun g => .ofRingEquiv (f := (ρ g).toRingEquiv) fun z => q.ge ⟨g, rfl⟩ z) fun g h => AlgEquiv.ext fun z => AlgEquiv.congr_fun (ρ.map_mul g h) z
  refine ⟨Z, j, r, .ofBijective ((j.toRingHom.comp (algebraMap Z.kb Z.Ω)).codRestrict X.kb fun z => (map_mem_algebraicClosure_iff j).2 z.2) ⟨RingHom.injective _, fun z =>
    ⟨⟨⟨z, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 z.2).tower_top _)⟩, (map_mem_algebraicClosure_iff j).1 z.2⟩, rfl⟩⟩, id, e2,
    RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun g z => (a.tendsto g).eventually (RestrictedRamification.eventually_algEquiv_apply_eq₃ (ρ g) z), fun σ => ?_, b, fun x m => ⟨⟨x, mem_algebraicClosure_iff.2 m⟩, rfl⟩, fun _ => rfl⟩
  obtain ⟨g, e⟩ := q.le (show .ofRingEquiv (f := σ.toRingEquiv) (fun z => σ.commutes (algebraMap _ F z)) ∈ F.fixingSubgroup from fun z => σ.commutes z)
  exact ⟨g, AlgEquiv.ext fun z => AlgEquiv.congr_fun e z⟩
theorem isResidueCurve_mem_geometric_iff {Z j ρ e} (h : IsResidueCurve u i Z j ρ e) (g : Δ) : ρ g ∈ Ge Z.F ↔ i g ∈ Ge X.F := by
  obtain ⟨-, -, -, -, a, -, b⟩ := h
  rw [mem_Ge_iff_fixes_algebraic, mem_Ge_iff_fixes_algebraic]
  refine ⟨fun o x m => ?_, fun o x m => j.injective ((a g x).trans (o _ (mem_algebraicClosure_iff.1 (b ⟨x, mem_algebraicClosure_iff.2 m⟩ ▸ (e _).2))))⟩
  obtain ⟨y, q⟩ := e.surjective ⟨x, mem_algebraicClosure_iff.2 m⟩
  obtain rfl : j y = x := (b y).symm.trans (congrArg Subtype.val q)
  rw [← a, o _ (mem_algebraicClosure_iff.1 y.2)]
theorem isResidueCurve_ker_le (z0 : Z0) (rs : ResidueFieldValueGroupDimension) (i0 : TameInertiaConjugation) {V n} {t : Fin n → X.Ω} (v : X.IsTranscendenceBasisValuation {u} V t) (ii : Function.Injective i) (k : ∀ g, PreservesValuationSubring₂ V (i g)) {Z j ρ e} (h : IsResidueCurve u i Z j ρ e)
    {u' : Y.Ω} {i' : Δ →* Y.G} {Z' j' ρ' e'} (h' : IsResidueCurve u' i' Z' j' ρ' e') (q : ∀ g, i' g ∈ Ge Y.F → i g ∈ Ge X.F) : ρ.ker ≤ ρ'.ker := fun y m => by
  have : IsAlgClosure X.F X.Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L _).injective
  have ie : IsInertiaElement₃ V (i y) := fun x a => by
    obtain ⟨c, c1, c2⟩ := (rs X _ V n t v).1 x a
    obtain ⟨w, rfl⟩ := h.2.2.2.2.2.1 c c1
    have c3 : V.valuation (i y (x - j w)) < 1 := by rwa [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₃, map_eq_zero, ← map_inv₀, k y, ← valuation_lt_one_iff_eq_zero_or_inv_notMem₂₃]
    have := V.valuation.map_sub_lt c3 c2
    rwa [map_sub (i y), ← h.2.2.2.2.1, show ρ y = 1 from m, AlgEquiv.one_apply, sub_sub_sub_cancel_right] at this
  refine AlgEquiv.ext (RingEquiv.congr_fun (z0 Z' (ρ' y).toRingEquiv ∅ (h'.2.2.2.1.forall.2 fun d a _ x => ?_)))
  have := (i0 2 X.F X.Ω V (i d) (i y) (fun c => v.1 _ (map_ratCast (algebraMap (adjoin X.L (({u} : Finset X.Ω) : Set X.Ω)) X.Ω) c ▸ isAlgebraic_algebraMap _)) (k d) ie).2 fun z o =>
    (mem_Ge_iff_fixes_algebraic _ _).1 (q d ((isResidueCurve_mem_geometric_iff h' d).1 a)) z (IsAlgebraic.of_pow o.orderOf_pos (pow_orderOf_eq_one z ▸ isAlgebraic_one))
  exact AlgEquiv.congr_fun ((Commute.of_map ii this).symm.map ρ').eq x
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem reductionFromValuationPair_of_openImage (z0 : Z0) (rs : ResidueFieldValueGroupDimension) (i0 : TameInertiaConjugation) (sd : DecompositionGroupOpenImage) (t1 : T1d) : ReductionFromValuationPair := by
  classical
  rintro X Y α p p' kp ⟨u, u', V, W, n, t, t', a, a', v, w, m⟩
  let O := MulAction.stabilizer X.G u ⊓ (MulAction.stabilizer Y.G u').comap α.toMonoidHom
  have o : IsOpen (O : Set X.G) := (isOpen_stabilizer_algEquiv X.F u).inter ((isOpen_stabilizer_algEquiv Y.F u').preimage α.continuous)
  let A := V.decompositionSubgroup X.F ⊓ O
  have := compactSpace_of_isClosed_subgroup X (D := A) (isClosed_decompositionSubgroup₂.inter (isClosed_of_isOpen _ o))
  obtain ⟨Z, j, ρ, e, h⟩ := exists_isResidueCurve (i := A.subtype) continuous_subtype_val (fun g => g.2.2.1) a isClosed_decompositionSubgroup₂ o (sd X _ V n t v).1 (range_subtype A).ge
  obtain ⟨Z', j', ρ', e', h'⟩ := exists_isResidueCurve (i := α.toMonoidHom.comp A.subtype) (α.continuous.comp continuous_subtype_val) (fun g => g.2.2.2) a' isClosed_decompositionSubgroup₂
    (O := O.comap α.symm.toMonoidHom) (o.preimage α.symm.continuous) (sd Y _ W n t' w).1 fun g b =>
      ⟨⟨α.symm g, mem_decompositionSubgroup_iff_ke.2 ((m _).1 ((α.apply_symm_apply g).symm ▸ mem_decompositionSubgroup_iff_ke.1 b.1)), b.2⟩, α.apply_symm_apply g⟩
  obtain ⟨β, b⟩ := exists_continuousMulEquiv_of_ker_eq h.2.2.1 h'.2.2.1 h.2.2.2.1 h'.2.2.2.1 ((isResidueCurve_ker_le z0 rs i0 v A.subtype_injective (fun g => mem_decompositionSubgroup_iff_ke.1 g.2.1) h h' fun g => (kp g).1).antisymm
    (isResidueCurve_ker_le (i := α.toMonoidHom.comp A.subtype) z0 rs i0 w (α.injective.comp A.subtype_injective) (fun g => (m g.1).2 (mem_decompositionSubgroup_iff_ke.1 g.2.1)) h' h fun g => (kp g.1).2))
  obtain ⟨τ, S, s⟩ := t1 Z Z' β (h.1 p) (h'.1 p') (h.2.2.2.1.forall.2 fun g => by rw [b, isResidueCurve_mem_geometric_iff h, isResidueCurve_mem_geometric_iff h']; exact kp g) h.2.1 h'.2.1
  obtain ⟨T, r⟩ := exists_finset_fixing_mem_mul_geometric (O := O ⊓ fixingSubgroup _ (S.image j : Set X.Ω)) isClosed_decompositionSubgroup₂ (o.inter (isOpen_fixingSubgroup_finset X _)) (sd X _ V n t v).2
  refine ⟨(e.symm.trans τ).trans e', T, fun g c => e.surjective.forall.2 fun x => e.surjective.forall.2 fun y q => ?_⟩
  obtain ⟨d, ⟨d1, d2, d3⟩, d4⟩ := r g c
  obtain ⟨-, -, -, -, f, -, f'⟩ := h
  obtain ⟨-, -, -, -, l, -, l'⟩ := h'
  have := s (ρ ⟨d, d1, d2⟩) (fun z c => j.injective ((f _ z).trans ((_root_.mem_fixingSubgroup_iff _).1 d3 _ (Finset.mem_image_of_mem j c)))) x y (j.injective (by
    rw [f, ← f', ← f', q]
    exact d.symm_apply_eq.1 ((mem_Ge_iff_fixes_algebraic _ _).1 d4 _ (mem_algebraicClosure_iff.1 (e x).2))))
  simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  rw [l' (τ y), this, b, l, ← l', ← mul_inv_cancel_left d g, map_mul, AlgEquiv.mul_apply, (mem_Ge_iff_fixes_algebraic _ _).1 ((kp _).2 d4) _ (mem_algebraicClosure_iff.1 (e' _).2)]
  rfl
end ProPGrothendieck.Birational₂

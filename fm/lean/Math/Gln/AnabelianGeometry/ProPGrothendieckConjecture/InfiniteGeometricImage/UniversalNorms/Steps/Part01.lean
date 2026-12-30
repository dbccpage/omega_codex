import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Main

noncomputable section
namespace ProPGrothendieck.SO.U
open AbsoluteGrothendieck.ProcyclicUniformWeights ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem conj_mem_cyclicClosure_conj {x c : Y.Q} (h : x ∈ Cyc c) (t) : t * x * t⁻¹ ∈ Cyc (t * c * t⁻¹) :=
  Subgroup.topologicalClosure_minimal _ (t := (Cyc _).comap (MulAut.conj t).toMonoidHom) (Subgroup.zpowers_le.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
    ((Subgroup.isClosed_topologicalClosure _).preimage (show Continuous fun y => t * y * t⁻¹ by fun_prop)) h
theorem form_pow_eq_mul {O : Subgroup Y.Q} {l : Y.Q → ℤ_[p]} (h : IsZeroExtendedHom O l) {y} (w : y ∈ O) (r : ℕ) : l (y ^ r) = r * l y := by
  induction r with
  | zero => simpa using h.2.2 1 O.one_mem 1 O.one_mem
  | succ r i => rw [pow_succ, h.2.2 _ (pow_mem w r) _ w, i]; push_cast; ring
theorem kf_l {O : Subgroup Y.Q} {N : ℕ} (n : ∀ y, y ^ N ∈ O) {l : Y.Q → ℤ_[p]} (h : IsZeroExtendedHom O l) {a y c} (u : a ∈ Cyc c) (v : y ∈ Cyc c) (o : a ≠ 1) (z : l (a ^ N) = 0) : l (y ^ N) = 0 := by
  obtain ⟨e, ce, -, r, -⟩ := (AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (C.proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.1 c
  obtain ⟨α, rfl⟩ := r.ge u
  obtain ⟨s, rfl⟩ := r.ge v
  have : ∀ s : ℤ_[p], l (e (ofAdd s) ^ N) = s * l (e (ofAdd 1) ^ N) := congrFun (PadicInt.denseRange_natCast.equalizer (h.1.comp ((ce.comp continuous_ofAdd).pow N)) (by fun_prop) (funext fun k => by
    change l (e (ofAdd (k : ℤ_[p])) ^ N) = k * _
    rw [← form_pow_eq_mul h (n _), pow_right_comm, ← map_pow e _ k, ← ofAdd_nsmul, nsmul_one]))
  exact (this s.toAdd).trans (by rw [(mul_eq_zero.1 ((this α.toAdd).symm.trans z)).resolve_left fun b => o ((congrArg e b).trans (map_one e)), mul_zero])
section
variable {I} (hI : IsIntersectionPairingFamily (Y := Y) I)
include hI
theorem kf_z {W : Subgroup Y.Q} (o : IsOpen (W : Set Y.Q)) {α β c c' t t' y y'} (og : Og β α) (a2 : α ≠ 1) (a3 : α ∈ Cyc c) (b2 : β ≠ 1) (b3 : β ∈ Cyc c') (u : y ∈ Cyc (t * c * t⁻¹) ⊓ W) (u' : y' ∈ Cyc (t' * c' * t'⁻¹) ⊓ W) : I W y' y = 0 := by
  obtain ⟨-, h2, -, h4, -⟩ := hI W o
  have k := u_ho hI o u'.2
  obtain ⟨O, cr, le⟩ := C.exists_Cr_subset_of_isOpen Y o W.one_mem
  have := C.normal_of_Cr cr
  have := O.quotient_finite_of_isOpen cr.1
  have n0 : (O.index : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 O.index_ne_zero_of_finite
  have n := O.pow_index_mem
  refine mul_left_cancel₀ n0 (mul_left_cancel₀ n0 ?_)
  rw [← form_pow_eq_mul k u.2, h2, mul_neg, ← form_pow_eq_mul (u_ho hI o (pow_mem u.2 _)) u'.2, (h4 O le cr.1 _ (n y)).2.2 _ fun q _ => Subgroup.Normal.conj_mem' inferInstance _ (n y') q, mul_zero, mul_zero, neg_eq_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  generalize q.out.1 = q
  have := kf_l n (u_ho hI cr.1 (n y)) (conj_mem_cyclicClosure_conj (conj_mem_cyclicClosure_conj b3 t') q⁻¹) (conj_mem_cyclicClosure_conj u'.1 q⁻¹) (fun e => b2 (conj_eq_one_iff.1 (conj_eq_one_iff.1 e))) (by
    rw [(hI O cr.1).2.1, kf_l n (u_ho hI cr.1 (n _)) (conj_mem_cyclicClosure_conj a3 t) u.1 (by simpa using a2), neg_zero]
    have := (hI O cr.1).2.2.1 (MulAut.conj (q⁻¹ * t')) 1 ⟨(continuous_const.mul continuous_id).mul continuous_const, fun l m _ _ => by simp [om]⟩ (C.Ke_of_Cr cr ((continuous_const.mul continuous_id).mul continuous_const))
      (β ^ O.index) ((q⁻¹ * t')⁻¹ * t * α ^ O.index * ((q⁻¹ * t')⁻¹ * t)⁻¹)
    rw [(pairing_zero_iff hI cr.1).1 (og O cr _ _), mul_zero] at this
    simp only [conj_pow]
    simpa [mul_assoc] using this)
  rwa [conj_pow, inv_inv] at this
end
theorem kf_of (pa : C.IntersectionNumbers) : OrthogonalFamiliesFinite := by
  intro p _ Y S og
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily pa Y
  by_contra! H
  obtain ⟨m1, -⟩ := AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (C.proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)
  obtain ⟨c, c1, c2⟩ := exists_seq_of_forall_finset_exists (fun c => MaxCyc c ∧ ∃ a ∈ S, a ≠ 1 ∧ a ∈ Cyc c) (fun c c' => ¬ ConjCyc c c' ∧ ¬ ConjCyc c' c) fun T _ => by
    obtain ⟨a, m, h⟩ := H (insert 1 T)
    have o : a ≠ 1 := fun e => h 1 (by simp) 1 (by simp [e])
    obtain ⟨c, u, v⟩ := m1 a o
    exact ⟨c, ⟨u, a, m, o, v⟩, fun t w => ⟨fun ⟨q, e⟩ => h t (by simp [w]) q⁻¹ (by simpa [mul_assoc, Cyc] using conj_mem_cyclicClosure_conj (e.le v) q⁻¹), fun ⟨q, e⟩ => h t (by simp [w]) q (e.ge (conj_mem_cyclicClosure_conj v q))⟩⟩
  refine absurd (Top.orthogonalProcyclicFiniteness_holds p Y.Q Y.g _ _ (4 * Y.g) (c ·) (C.proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf) (fun i => (c1 i).1) (fun i j n => (lt_or_gt_of_ne n).elim (fun h => (c2 _ _ h).1) fun h => (c2 _ _ h).2)
    fun W _ o g a b s i j y y' ⟨t, u⟩ ⟨t', u'⟩ l hl du => ?_) (by omega)
  replace u := u.le (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  replace u' := u'.le (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  obtain ⟨h1, -, -, -, h5⟩ := hI W o
  obtain ⟨e, he⟩ := h5 g a b ⟨s.1, s.2.1, fun P _ _ h α β r => by simp only [funext_iff]; exact s.2.2 P h α β r⟩
  obtain ⟨w, -, hw⟩ := (h1 ((W : Set Y.Q).indicator l)).1 ⟨(continuousOn_univ.1 (Set.union_compl_self (W : Set Y.Q) ▸ (continuousOn_union_iff_of_isOpen o (W.isClosed_of_isOpen o).isOpen_compl).2
    ⟨hl.1.congr fun _ m => Set.indicator_of_mem m l, continuousOn_const.congr fun _ m => Set.indicator_of_notMem m l⟩)), fun y e => Set.indicator_of_notMem e l, fun y e z e' => by simp [e, e', mul_mem e e', hl.2 y e z e']⟩
  have k := u_ho hI o u'.2
  suffices I W y' y = 0 by
    rw [← Set.indicator_of_mem (s := W) u'.2 l, ← hw, he, hw, ← mul_zero e.1, ← this, ← du _ ⟨k.1.continuousOn, k.2.2⟩]
    simp [AbsoluteGrothendieck.SecondMomentModules.om]
  obtain ⟨-, α, a1, a2, a3⟩ := c1 i
  obtain ⟨-, β, b1, b2, b3⟩ := c1 j
  exact kf_z hI o (og β b1 α a1) a2 a3 b2 b3 u u'
end ProPGrothendieck.SO.U

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.DoubleCells
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.SimpleLines

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology Multiplicative ProPGrothendieck.SO.M ProPGrothendieck.SO.SurfaceGraphMultiplier AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {u : MulAut Y.Q} {v : ℤ_[p]ˣ} {x y : Y.Q} {μ : Set Y.Q → ℚ_[p]} {S : Set Y.Q}
theorem at_of (fi : FewFixedPointsSmallMass) (ms : CellsAreClassesStatement) : AtomStatement₃ := by
  intro p hp Y I u v x y μ hI sm nv sq me
  by_contra! z
  obtain ⟨og, z⟩ := z
  simp only [U.Og, not_forall] at og
  obtain ⟨O, cr, g, k, og⟩ := og
  rw [U.pairing_zero_iff hI cr.1] at og
  have nO := C.normal_of_Cr cr
  have m0 : μ (O * {g}) ≠ 0 := fun o => og (PadicInt.coe_eq_zero.1 ((me.2.1 O g k cr.1 (by_contra fun m => og (U.u_off hI cr.1 m _)) (by_contra fun m => og (by rw [(hI O cr.1).2.1, U.u_off hI cr.1 m, neg_zero]))).symm.trans (by rw [o, zero_mul])))
  have cs : ∀ {a b : Y.Q}, a * b⁻¹ ∈ O → μ (O * {a}) = μ (O * {b}) := fun m => congrArg μ (Set.ext fun z => by rw [sk_mc, sk_mc, ← O.mul_mem_cancel_right m]; simp)
  have l1 := Subgroup.topologicalClosure_minimal (.zpowers x) (t := ⟨⟨⟨{c | ∀ z, μ (O * {c * z}) = μ (O * {z})}, fun a b z => by rw [mul_assoc, a, b]⟩, by simp⟩, fun a z => by rw [← a]; simp⟩) (Subgroup.zpowers_le.2 fun z =>
    (congrArg μ (Set.ext fun w => by simpa [mul_assoc] using nO.mem_comm_iff (a := w * z⁻¹) (b := x⁻¹))).trans (me.2.2 _ (sk_co cr.1 z)).1) (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (fun c m z => cs (by simpa using m)) cr.1))
  have l2 := Subgroup.topologicalClosure_minimal (.zpowers y) (t := ⟨⟨⟨{c | ∀ z, μ (O * {z * c}) = μ (O * {z})}, fun a b z => by rw [← mul_assoc, b, a]⟩, by simp⟩, fun a z => by rw [← a]; simp⟩) (Subgroup.zpowers_le.2 fun z =>
    (congrArg μ (by rw [mul_assoc, Set.singleton_mul_singleton])).trans (me.2.2 _ (sk_co cr.1 z)).2.1) (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (fun c m z => cs (nO.conj_mem c m z)) cr.1))
  have cS := sk_cl (x := x) (y := y) (sk_co cr.1 g)
  obtain ⟨T₀, t1, t2, t3⟩ := sk_cs cr (sk_sat (x := x) (y := y) (S := {g}) cr le_rfl)
  have e0 : 0 < ‖μ (DoubleCosetsMeeting x y (O * {g}))‖ := norm_pos_iff.2 (by
    rw [t3 μ me.1, Finset.sum_congr rfl (g := fun _ => μ (O * {g})) fun t m => by
      obtain ⟨c, a, s, b, d, e, rfl⟩ := sk_m.1 (t1 m)
      exact (l2 e _).trans ((l1 a _).trans (cs (sk_mc.1 b))), Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (t2 ⟨g, sk_le (by simp)⟩).card_ne_zero) m0)
  obtain ⟨j, hj⟩ := (((VirtuallySolubleAction.tendsto_aut_pow_apply (C.proP_surfaceGroup Y) Y.sf sm g).mul_const g⁻¹).eventually_mem (cr.1.mem_nhds (by simp))).exists
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e0 (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt))
  replace z := fun t => z t (j + n)
  simp only [pow_add, pow_mul] at z
  replace sq := sk_sq sq (p ^ j)
  replace sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (u ^ p ^ j) := (SO.F.fdM Y).pow_mem sm _
  replace nv : ¬ IsOfFinOrder (v ^ p ^ j) := fun o => nv (o.of_pow (pow_ne_zero _ hp.out.ne_zero))
  generalize u ^ p ^ j = u at *
  obtain ⟨T, hT⟩ := fi p Y I u _ x y μ hI sm nv sq me _ (pow_ne_zero n hp.out.ne_zero)
  choose! N n1 n2 using fun t (m : t ∈ T) => z t ((hT t).2 (sk_le m)) _ e0
  obtain ⟨V, cV, le⟩ := C.exists_Cr_subset_of_isOpen Y (cr.1.inter (isOpen_biInter_finset fun t m => (n1 t m).1)) ⟨O.one_mem, Set.mem_iInter₂.2 fun t _ => (N t).one_mem⟩
  replace n2 := fun t m => n2 t m V (fun w o => Set.mem_iInter₂.1 (le o).2 t m) cV
  have kV := stabilizes_of_isOpen_of_mapsTo cV.1 (cV.2 u sq.1.1)
  have uS : u '' DoubleCosetsMeeting x y (O * {g}) = DoubleCosetsMeeting x y (O * {g}) := by
    rw [sk_im sq, image_rightCoset_eq (stabilizes_of_isOpen_of_mapsTo cr.1 (cr.2 u sq.1.1))]; exact congrArg _ (Set.ext fun z => by rw [sk_mc, sk_mc, ← O.mul_mem_cancel_right hj]; simp)
  have st := sk_sat (x := x) (y := y) (S := {g}) (V := V) cr fun w o => (le o).1
  have dS := doubleCosetsMeeting_idem (x := x) (y := y) (S := O * {g})
  generalize DoubleCosetsMeeting x y (O * {g}) = S at *
  have cT : ∀ s : Finset Y.Q, IsClopen (DoubleCosetsMeeting x y (V * (s : Set Y.Q))) := fun s => sk_cl ⟨((V.isClosed_of_isOpen cV.1).isCompact.mul s.finite_toSet.isCompact).isClosed, cV.1.mul_right⟩
  have ce : ∀ {R t}, DoubleCosetsMeeting x y R = R → (∀ w ∈ V, ∀ s ∈ R, w * s ∈ R) → ∀ z ∈ DoubleCosetsMeeting x y (V * {t}), z ∈ R ↔ t ∈ R := fun {R t} a b z m => by
    obtain ⟨w, r, o⟩ := (sk_v cV).1 m
    obtain ⟨c, c1, s, s1, d, d1, o⟩ := sk_m.1 o
    obtain rfl := s1.symm
    exact ⟨fun h => by simpa [← o, a, mul_assoc] using mul_mul_mem_doubleCosetsMeeting (inv_mem c1) (inv_mem d1) (sk_le (b w r z h)), fun h => inv_mul_cancel_left w z ▸ b _ (inv_mem r) _ (o ▸ a ▸ mul_mul_mem_doubleCosetsMeeting c1 d1 (sk_le h))⟩
  have sl : ∀ s ⊆ T, ‖μ (S ∩ DoubleCosetsMeeting x y (V * (s : Set Y.Q)))‖ < ‖μ S‖ := fun s => by
    classical
    induction s using Finset.induction with
    | empty => simpa [DoubleCosetsMeeting, show μ ∅ = 0 by simpa using me.1 ∅ ∅ isClopen_empty isClopen_empty (by simp)] using e0
    | insert t s _ ih =>
      intro h
      replace ih := ih ((Finset.subset_insert _ _).trans h)
      have a := ce (t := t) dS st
      have b := ce (t := t) (doubleCosetsMeeting_idem (S := (V : Set Y.Q) * (s : Set Y.Q))) (sk_sat cV le_rfl)
      rw [show DoubleCosetsMeeting x y (V * ((insert t s : Finset _) : Set Y.Q)) = DoubleCosetsMeeting x y (V * {t}) ∪ DoubleCosetsMeeting x y (V * (s : Set Y.Q)) by rw [Finset.coe_insert, Set.insert_eq, DoubleCosetsMeeting, Set.mul_union, Set.mul_union, Set.union_mul]; rfl, Set.inter_union_distrib_left]
      by_cases o : t ∈ S ∧ t ∉ DoubleCosetsMeeting x y (V * (s : Set Y.Q))
      · rw [Set.inter_eq_right.2 fun z m => (a z m).2 o.1, me.1 _ _ (sk_cl (sk_co cV.1 t)) (cS.inter (cT s)) (Set.disjoint_left.2 fun z m r => o.2 ((b z m).1 r.2))]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (n2 t (h (Finset.mem_insert_self _ _))) ih)
      rwa [Set.union_eq_right.2 (show S ∩ DoubleCosetsMeeting x y (V * {t}) ⊆ S ∩ DoubleCosetsMeeting x y (V * (s : Set Y.Q)) from fun z m => ⟨m.1, (b z m.2).2 (not_not.1 fun r => o ⟨(a z m.2).1 m.1, r⟩)⟩)]
  have := me.1 _ _ (cS.inter (cT T)) (cS.diff (cT T)) (Set.disjoint_left.2 fun z a b => b.2 a.2)
  rw [Set.inter_union_diff] at this
  refine lt_irrefl _ ((congrArg _ this).trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (sl T le_rfl) ((ms p Y I u _ x y μ hI sm nv sq me _ n (cS.diff (cT T)) (sk_df dS) ?_
    fun z m o => m.2 ((sk_v cV).2 ⟨1, one_mem _, by simpa using (hT z).1 o⟩)).trans_lt hn))))
  rw [Set.image_diff u.injective, uS]
  refine congrArg _ (Set.ext (u.surjective.forall.2 fun z => ?_))
  rw [u.injective.mem_set_image, sk_v cV, sk_v cV, u.surjective.exists (p := fun w => w ∈ V ∧ w * u z ∈ _)]
  refine exists_congr fun w => and_congr (kV.2 w).symm ?_
  rw [← map_mul, ← hT, ← hT, ← Set.image_singleton (f := u), ← sk_im sq, ← MulAut.mul_apply, ← pow_succ, pow_succ', MulAut.mul_apply, u.injective.mem_set_image]
theorem f0_of (s0 : N.S0) : F0 := fun p _ Y u q x h n e => by_contra fun o => n (by
  simpa using s0 p Y u q 1 x o h (e.symm ▸ (exists_padicPower (C.proP_surfaceGroup Y) x 1).elim fun _ => padicPower_one_self) (.inr (by simpa using n)))
theorem s1_of (mx : IntersectionMeasureStatement) (ta : AtomStatement₃) (he : NoAtomAtOne) : N.S1 := by
  intro p hp Y u v a sm hm nv pw
  obtain ⟨I, hI⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist Y
  obtain ⟨μ, me⟩ := mx p Y I a a hI
  refine (ta p Y I u v a a μ hI sm nv ⟨hm, pw, pw⟩ me).resolve_right fun ⟨g, n, o, e, e0, h⟩ => ?_
  obtain ⟨ν, ne⟩ := mx p Y I a (g * a * g⁻¹) hI
  obtain ⟨s1, s2, -⟩ := sk_sq ⟨hm, pw, pw⟩ (p ^ n)
  obtain ⟨ε, -, e1, r, k⟩ := sk_e a
  obtain ⟨c, c1, s, t, d, d1, o⟩ := sk_m.1 o
  obtain rfl := t.symm
  have w : ∀ c ∈ Cyc a, c * (u ^ p ^ n) a * c⁻¹ = (u ^ p ^ n) a := fun c m => by
    obtain ⟨z, rfl⟩ := r.ge m
    rw [← e1, show (u ^ p ^ n) _ = _ from k (u ^ p ^ n).toMonoidHom _ s1.1 s2 1, ← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]
  obtain ⟨N, n1, n2⟩ := he p Y I (MulAut.conj c⁻¹ * u ^ p ^ n) (v ^ p ^ n) a _ ν hI ((SO.F.fdM Y).mul_mem (SO.F.fd_in Y _) ((SO.F.fdM Y).pow_mem sm _)) (fun o => nv (o.of_pow (pow_ne_zero _ hp.out.ne_zero)))
    ⟨one_mul (_ ^ 2 : ℤ_[p]ˣ) ▸ C.multiplier_Hm_mul (C.hasMultiplier_conj_one _) s1, by rwa [MulAut.mul_apply, MulAut.conj_apply, w _ (inv_mem c1)], by
      convert padicPower_conj g s2 using 1; rw [← w d d1]; simp [← o, mul_assoc]⟩ ne e e0
  obtain ⟨V, le, cr, h⟩ := h N n1
  obtain ⟨T, -, -, t⟩ := sk_cs cr (sk_sat (x := a) (y := g * a * g⁻¹) (S := {1}) cr le_rfl)
  have cg : ∀ {S}, IsClopen S → IsClopen (S * {g}) := fun c => ⟨(c.1.isCompact.mul isCompact_singleton).isClosed, c.2.mul_right⟩
  have := C.normal_of_Cr cr
  have := V.quotient_finite_of_isOpen cr.1
  refine (n2 V le cr).not_ge (h.trans_eq (congrArg _ ((congrArg μ (Set.ext fun z => ?_)).trans ((t (fun S => μ (S * {g})) fun S R a b d => by
    rw [Set.union_mul, me.1 _ _ (cg a) (cg b) (by simpa using d.preimage _)]).trans ((Finset.sum_congr rfl fun z _ => mul_right_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 V.index_ne_zero_of_finite)) ?_).trans ((t ν ne.1).symm.trans (by simp)))))))
  · simp only [Set.mul_singleton, Set.image_mul_right, Set.mem_preimage, sk_m, mem_cyc_conj_iff₅]
    exact ⟨fun ⟨c, a, s, b, d, e, o⟩ => ⟨c, a, _, by simpa using b, g * d * g⁻¹, by simpa [mul_assoc] using e, by rw [← o]; group⟩, fun ⟨c, a, s, b, d, e, o⟩ => ⟨c, a, s * g, by simpa using b, _, e, by rw [← inv_mul_cancel_right z g, ← o]; group⟩⟩
  rw [mul_assoc, Set.singleton_mul_singleton, me.2.1 V _ _ cr.1 (V.pow_index_mem _) (Subgroup.Normal.conj_mem ‹_› _ (V.pow_index_mem _) _), ne.2.1 V _ _ cr.1 (V.pow_index_mem _) (Subgroup.Normal.conj_mem ‹_› _ (V.pow_index_mem _) _), conj_pow]
  simp [mul_assoc]
end ProPGrothendieck.SO.FiniteOrbits₃

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LengthBoundStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles

noncomputable section
namespace ProPGrothendieck.SO.H
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {O U : Subgroup Y.Q}
theorem h4_pro (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
theorem continuous_mulAut_conj₄ (q : Y.Q) : Continuous (MulAut.conj q) := show Continuous fun v => q * v * q⁻¹ by fun_prop
theorem mem_of_forall_form_conj_eq (cr : IsOpenCharacteristicSubgroup O) {d : Y.Q} (H : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → ∀ y ∈ O, l (d * y * d⁻¹) = l y) : d ∈ O :=
  have : O.Normal := ⟨fun u hu g => cr.2 (MulAut.conj g) (continuous_mulAut_conj₄ g) u hu⟩
  mem_of_conj_fixes_homology Y.odd (h4_pro Y) (universalStatement_holds p Y.Q Y.g Y.a Y.b _ Y.odd (h4_pro Y) Y.sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨continuous_mulAut_conj₄ q, fun l m _ _ => by simp [om]⟩)) cr.1 H
theorem inv_mul_apply_mem_of_trivial_on_homology (cr : IsOpenCharacteristicSubgroup O) {k} (m : k ∈ HomologyTrivialStabilizer p G O) (q) : q⁻¹ * k q ∈ O := mem_of_forall_form_conj_eq cr fun l h y _ => by
  have : O.Normal := ⟨fun u hu g => cr.2 (MulAut.conj g) (continuous_mulAut_conj₄ g) u hu⟩
  have k2 := (mem_nn_iff.1 m).2.2
  obtain ⟨y, rfl⟩ := k.surjective y
  have := congrFun (k2 _ (ho_comp_mulAut h (continuous_mulAut_conj₄ q⁻¹) fun y => (Subgroup.Normal.mem_comm_iff ‹_›).trans (by simp))) (q * y * q⁻¹)
  rw [show l (k y) = l y from congrFun (k2 l h) y]
  simpa [mul_assoc] using this
theorem h4_mono (cr : IsOpenCharacteristicSubgroup O) (le : O ≤ U) : HomologyTrivialStabilizer p G O ≤ HomologyTrivialStabilizer p G U := fun k m => by
  have f := inv_mul_apply_mem_of_trivial_on_homology cr m
  have : O.Normal := ⟨fun u hu g => cr.2 (MulAut.conj g) (continuous_mulAut_conj₄ g) u hu⟩
  obtain ⟨m, -, k2⟩ := mem_nn_iff.1 m
  have kU : ∀ y, k y ∈ U ↔ y ∈ U := fun y => by rw [← U.mul_mem_cancel_right (y := y) (le (f y))]; simp
  refine mem_nn_iff.2 ⟨m, kU, fun l h => funext fun y => ?_⟩
  by_cases n : y ∈ U
  · obtain ⟨l', h', e⟩ := exists_extension_of_additive_on_open cr.1 (fun y : O => l y) (h.1.comp continuous_subtype_val) fun s t => h.2.2 _ (le s.2) _ (le t.2)
    have w : ∀ y ∈ U, ∀ i : ℕ, l (y ^ i) = i * l y := fun y n i => by
      induction i with
      | zero => simpa using h.2.2 1 (one_mem _) 1 (one_mem _)
      | succ i s => rw [pow_succ, h.2.2 _ (pow_mem n i) _ n, s]; push_cast; ring
    have := O.quotient_finite_of_isOpen cr.1
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (O.index_ne_zero_of_finite)) ?_
    rw [Function.comp, ← w _ n, ← w _ ((kU y).2 n), ← e ⟨_, O.pow_index_mem y⟩, ← e ⟨_, O.pow_index_mem (k y)⟩]
    simpa using congrFun (k2 l' h') (y ^ O.index)
  · exact (h.2.1 _ (mt (kU y).1 n)).trans (h.2.1 _ n).symm
theorem h4_out {s : MulAut Y.Q} (n : s ∉ In Y) : ∃ N, IsOpenCharacteristicSubgroup N ∧ ∀ q, ¬ ∀ y, (q * y * q⁻¹)⁻¹ * s y ∈ N := by
  by_contra! h
  have cr := fun N : OpenNormalSubgroup Y.Q => exists_characteristic_le_of_isProPSurfaceGroup (h4_pro Y) Y.sf N.toSubgroup N.isOpen
  have : Nonempty (OpenNormalSubgroup Y.Q) := ⟨⟨⊤, inferInstanceAs (⊤ : Subgroup Y.Q).Normal⟩⟩
  have cl : ∀ N : OpenNormalSubgroup Y.Q, IsClosed {q | ∀ y, (q * y * q⁻¹)⁻¹ * s y ∈ N} := fun N => by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun y => N.isClosed.preimage (by fun_prop)
  obtain ⟨q, o⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun N : OpenNormalSubgroup Y.Q => {q | ∀ y, (q * y * q⁻¹)⁻¹ * s y ∈ N})
    (fun N N' => ⟨N ⊓ N', fun _ m y => (m y).1, fun _ m y => (m y).2⟩) (fun N => (cr N).elim fun W w => (h W w.2).imp fun q m y => w.1 (m y)) (fun N => (cl N).isCompact) cl
  refine n ⟨q, MulEquiv.ext fun y => inv_mul_eq_one.1 (by_contra fun z => ?_)⟩
  obtain ⟨N, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton (Ne.symm z)
  exact l (Set.mem_iInter.1 o N y) rfl
theorem h4_holds : H4 := by
  intro p _ Y G O _ cr fi
  have : ((In Y).subgroupOf (HomologyTrivialStabilizer p G O)).FiniteIndex := ⟨fi⟩
  choose N c n using fun z : HomologyTrivialStabilizer p G O ⧸ (In Y).subgroupOf (HomologyTrivialStabilizer p G O) => show ∃ N, IsOpenCharacteristicSubgroup N ∧ (z.out.1 ∉ In Y → ∀ q, ¬ ∀ y, (q * y * q⁻¹)⁻¹ * z.out.1 y ∈ N) from
    (em (z.out.1 ∈ In Y)).elim (fun m => ⟨O, cr, fun o => (o m).elim⟩) fun m => (h4_out m).imp fun _ o => ⟨o.1, fun _ => o.2⟩
  have cu : IsOpenCharacteristicSubgroup (O ⊓ ⨅ z, N z) := cr_inf₂ cr ⟨(congrArg IsOpen Subgroup.coe_iInf).mpr (isOpen_iInter_of_finite fun z => (c z).1), fun k d u m => Subgroup.mem_iInf.2 fun z => (c z).2 k d u (Subgroup.mem_iInf.1 m z)⟩
  refine ⟨_, inf_le_left, cu, fun k m => ?_⟩
  let k' : HomologyTrivialStabilizer p G O := ⟨k, h4_mono cu inf_le_left m⟩
  obtain ⟨r, e⟩ : k⁻¹ * (QuotientGroup.mk k' : _ ⧸ (In Y).subgroupOf _).out.1 ∈ In Y := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk k' : _ ⧸ (In Y).subgroupOf _)).symm)
  replace e := eq_inv_mul_iff_mul_eq.1 e
  obtain ⟨q, rfl⟩ : k ∈ In Y := by_contra fun o => n k' (fun i => o (((In Y).mul_mem_cancel_right ⟨r, rfl⟩).1 (by rwa [e]))) r fun y => by
    rw [← e]; exact Subgroup.mem_iInf.1 (inv_mul_apply_mem_of_trivial_on_homology cu m _).2 _
  exact ⟨q, mem_of_forall_form_conj_eq cu fun l h y _ => congrFun ((mem_nn_iff.1 m).2.2 l h) y, rfl⟩
end ProPGrothendieck.SO.H

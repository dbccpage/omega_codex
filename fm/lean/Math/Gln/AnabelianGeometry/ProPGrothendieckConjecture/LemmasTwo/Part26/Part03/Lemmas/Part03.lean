import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel st_lq center_eq_bot_and_topologically_fg st_le)
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_ringAut_extension_fixing_finset₂ {κ Ω : Type} [Field κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] {M : IntermediateField (PadicAlgCl p) Ω} (hC : Cv M ∅) (ι : κ →+* PadicAlgCl p) (S : Finset Ω) :
    ∃ C : Finset κ, ∀ σ : κ ≃+* κ, (∀ a ∈ C, σ a = a) → ∃ (γ : RingAut Ω) (g : RingAut (PadicAlgCl p)), (∀ z ∈ S, γ z = z) ∧ (∀ c, γ (algebraMap _ Ω c) = algebraMap _ Ω (g c)) ∧ ∀ y, ι (σ y) = g (ι y) := by
  classical
  have : CharZero κ := ι.charZero
  obtain ⟨c, hc⟩ := e3_ext hC S
  let _ := ι.toAlgebra
  obtain ⟨w, hw⟩ := exists_isTranscendenceBasis κ (PadicAlgCl p)
  obtain ⟨n, L, u, _, hu, m, hL⟩ := OpenSubgroupCriterionThirdCase.exists_subfield_extend_ringAut_fix_basis hw c
  have := hu.isAlgebraic_field
  obtain ⟨C, h⟩ := OpenSubgroupCriterionThirdCase.exists_extension_of_constants_fixing_finset hu.1 (c.preimage Subtype.val Subtype.val_injective.injOn)
  refine ⟨C, fun σ a => ?_⟩
  obtain ⟨s, s1, s2⟩ := h σ a
  obtain ⟨g, g1, -⟩ := hL s fun l => s2 _ (.inl ⟨l, rfl⟩)
  obtain ⟨γ, c1, c2⟩ := hc g fun z o => (g1 ⟨z, m z o⟩).trans (congrArg Subtype.val (s2 _ (.inr (Finset.mem_coe.2 (Finset.mem_preimage.2 o)))))
  exact ⟨γ, g, c2, c1, fun y => ((g1 (algebraMap κ L y)).trans (congrArg Subtype.val (s1 y))).symm⟩
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P]
omit [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P] in
theorem normal_of_cr {U : Subgroup P} (cr : IsOpenCharacteristicSubgroup U) : U.Normal := ⟨fun u m g => cr.2 (MulAut.conj g) (show Continuous fun x => g * x * g⁻¹ by fun_prop) u m⟩
theorem exists_proP_group_of_layer_faithful (odd : p ≠ 2) {g : ℕ} (sq : ∀ O : OpenSubgroup P, ∃ a b : Fin (O.toSubgroup.index * (g - 1) + 1) → O.toSubgroup, IsProPSurfaceGroup p a b) (U : OpenSubgroup P) (cr : IsOpenCharacteristicSubgroup U.toSubgroup) :
    ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (r : U.toSubgroup →* Y.Q), Continuous r ∧ Function.Surjective r ∧ r.ker = sInf (pcS p U.toSubgroup) ∧ (∀ u, r u = 1 ↔ u.1 ∈ ProPQuotientKernel p U.toSubgroup) ∧
      (∀ φ : MulAut P, Continuous φ → ∃ ψ : MulAut Y.Q, Continuous ψ ∧ ∀ u v : U.toSubgroup, v.1 = φ u → ψ (r u) = r v) ∧
      ∀ d, (∀ u ∈ U, d * u * d⁻¹ * u⁻¹ ∈ ProPQuotientKernel p U.toSubgroup) → d ∈ ProPQuotientKernel p U.toSubgroup := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have n := normal_of_cr cr
  obtain ⟨a, b, sf⟩ := sq U
  have g2 : 2 ≤ g := by
    have := sf.1
    by_contra c
    rw [show g - 1 = 0 by omega] at this
    omega
  obtain ⟨Y, r, yg, rc, rs, rk, -, ac⟩ := proPQuotientCocyclesPass_holds p U.toSubgroup _ a b odd sf
  have ce := center_eq_bot_and_topologically_fg Y
  have kn : r.ker.map U.toSubgroup.subtype = ProPQuotientKernel p U.toSubgroup := by rw [ProPQuotientKernel, st_lq, rk]; rfl
  refine ⟨Y, r, rc, rs, rk, fun u => kn ▸ (Subgroup.mem_map_iff_mem U.toSubgroup.subtype_injective (K := r.ker) (x := u)).symm, fun φ c => ?_, fun d h => ?_⟩
  · have l : ∀ φ : MulAut P, Continuous φ → ∃ ψ : Y.Q →* Y.Q, Continuous ψ ∧ ∀ u v : U.toSubgroup, v.1 = φ u → ψ (r u) = r v := fun φ c => by
      let f : U.toSubgroup →* U.toSubgroup := (φ.toMonoidHom.comp U.toSubgroup.subtype).codRestrict _ fun u => cr.2 φ c _ u.2
      have fc : Continuous f := (c.comp continuous_subtype_val).subtype_mk _
      obtain ⟨q, q1, q2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift r (r.comp f) rc rs (rc.comp fc) fun u hu => rk.ge (Subgroup.mem_sInf.2 fun N o =>
        Subgroup.mem_sInf.1 (rk.le hu) (N.comap f) ((st_lq _).le (M.mk_lq f fc ((st_lq _).ge o))))
      exact ⟨q, q1, fun u v e => (q2 u).trans (congrArg r (Subtype.ext e.symm))⟩
    have c' : Continuous φ.symm := c.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv)
    obtain ⟨q, q1, q2⟩ := l φ c
    obtain ⟨q', -, q3⟩ := l φ.symm c'
    exact ⟨q.toMulEquiv q' (MonoidHom.ext (rs.forall.2 fun u => (congrArg q' (q2 u ⟨_, cr.2 φ c _ u.2⟩ rfl)).trans (q3 _ u (φ.symm_apply_apply _).symm)))
      (MonoidHom.ext (rs.forall.2 fun u => (congrArg q (q3 u ⟨_, cr.2 φ.symm c' _ u.2⟩ rfl)).trans (q2 _ u (φ.apply_symm_apply _).symm))), q1, q2⟩
  · obtain ⟨κ, -, kr⟩ := ac P MulAut.conjNormal (Continuous.subtype_mk (show Continuous fun z : P × U.toSubgroup => z.1 * z.2.1 * z.1⁻¹ by fun_prop) _)
    have ci : Function.Injective (MulAut.conj : Y.Q →* _) := (injective_iff_map_eq_one _).2 fun x o => ce.1.le (Subgroup.mem_center_iff.2 fun g =>
      (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun o g)).symm)
    have ku : ∀ u : U.toSubgroup, κ u = MulAut.conj (r u) := fun u => MulEquiv.ext (rs.forall.2 fun y => by
      rw [← kr, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
      rfl)
    have kd : κ d = 1 := MulEquiv.ext (rs.forall.2 fun y => by
      obtain ⟨z, m, e⟩ := kn.ge (h y y.2)
      rw [← kr, MulAut.one_apply, show MulAut.conjNormal d y = z * y from Subtype.ext (mul_inv_eq_iff_eq_mul.1 e.symm), map_mul, show r z = 1 from m, one_mul])
    have le : U.toSubgroup ≤ MulAut.conj.range.comap κ := fun u m => ⟨_, (ku ⟨u, m⟩).symm⟩
    let W : OpenSubgroup P := ⟨MulAut.conj.range.comap κ, Subgroup.isOpen_mono le U.isOpen⟩
    choose f hf using fun w : W.toSubgroup => (w.2 : ∃ q, MulAut.conj q = κ w)
    let ρ : W.toSubgroup →* Y.Q := .mk' f fun x y => ci (by rw [map_mul, hf, hf, hf, ← map_mul]; rfl)
    have ρu : ρ ∘ Subgroup.inclusion le = r := funext fun u => ci ((hf _).trans (ku u))
    have ρc : Continuous ρ := continuous_of_continuousAt_one ρ
      (((Topology.IsOpenEmbedding.inclusion le (U.isOpen.preimage continuous_subtype_val)).continuousAt_iff (g := ρ) (x := (1 : U.toSubgroup))).1 (by
        show ContinuousAt (ρ ∘ Subgroup.inclusion le) 1
        rw [ρu]
        exact rc.continuousAt))
    obtain ⟨a', b', sf'⟩ := sq W
    have k := st_le sf' Y.sf ρ ρc (Function.Surjective.of_comp (ρu ▸ rs))
    rw [yg, Nat.add_le_add_iff_right, Nat.mul_le_mul_right_iff (by omega)] at k
    have : Finite (P ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have du : d ∈ U.toSubgroup := by
      by_contra c
      exact (Subgroup.index_strictAnti (lt_of_le_of_ne le fun e => c (e.ge ⟨1, by rw [kd, map_one]⟩))).not_ge k
    exact kn.le ⟨⟨d, du⟩, ci (by rw [← ku, map_one]; exact kd), rfl⟩
omit [CompactSpace P] [TotallyDisconnectedSpace P] in
theorem layer_field_carries_proP_group {Ω Q : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] {M L : IntermediateField (PadicAlgCl p) Ω} {h : Ge M →* P} {I} (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ I M ∅ h) (U : OpenSubgroup P)
    (le : M ≤ L) (hy : ∀ s, h s ∈ U ↔ ∀ z ∈ L, s.1 z = z) (r : U.toSubgroup →* Q) (rc : Continuous r) (rs : Function.Surjective r) (rk : r.ker = sInf (pcS p U.toSubgroup)) :
    ∃ (j : Ge L →* Ge M) (f : Ge L →* U.toSubgroup), (∀ t x, (j t).1 x = t.1 x) ∧ (∀ s, h s ∈ U → ∃ t, j t = s) ∧ (∀ t, (f t).1 = h (j t)) ∧ HyperbolicCurves.IsProPCurveGroup p ∅ (r.comp f) := by
  obtain ⟨cv, hc, hs, hk, -⟩ := mc
  have oj : IsOpen (SetLike.coe (U.toSubgroup.comap h)) := U.isOpen.preimage hc
  have cy : Cv L ∅ := AbsoluteGenusZero.cv_of_isOpen_fixing cv le (by convert oj using 1; exact Set.ext fun s => (hy s).symm)
  have := cv.2.2.2.1
  have := cy.2.2.2.1
  have := AbsoluteGenusZero.compactSpace_geometricGroup₂ (M := L)
  have := AbsoluteGenusZero.compactSpace_geometricGroup₂ (M := M)
  have : T2Space (Ω ≃ₐ[M] Ω) := krullTopology_t2
  have : T2Space (Ge M) := T2Space.of_injective_continuous Subtype.val_injective continuous_subtype_val
  obtain ⟨j, jc, je, jr⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup le
  have ji : Function.Injective j := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← je, e, je])
  have rg : j.range = U.toSubgroup.comap h := le_antisymm (by rintro _ ⟨s, rfl⟩; exact (hy _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)) fun s m => jr s ((hy s).1 m)
  have jo : IsOpenEmbedding j := ⟨(jc.isClosedEmbedding ji).isEmbedding, by convert oj using 1; exact congrArg SetLike.coe rg⟩
  let f : Ge L →* U.toSubgroup := (h.comp j).codRestrict _ fun s => rg.le ⟨s, rfl⟩
  have fs : Function.Surjective f := fun x => by
    obtain ⟨s, e⟩ := hs x
    obtain ⟨t, rfl⟩ := rg.ge (show h s ∈ U.toSubgroup from e ▸ x.2)
    exact ⟨t, Subtype.ext e⟩
  have fc : Continuous f := (hc.comp jc).subtype_mk _
  have iz : ∀ V, IsPlaceTrivialOnConstants (PadicAlgCl p) V → ∀ s, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → h s = 1 := fun V v s w => hk.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v (Set.notMem_empty _) s w)
  refine ⟨j, f, je, fun s m => rg.ge m, fun _ => rfl, cy, rc.comp fc, rs.comp fs, le_antisymm (fun t e => ?_) fun t m => rk.ge (Subgroup.mem_sInf.2 fun W ⟨n, a, i, b⟩ =>
    Subgroup.mem_sInf.1 m (W.comap f) ⟨n.comap f, a.preimage fc, ⟨i, by rwa [Subgroup.index_comap_of_surjective _ fs]⟩, fun V v _ s w =>
      show f s ∈ W from (show f s = 1 from Subtype.ext (iz V v _ fun x m => by rw [je]; exact w x m)) ▸ W.one_mem⟩)⟩
  refine Subgroup.mem_sInf.2 fun W o => ?_
  obtain ⟨n, a, ⟨i, b⟩, c⟩ := o
  have kr : f.ker ≤ W := fun t e => by
    let H := W.map j
    have ho : IsOpen (SetLike.coe H) := jo.isOpenMap _ a
    have := H.quotient_finite_of_isOpen ho
    have := Subgroup.finiteIndex_of_finite_quotient (H := H)
    refine (Subgroup.mem_map_iff_mem ji).1 (H.normalCore_le (Subgroup.mem_sInf.1 (hk.le (show h (j t) = 1 from congrArg Subtype.val e)) _ ⟨inferInstance,
      Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen ho)), fun _ _ _ => trivial, fun V w o s n g => ?_⟩))
    obtain ⟨V', w', i'⟩ := exists_place_inertia_conj w n g
    obtain ⟨t, ht⟩ := rg.ge (show h (g * s * g⁻¹) ∈ U.toSubgroup from iz V' w' _ i' ▸ one_mem _)
    exact ⟨t, c V' w' (Set.notMem_empty _) t fun x m => by rw [← je, ht]; exact i' x m, ht⟩
  have cm := Subgroup.comap_map_eq_self kr
  exact cm.le (Subgroup.mem_sInf.1 (rk.le e) (W.map f) ⟨n.map f fs, (fc.isClosedMap.isQuotientMap fc fs).isOpen_preimage.1 (by convert a using 1; exact congrArg SetLike.coe cm),
    i, by rw [← Subgroup.index_comap_of_surjective _ fs, cm, b]⟩)
end ProPGrothendieck.MotivicMarkedExtensions.T1.C

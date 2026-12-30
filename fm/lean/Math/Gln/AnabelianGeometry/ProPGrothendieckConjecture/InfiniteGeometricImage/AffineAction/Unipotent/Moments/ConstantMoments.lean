import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.LogarithmFamily

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SO.H
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Pointwise
private theorem multiplier_Hm_pow {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k : MulAut Y.Q} {u : ℤ_[p]ˣ} (a : HasMultiplier₂ k u) (n : ℕ) : HasMultiplier₂ (k ^ n) (u ^ n) := by
  induction n with
  | zero => exact ⟨continuous_id, fun l m _ _ => by simp⟩
  | succ n i =>
    rw [pow_succ, pow_succ]
    exact ⟨i.1.comp a.1, fun l m c d => (a.2 (l.comp (k ^ n).toMonoidHom) (m.comp (k ^ n).toMonoidHom) (c.comp i.1) (d.comp i.1)).trans ((congrArg _ (i.2 l m c d)).trans (by simp [mul_assoc, mul_left_comm]))⟩
theorem innerOrConstantMoments_of_hypotheses (fx : NormalSubgroupNodeGivesNode) (h2 : ProPGrothendieck.SO.H.H2) (h3 : ProPGrothendieck.SO.H.H3) (h4 : ProPGrothendieck.SO.H.H4) (h5 : ProPGrothendieck.SO.H.H5) : InnerOrConstantMoments := by
  rintro p _ Y _ s q O ⟨⟨inn, E, _, _, _, _, κ, kc, rfl⟩, mo⟩ - - sm hq - fl cr
  obtain ⟨X, ⟨φ, f1, f2⟩, N, ki, H0⟩ := universalFrameExists_holds p Y
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  let X' := hdX X φ ⟨f1, f2⟩
  have H : ∀ k : MulAut Y.Q, Continuous k → (∀ q, (k q)⁻¹ * q ∈ N) → ∃ e, X'.κ (e, 1) = k := fun k c h => (exists_actsOnSecondHomologyBy c).elim fun u t => (H0 k u c (.inl h) t).imp fun e a =>
    MulEquiv.ext fun q => (a.2 _).trans (congrArg k (φ.apply_symm_apply q))
  have k1 : ∀ k ∈ κ.range, Continuous k := by rintro _ ⟨e, rfl⟩; exact kc.comp (.prodMk_right e)
  by_cases go : OrbitsOfAllRanks (κ.range.comap X'.κ)
  · obtain ⟨M, m1, m2⟩ := exists_characteristic_le_of_isProPSurfaceGroup pp Y.sf _ N.isOpen
    have := M.quotient_finite_of_isOpen m2.1
    have cs : ∀ n : ℕ, Continuous (s ^ n) := fun n => n.rec continuous_id fun n i => by rw [pow_succ]; exact i.comp sm.1
    obtain ⟨μ, hm⟩ := (eventually_all.2 fun r : Y.Q ⧸ M => ((tendsto_aut_pow_apply pp Y.sf sm r.out).inv.mul_const r.out).eventually_mem (m2.1.mem_nhds (by simp))).exists
    obtain ⟨e, hx, he⟩ := H0 _ (q ^ p ^ μ) (cs (p ^ μ)) (.inl fun q => m1 (by
      obtain ⟨n, t⟩ := QuotientGroup.mk_out_eq_mul M q
      have := mul_mem (mul_mem (m2.2 _ (cs (p ^ μ)) _ n.2) (hm q)) (inv_mem n.2)
      rw [t] at this
      simpa [mul_assoc] using this)) ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 (multiplier_Hm_pow hq (p ^ μ)).2)
    replace he : X'.κ (e, 1) = s ^ p ^ μ := MulEquiv.ext fun y => (he _).trans (congrArg _ (φ.apply_symm_apply y))
    obtain ⟨w, Θ, tw, nt, op, bn⟩ := exists_logarithm_family_value_at_multiplier p X' (e, 1) (Tendsto.prodMk_nhds ((Continuous.isClosedEmbedding (f := fun x q => X'.κ (x, 1) q) (continuous_pi fun q => X'.con.2.2.comp ((Continuous.prodMk_left _).prodMk continuous_const))
      fun x y h => ki (MulEquiv.ext fun q => by simpa using φ.injective (congrFun h (φ q)))).isInducing.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun q => by
        rw [show X'.κ (1, 1) q = q from DFunLike.congr_fun (map_one X'.κ) q]
        exact ((tendsto_add_atTop_iff_nat μ).2 (tendsto_aut_pow_apply pp Y.sf sm q)).congr fun k => by rw [add_comm, pow_add, pow_mul, ← he, ← map_pow]; rfl)) (by simp))
    have := h5 p X' _ Θ _ O op cr.1 (h2 p X' _ w Θ (by rintro _ ⟨q, rfl⟩; exact inn ⟨q, (X'.inn 1 q).2.1.symm⟩) nt bn go fun ι _ _ ρ ψ V t h c u m q => funext fun j => by
      obtain ⟨n, n0, r, W, a, b, d⟩ := fl V c
      have z : ∀ {T : Module.End ℂ_[p] (Y.Q → ℂ_[p])}, (∀ i, ∀ l ∈ W (i + 1), T l ∈ W (i + 1)) → ∀ i, ∀ l ∈ W i, T l ∈ W i := fun h i l m => by
        cases i with
        | zero => rw [show l = 0 from (Submodule.mem_bot _).1 (a ▸ m), map_zero]; exact zero_mem _
        | succ i => exact h i l m
      have pw : ∀ (k : MulAut Y.Q) (i : ℕ), pb (k ^ i) = pb k ^ i := fun k i => i.rec rfl fun i t => by rw [pow_succ', pow_succ, ← t]; rfl
      have d' := fun i l v => ((d i).2 l v).2.2 _ (inv_mem m)
      refine trace_bc_mul_pow_invariant op t h c n0 a b (fun q => z (T := pb (MulAut.conj q)) fun i l v => ((d i).2 l v).2.1 _ ⟨q, rfl⟩) ?_ q j
      have := pow_mem (S := hhA W) (x := (pb (s ^ n), pb ((X'.κ u)⁻¹ * s ^ n * (X'.κ u)⁻¹⁻¹))) (fun i l => ⟨fun v => ⟨z (fun i l v => ((d i).2 l v).1) i l v, z (fun i l v => by simpa only [sub_add_cancel] using add_mem ((d i).1 (d' i l v)) ((d i).2 l v).1) i l v⟩, d' i l⟩) (p ^ μ)
      rw [Prod.pow_mk, ← pw, ← pw, conj_pow, pow_right_comm, ← he, ← map_pow, inv_inv, ← map_inv, ← map_mul, ← map_mul] at this
      exact this)
    rw [he] at this
    have g := he ▸ (outerLog_eq_log_and_log_exists (X := X') (e, 1)).2
    have tie : F.lm p (zC p q) = ((p : ℂ_[p]) ^ μ)⁻¹ * -w := ((tendsto_add_atTop_iff_nat μ).1 ((tw.const_mul ((p : ℂ_[p]) ^ μ)⁻¹).congr fun k => by
      rw [show X'.χ (e, 1) = q ^ p ^ μ from hx, Units.val_pow_eq_pow_val, map_pow, ← pow_mul, ← pow_add, smul_eq_mul, smul_eq_mul, add_comm μ k, pow_add (p : ℂ_[p]), mul_inv]
      ring)).limUnder_eq
    refine .inr fun j t l => ?_
    rw [tie]
    exact (tj_single_inv_pow_mul g cr.1 l _ j).trans ((congrArg _ (this j t l)).trans (tj_single_inv_pow_mul g cr.1 (IsLocallyConstant.const _) _ j).symm)
  have cl : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] (a : Z → MulAut Y.Q), (Continuous fun z : Z × Y.Q => a z.1 z.2) → IsCompact {z : Z × E | κ z.2 = a z.1} := fun a c => IsClosed.isCompact (by
    simp only [MulEquiv.ext_iff, Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_eq (kc.comp (continuous_snd.prodMk continuous_const)) (c.comp (continuous_fst.prodMk continuous_const)))
  obtain ⟨V, d, c, nd⟩ := h3 p X' _ (by
    convert ((cl _ X'.con.2.2).image continuous_fst).isClosed using 1
    exact Set.ext fun x => ⟨fun ⟨e, h⟩ => ⟨(x, e), h, rfl⟩, by rintro ⟨z, h, rfl⟩; exact ⟨_, h⟩⟩) go
  let D := (HomologyTrivialStabilizer p κ.range V).comap κ
  let J := (In Y).comap κ
  have mD : ∀ e, e ∈ D ↔ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → l ∘ κ e = l := fun e => mem_nn_iff.trans ⟨fun h => h.2.2, fun h => ⟨⟨e, rfl⟩, apply_mem_iff_of_cr c (k1 _ ⟨e, rfl⟩), h⟩⟩
  have : D.Normal := ⟨fun e m g => (mD _).2 fun l h => funext fun y => by
    have := congrFun ((mD e).1 m (l ∘ κ g) ⟨h.1.comp (k1 _ ⟨g, rfl⟩), fun x o => h.2.1 _ (mt (apply_mem_iff_of_cr c (k1 _ ⟨g, rfl⟩) x).1 o), fun x o z o' => by
      rw [Function.comp, map_mul]; exact h.2.2 _ (c.2 _ (k1 _ ⟨g, rfl⟩) _ o) _ (c.2 _ (k1 _ ⟨g, rfl⟩) _ o')⟩) (κ g⁻¹ y)
    simpa using this⟩
  have : (In Y).Normal := ⟨by rintro _ ⟨q, rfl⟩ c; exact ⟨c q, by ext; simp⟩⟩
  have cD : IsClosed (D : Set E) := by
    simp only [show (D : Set E) = {e | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → l ∘ κ e = l} from Set.ext mD, Set.ofPred_forall, funext_iff]
    exact isClosed_iInter fun l => isClosed_iInter fun h => isClosed_iInter fun y => isClosed_eq (h.1.comp (kc.comp (.prodMk_left y))) continuous_const
  have cJ : IsCompact (J : Set E) := by
    convert (cl MulAut.conj (show Continuous fun z : Y.Q × Y.Q => z.1 * z.2 * z.1⁻¹ by fun_prop)).image continuous_snd using 1
    exact Set.ext fun x => ⟨fun ⟨q, h⟩ => ⟨(q, x), h.symm, rfl⟩, by rintro ⟨z, h, rfl⟩; exact ⟨_, h.symm⟩⟩
  have ix : (In Y).relIndex ((D ⊔ J).map κ) ≠ 0 := fun z => by
    obtain ⟨x, h⟩ := fx p Y ((D ⊔ J).map κ) _ ⟨fun k m => (inn m).elim fun e o => ⟨e, Subgroup.mem_sup_right (show κ e ∈ In Y from o ▸ m), o⟩, ↥(D ⊔ J), _, _, inferInstance,
      isCompact_iff_compactSpace.1 (Subgroup.mul_normal D J ▸ cD.isCompact.mul cJ), κ.comp (Subgroup.subtype _), kc.comp (continuous_subtype_val.prodMap continuous_id), by rw [MonoidHom.range_comp, Subgroup.range_subtype]⟩
      ⟨inn, E, _, _, ‹_›, ‹_›, κ, kc, rfl⟩ (Subgroup.map_le_range _ _) (by rintro _ ⟨e, rfl⟩; exact Subgroup.le_normalizer_map κ ⟨e, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) z
      (fun k m => mo.2.1 k (Subgroup.map_le_range _ _ m)) d (nd_of_relIndex_ne_zero (fun z => by
        have o : IsOpen (X'.κ.range.comap κ : Set E) := Subgroup.isOpen_of_mem_nhds (g := 1) _ ((isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e q => (κ e q)⁻¹ * q ∈ N)
          fun q _ => ((kc.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem N.mem_nhds_one).mono fun e h => (H _ (k1 _ ⟨e, rfl⟩) fun q => h q trivial).elim fun _ t => ⟨_, t⟩)
        have := Subgroup.quotient_finite_of_isOpen _ o
        have := V.quotient_finite_of_isOpen c.1
        rw [← Subgroup.relIndex_comap] at z
        refine Subgroup.relIndex_inf_ne_zero (H := X'.κ.range.comap κ) (K := D) (fun z => Subgroup.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero z)) (fun z => ?_)
          (Subgroup.relIndex_eq_zero_of_le_left (H := X'.κ.range.comap κ ⊓ D) (fun e ⟨⟨x, a⟩, b⟩ => by exact ⟨⟨x, ⟨e, a.symm⟩, a⟩, b.2⟩) z)
        rw [Subgroup.relIndex_sup_left, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self inn, ← Subgroup.index_comap] at z
        refine V.index_ne_zero_of_finite (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun q v => mem_nn_iff.2 ⟨inn ⟨q, rfl⟩, apply_mem_iff_of_cr c (k1 _ (inn ⟨q, rfl⟩)), fun l h => funext fun y => ?_⟩))
        by_cases w : y ∈ V
        · have := h.2.2 _ (mul_mem (mul_mem v w) (inv_mem v)) _ v
          rw [inv_mul_cancel_right, h.2.2 _ v _ w, add_comm] at this
          exact (add_right_cancel this).symm
        · exact (h.2.1 _ (mt (apply_mem_iff_of_cr c (k1 _ (inn ⟨q, rfl⟩)) y).1 w)).trans (h.2.1 _ w).symm) nd)
    exact mo.2.2 x h
  obtain ⟨U, u1, u2⟩ := exists_characteristic_le_of_isProPSurfaceGroup pp Y.sf (O ⊓ V) (cr.1.inter c.1)
  obtain ⟨U', a, b, t⟩ := h4 p Y _ U ⟨inn, E, _, _, ‹_›, ‹_›, κ, kc, rfl⟩ u2 fun z => ix (Subgroup.relIndex_eq_zero_of_le_right ((Nn_mono_of_cr k1 c u2 (u1.trans inf_le_right)).trans fun k m =>
    m.1.elim fun e o => ⟨e, Subgroup.mem_sup_left (show κ e ∈ _ from o ▸ m), o⟩) z)
  exact .inl ⟨U', b, t⟩
end ProPGrothendieck.SO.A.U

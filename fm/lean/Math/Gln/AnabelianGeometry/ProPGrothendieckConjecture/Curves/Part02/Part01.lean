import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part27

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ Multiplicative ProPGrothendieck.CurveTowers.F PadicInt ProPGrothendieck.SurfaceActionWeightCriterion Filter
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_characters_eq_prod_conj_level_succ {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {τ : Y.Q →* Multiplicative ℤ_[p]} (c : Continuous τ) {T : Y.Q} (T1 : τ T = ofAdd 1) {η : Y.Q → ℤ_[p]} (hη : IsHom p ⊤ η)
    (o : SecondMomentModules.om p (tp Y.a) (tp Y.b) η (fun d => toAdd (τ d)) = 0) : ∃ e : ∀ k, CyclicTowerLevel τ k →* Multiplicative ℤ_[p], (∀ d, toAdd (e 0 d) = η d) ∧ ∀ k, Continuous (e k) ∧ ∀ (d : CyclicTowerLevel τ k) (d' : Fin p → CyclicTowerLevel τ (k + 1)),
      (∀ i, (d' i).1 = (T ^ (i * p ^ k))⁻¹ * d * T ^ (i * p ^ k)) → e k d = ∏ i, e (k + 1) (d' i) := by
  classical
  have S := isProPSurfaceGroup_surfaceSystem_top Y.sf
  have mem : ∀ k d, d ∈ CyclicTowerLevel τ k ↔ (p : ℤ_[p]) ^ k ∣ toAdd (τ d) := fun k d => Ideal.mem_span_singleton
  have op : ∀ k, IsOpen (CyclicTowerLevel τ k : Set Y.Q) := fun k => by
    convert (FreeQuotientUniqueCurveFinGen.a2_op k).preimage (continuous_toAdd.comp c) using 1
    exact Set.ext (mem k)
  obtain ⟨π, hπ, he⟩ := u0_h2_dual p S
  obtain ⟨s, -, hs⟩ := exists_coords_eq_of_dual_homs p isOpen_univ π hπ he (Sum.elim (fun i => -η (tp Y.b i)) fun i => η (tp Y.a i))
  have ks : ∀ m, IsHom p ⊤ m → m s = SecondMomentModules.om p (tp Y.a) (tp Y.b) η m := fun m hm => by
    rw [u0_h2_rep p S hπ he hm s trivial, Fintype.sum_sum_type, SecondMomentModules.om, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hs, Sum.elim_inl, Sum.elim_inr]; ring
  choose h a b S' e using fun k => IR.exists_system_form_eq_index_mul (proP_su_group Y) S _ (op k)
  choose l hl kl using fun k => u0_h2_orthExists p (S' k) ((mem k s).2 ((ks _ (isHom_top_toAdd_of_continuous c)).trans o ▸ dvd_zero _))
  refine ⟨fun k => c1M (hl k), fun d => eqOn_of_pairing_eq (S' 0) (hl 0) (h2_hom_restrict p hη) (fun m hm => ?_) d d.2, fun k => ⟨continuous_ofAdd.comp (hl k).1.domRestrict, fun d d' q => ?_⟩⟩
  · have z : CyclicTowerLevel τ 0 = ⊤ := top_unique fun d _ => (mem 0 d).2 (by simp)
    rw [kl 0 m hm, e 0 _ _ hη (z ▸ hm), ks m (z ▸ hm), Subgroup.index_eq_one.2 z, Nat.cast_one, one_mul]
  have : (CyclicTowerLevel τ (k + 1)).Normal := Subgroup.normal_comap _
  have := (CyclicTowerLevel τ (k + 1)).quotient_finite_of_isOpen (op _)
  have := (CyclicTowerLevel τ (k + 1)).finiteIndex_of_finite_quotient
  have p0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have w : ∀ i : ℕ, toAdd (τ (T ^ (i * p ^ k))) = p ^ k * i := fun i => by simp [T1, mul_comm]
  let u : Fin p → CyclicTowerLevel τ k := fun i => ⟨T ^ (i * p ^ k), (mem _ _).2 ⟨_, w i⟩⟩
  have x : ∀ i (d : CyclicTowerLevel τ k) r, toAdd (τ d) = p ^ k * r → ((u i : _ ⧸ (CyclicTowerLevel τ (k + 1)).subgroupOf (CyclicTowerLevel τ k)) = d ↔ ((i : ℕ) : ZMod p) = toZMod r) := fun i d r y => by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, toAdd_mul, toAdd_inv, w, y, ← mul_neg, ← mul_add, pow_succ, mul_dvd_mul_iff_left p0,
      ← FreeQuotientUniqueCurveFinGen.a2_z, map_add, map_neg, map_natCast, neg_add_eq_zero]
  have := c1_step S (fun d m => (mem _ _).2 ((pow_dvd_pow _ k.le_succ).trans ((mem _ _).1 m))) (op _) (S' k) (S' _) (e k) (e _) u ⟨fun i j y => by
      have := (x i _ _ (w j)).1 y
      rw [map_natCast, ZMod.natCast_eq_natCast_iff] at this
      exact Fin.ext (this.eq_of_lt_of_lt i.2 j.2), QuotientGroup.mk_surjective.forall.2 fun d => by
      obtain ⟨r, y⟩ := (mem _ _).1 d.2
      exact ⟨⟨_, ZMod.val_lt (toZMod r)⟩, (x _ d r y).2 (ZMod.natCast_zmod_val _)⟩⟩ (hl k) (hl _) (kl k) (kl _) d (by
      have := (d' ⟨0, hp.out.pos⟩).2
      rw [q] at this
      simpa using this)
  exact this.trans ((Finset.sum_congr rfl fun i _ => congrArg (l (k + 1)) (q i).symm).trans (toAdd_prod ..).symm)
theorem c1_of (ds : G.ResidueDiscLemma) (_ : G.TowerFrameLemma) (a1 : G.A1) (_ : O.DiscPointsLemma) (_ : O.SheetsOfOneRadius₂) (_ : O.PoleRemovalLemma) (_ : O.KummerRootsExist₂) (_ : O.DiscEquivariance) : C1 := by
  intro p hp Y T v D x fu na vc xm dx ζ _ gd iv hζ t m oy rt kt lg
  have a3 := G.a3_of ds a1
  have a4 := G.a4_of s0_holds y_ET ds a1 a3
  have d1 := G.d1_of s0_holds
  have ht : ∀ d, t d = 1 ↔ d ∈ G.AuxiliaryGroupSubset T v := Set.ext_iff.1 kt
  have n := ((G.a5_of s0_holds kummerNormalForm_holds y_ST a1 a3 a4 d1 (G.d3_of s0_holds kummerNormalForm_holds y_ST ds a1 a4 d1) G.logarithmicFormsLemma_holds p Y T v D x fu na vc xm dx oy).2 ⊤ fun _ _ => trivial).2.2
  simp only [← ht] at n
  rw [show (⊤ : OpenSubgroup Y.Q).toSubgroup.index = 1 from Subgroup.index_top, one_mul, Nat.sub_add_cancel (one_le_two.trans Y.sf.1)] at n
  have S := isProPSurfaceGroup_surfaceSystem_top Y.sf
  have ku := fun {l} (hl : IsHom p ⊤ l) k => kummerFormExists_holds p Y T v D ζ t x na vc hζ rt iv ht gd.1 dx ⊤ (c1M hl) x k (continuous_ofAdd.comp hl.1.domRestrict) gd.1
  have ad : ∀ a b : T.KK, v a < 1 → v b < 1 → v (a - b) < 1 := fun a b ha hb => by rw [sub_eq_add_neg]; exact (na _ _).trans_lt (max_lt ha (by rwa [v.map_neg]))
  have vp : v (p ^ 1 * D x) < 1 := by
    rw [dx, mul_one, pow_one, ← map_natCast (algebraMap (Qb p) _), vc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (hζ 1).1
  have km : ∀ {l} (hl : IsHom p ⊤ l) y, Km T ζ (c1M hl) 1 y ↔ y ≠ 0 ∧ ∀ d, T.af d y = AddChar.zmodChar p z1.pow_eq_one (toZMod (l d)) • y := fun {l} hl y => by
    have : ∀ r : ℤ_[p], AddChar.zmodChar p z1.pow_eq_one (toZMod r) = ζ 1 ^ r.appr 1 := fun r => by
      rw [← AddChar.zmodChar_apply' z1.pow_eq_one, ← map_natCast (toZMod (p := p)), sub_eq_zero.1 ((map_sub toZMod r (r.appr 1)).symm.trans ((FreeQuotientUniqueCurveFinGen.a2_z _).2 (by simpa using Ideal.mem_span_singleton.1 (appr_spec 1 r))))]
    simp only [this]
    exact and_congr_right' ⟨fun h d => h ⟨d, trivial⟩, fun h d => h d⟩
  have sm : ∀ {l} (hl : IsHom p ⊤ l) y, (∀ d, t d = 1 → l d = 0) → Km T ζ (c1M hl) 1 y → v (p ^ 1 * D y / y) < 1 := fun hl y h k => by
    obtain ⟨j, b, c⟩ := ((((ku hl 1).2 1).1 y k vp).2.and (((ku hl 1).2 1).2 (fun d => h d) one_pos).2).exists
    obtain ⟨w, hw⟩ := (ku hl j).1
    simpa using ad _ _ (c w hw) (b w hw)
  have t1 : ∀ {l}, IsHom p ⊤ l → ∀ d, t d = 1 → l (t d) = 0 := fun hl d e => e ▸ isHom_map_one₂ p hl
  have cl : ∀ m, TowerFunctionCondition T v D m → ∃ l, ∃ hl : IsHom p ⊤ l, (∃ d, t d = 1 ∧ IsUnit (l d)) ∧ ∀ f (hf : IsHom p ⊤ f) c, IsLeadApproximation T v D ζ (c1M (c1_lin hl (isHom_comp_continuous₂ hf rt.1) c)) m 1 := by
    rintro _ ⟨v1, y, ym, rfl⟩
    have y0 : y ≠ 0 := fun e => by simp [e] at v1
    have z2 := z1.map_of_injective (algebraMap (Qb p) T.KK).injective
    choose i _ hi using fun d => z2.eq_pow_of_pow_eq_one (ξ := T.af d y / y) (by rw [div_pow, ← map_pow, (tower_mem_fixedField_iff T ⊤ _).1 ym d trivial, div_self (pow_ne_zero _ y0)])
    replace hi : ∀ d, T.af d y = AddChar.zmodChar p z1.pow_eq_one (i d) • y := fun d => by rw [AddChar.zmodChar_apply', Algebra.smul_def, map_pow, hi, div_mul_cancel₀ _ y0]
    have ij : ∀ a b : ZMod p, AddChar.zmodChar p z1.pow_eq_one a • y = AddChar.zmodChar p z1.pow_eq_one b • y → a = b := fun a b e =>
      ZMod.val_injective _ (z1.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) (smul_left_injective _ y0 e))
    obtain ⟨l, hl, e⟩ := c1_lift S (.mk' (fun d => ofAdd (i d : ZMod p)) fun a b => ij _ (i a + i b) (by
      rw [AddChar.map_add_eq_mul, mul_comm, mul_smul, ← hi, ← fieldAction_smul, ← hi]; exact (hi _).symm.trans (by rw [Subgroup.coe_mul, map_mul]; rfl))) (c1_lc _ (Subgroup.isOpen_mono
        (H₁ := ((MulAction.stabilizer _ y).comap T.af).subgroupOf ⊤) (fun d o => ij _ 0 ((hi d).symm.trans (o.trans (by simp)))) ((T.lin.2 y).preimage continuous_subtype_val)))
    replace e : ∀ d, toZMod (l d) = i d := fun d => e ⟨d, trivial⟩
    refine ⟨l, hl, by_contra fun u => (sm (isHom_comp_continuous₂ hl rt.1) y (t1 hl) ((km _ y).2 ⟨y0, fun d => ?_⟩)).ne (by rwa [pow_one]), fun f hf c => ?_⟩
    · have : toZMod (l ((t d)⁻¹ * d)) = 0 := ker_toZMod.ge fun w => u ⟨_, by simp [rt.2.1], w⟩
      rw [hl.2 _ trivial _ trivial, isHom_map_inv₃ p hl trivial, map_add, map_neg, neg_add_eq_zero] at this
      rw [this, e, hi]
    have z : IsHom p ⊤ fun _ : Y.Q => (0 : ℤ_[p]) := ⟨continuousOn_const, by simp⟩
    have hg := c1_lin z (isHom_comp_continuous₂ hf rt.1) c
    obtain ⟨w, hw⟩ := (ku hg 1).1
    have b := sm hg w (fun d o => by simp [t1 hf d o]) hw
    obtain ⟨w0, hw⟩ := (km hg w).1 hw
    obtain ⟨k1, k2⟩ := ((ku (c1_lin hl (isHom_comp_continuous₂ hf rt.1) c) 1).2 1).1 (y * w) ((km _ _).2 ⟨mul_ne_zero y0 w0, fun d => by
      rw [map_mul, hi, hw, zero_add, map_add, e, AddChar.map_add_eq_mul, smul_mul_smul_comm]⟩) vp
    refine ⟨k1, k2.mono fun j h u hu => ?_⟩
    convert ad _ _ (h u hu) ((v.map_neg _).trans_lt b) using 2
    rw [D.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  obtain ⟨l, hl, ⟨d, d1, d2⟩, ld⟩ := cl m lg
  have hτ := c1_lin hl (isHom_comp_continuous₂ hl rt.1) (-1)
  let τ : Y.Q →* Multiplicative ℤ_[p] := (c1M hτ).comp Subgroup.topEquiv.symm.toMonoidHom
  have tc : Continuous τ := continuousOn_univ.1 hτ.1
  have t0 : ∀ d, l (t d) + -1 * l (t (t d)) = 0 := fun d => by simp [rt.2.1]
  obtain ⟨T₀, u1, u2⟩ : l d * ↑d2.unit⁻¹ ∈ l '' t.ker := denseRange_natCast.induction_on (p := fun r => l d * r ∈ l '' t.ker) _
    (((isClosed_eq rt.1 continuous_const).isCompact.image (continuousOn_univ.1 hl.1)).isClosed.preimage (continuous_const_mul _)) fun j => ⟨d ^ j, pow_mem d1 j, (isHom_map_pow₂ p hl trivial j).trans (mul_comm _ _)⟩
  have u3 : l T₀ + -1 * l (t T₀) = 1 := by rw [u2, t1 hl _ u1, d2.mul_val_inv, mul_zero, add_zero]
  refine ⟨τ, T₀, by rintro _ ⟨d, rfl⟩; exact t0 d, ld l hl (-1), (ht _).1 u1, u3, fun m' lg' => ?_⟩
  obtain ⟨l', hl', -, ld'⟩ := cl m' lg'
  obtain ⟨f, hf, w, hw⟩ := exists_isHom_isUnit_om_comp S rt.1 rt.2.1 n hτ t0 u1 u3
  obtain ⟨e, e1, e2⟩ := exists_characters_eq_prod_conj_level_succ tc u3 (c1_lin hl' (isHom_comp_continuous₂ hf rt.1) (-SecondMomentModules.om p (tp Y.a) (tp Y.b) l' (fun d => toAdd (τ d)) * ↑w⁻¹)) (by
    replace hw : w = SecondMomentModules.om p (tp Y.a) (tp Y.b) (fun d => f (t d)) fun d => toAdd (τ d) := hw
    have : ∀ c, SecondMomentModules.om p (tp Y.a) (tp Y.b) (fun d => l' d + c * f (t d)) (fun d => toAdd (τ d)) = SecondMomentModules.om p (tp Y.a) (tp Y.b) l' (fun d => toAdd (τ d)) + c * w := fun c => by
      simp only [hw, SecondMomentModules.om, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, Units.inv_mul_cancel_right, add_neg_cancel])
  exact ⟨e, ⟨(e2 0).1, (ld' f hf _).2.mono fun j h y hy => h y ⟨hy.1, fun d => (hy.2 ⟨d, Ideal.mem_span_singleton.2 (by simp)⟩).trans (by rw [e1]; rfl)⟩⟩, e2⟩
end ProPGrothendieck.CurveTowers.C

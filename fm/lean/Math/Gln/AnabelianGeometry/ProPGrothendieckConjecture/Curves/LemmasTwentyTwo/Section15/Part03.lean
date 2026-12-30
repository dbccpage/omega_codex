import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ Multiplicative ProPGrothendieck.CurveTowers.F PadicInt ProPGrothendieck.SurfaceActionWeightCriterion Filter
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.C
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
theorem characterKernel_c1 (ds : G.ResidueDiscLemma) (a1 : G.A1) (fu : T.IsFreeOnPlacesWithGenus Y.g) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (xm : x ∈ fx (Qb p) T.af ⊤) (dx : D x = 1) {ζ : ℕ → Qb p} (iv : ∀ d a, v (T.af d a) = v a)
    (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (z1 : IsPrimitiveRoot (ζ 1) p) {t : Y.Q →* Y.Q} (oy : G.IsTowerFrame T v D x ⊤) (rt : IsRetractionOfRank Y.g t) (kt : (t.ker : Set Y.Q) = G.AuxiliaryGroupSubset T v) {y} (v1 : v (p * D y / y) = 1) (ym : y ^ p ∈ fx (Qb p) T.af ⊤) :
    ∃ (τ : Y.Q →* Multiplicative ℤ_[p]) (T₀ : _), (∃ l : Y.Q → ℤ_[p], (∀ d, T.af d y = AddChar.zmodChar p z1.pow_eq_one (toZMod (l d)) • y) ∧ ∀ d, toAdd (τ d) = l d + -1 * l (t d)) ∧ t.range ≤ τ.ker ∧
      IsLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) (p * D y / y) 1 ∧ T₀ ∈ G.AuxiliaryGroupSubset T v ∧ τ T₀ = ofAdd 1 ∧ ∀ y', v (p * D y' / y') = 1 → y' ^ p ∈ fx (Qb p) T.af ⊤ → ∃ e, IsNormCompatibleOverForm T v D ζ τ T₀ (p * D y' / y') e := by
  have gd := oy.1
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
  have cl : ∀ y, v (p * D y / y) = 1 → y ^ p ∈ fx (Qb p) T.af ⊤ → ∃ l, ∃ hl : IsHom p ⊤ l, (∀ d, T.af d y = AddChar.zmodChar p z1.pow_eq_one (toZMod (l d)) • y) ∧ (∃ d, t d = 1 ∧ IsUnit (l d)) ∧
      ∀ f (hf : IsHom p ⊤ f) c, IsLeadApproximation T v D ζ (c1M (c1_lin hl (isHom_comp_continuous₂ hf rt.1) c)) (p * D y / y) 1 := by
    intro y v1 ym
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
    refine ⟨l, hl, fun d => e d ▸ hi d, by_contra fun u => (sm (isHom_comp_continuous₂ hl rt.1) y (t1 hl) ((km _ y).2 ⟨y0, fun d => ?_⟩)).ne (by rwa [pow_one]), fun f hf c => ?_⟩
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
  obtain ⟨l, hl, hy, ⟨d, d1, d2⟩, ld⟩ := cl y v1 ym
  have hτ := c1_lin hl (isHom_comp_continuous₂ hl rt.1) (-1)
  let τ : Y.Q →* Multiplicative ℤ_[p] := (c1M hτ).comp Subgroup.topEquiv.symm.toMonoidHom
  have tc : Continuous τ := continuousOn_univ.1 hτ.1
  have t0 : ∀ d, l (t d) + -1 * l (t (t d)) = 0 := fun d => by simp [rt.2.1]
  obtain ⟨T₀, u1, u2⟩ : l d * ↑d2.unit⁻¹ ∈ l '' t.ker := denseRange_natCast.induction_on (p := fun r => l d * r ∈ l '' t.ker) _
    (((isClosed_eq rt.1 continuous_const).isCompact.image (continuousOn_univ.1 hl.1)).isClosed.preimage (continuous_const_mul _)) fun j => ⟨d ^ j, pow_mem d1 j, (isHom_map_pow₂ p hl trivial j).trans (mul_comm _ _)⟩
  have u3 : l T₀ + -1 * l (t T₀) = 1 := by rw [u2, t1 hl _ u1, d2.mul_val_inv, mul_zero, add_zero]
  refine ⟨τ, T₀, ⟨l, hy, fun _ => rfl⟩, by rintro _ ⟨d, rfl⟩; exact t0 d, ld l hl (-1), (ht _).1 u1, u3, fun y' v' ym' => ?_⟩
  obtain ⟨l', hl', -, -, ld'⟩ := cl y' v' ym'
  obtain ⟨f, hf, w, hw⟩ := exists_isHom_isUnit_om_comp S rt.1 rt.2.1 n hτ t0 u1 u3
  obtain ⟨e, e1, e2⟩ := exists_characters_eq_prod_conj_level_succ tc u3 (c1_lin hl' (isHom_comp_continuous₂ hf rt.1) (-SecondMomentModules.om p (tp Y.a) (tp Y.b) l' (fun d => toAdd (τ d)) * ↑w⁻¹)) (by
    replace hw : w = SecondMomentModules.om p (tp Y.a) (tp Y.b) (fun d => f (t d)) fun d => toAdd (τ d) := hw
    have : ∀ c, SecondMomentModules.om p (tp Y.a) (tp Y.b) (fun d => l' d + c * f (t d)) (fun d => toAdd (τ d)) = SecondMomentModules.om p (tp Y.a) (tp Y.b) l' (fun d => toAdd (τ d)) + c * w := fun c => by
      simp only [hw, SecondMomentModules.om, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, Units.inv_mul_cancel_right, add_neg_cancel])
  exact ⟨e, ⟨(e2 0).1, (ld' f hf _).2.mono fun j h y hy => h y ⟨hy.1, fun d => (hy.2 ⟨d, Ideal.mem_span_singleton.2 (by simp)⟩).trans (by rw [e1]; rfl)⟩⟩, e2⟩
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.G in
theorem rg_fx_comap_of_forall_rg {X : CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ) (ds : G.ResidueDiscLemma) (pa : ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s) (U : OpenSubgroup X.F) (ξ : A) (m : ξ.1 ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ)) (k : ∀ w, W.X.IsRegularFormAt X w (r ξ)) :
    ReducesToRegularForm v D (fx (Qb p) T.af (U.toSubgroup.comap ρ)) ξ := ⟨m, fun W' s P u => by
  have gd := (condition_comap_openSubgroup h U).1
  obtain ⟨W, w, e⟩ := p0_dn h P
  obtain ⟨z, hz⟩ := pa W w
  obtain ⟨z, z1, rfl⟩ := p0_K h U (b := z) fun γ _ => hz.2.1 γ trivial
  have u0 := (uniformizer_of_extendsImageOnConstants h P e (p0_in h _) z1 hz).1
  obtain ⟨B, t, φ, c, u', ft, b, -⟩ := (ds p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx (U.comap ρ h.c) gd).2 W' P
  have vs := (exists_pow_mul_mem_of_gauss_norm h.na (fun a i j => (gd.2.2 W' P a i j).imp fun b l => ⟨c.ge l.1, l.2⟩) t u'.1 φ ft fun a => (b a).2.1).1
  have vd : ∀ s, IsParameterAt (fx (Qb p) T.af (U.toSubgroup.comap ρ)) W' s → v (D s) = 1 := fun s u => by
    have := residueNotPthPower_of_isParameterAt P u' vs u
    rw [(s0_der h.na h.vc gd.1 s u.1 this.2.1).1 this, h.dx, map_one]
  have q : ∀ s, IsParameterAt (fx (Qb p) T.af (U.toSubgroup.comap ρ)) W' s → W'.valuation (D s) = W'.valuation (D t) := fun s u => by
    have := a1_par P gd h.dx u u' (fun o => by simp [o] at vs) (vd _ u') fun a n => let ⟨a', i, _⟩ := (b ⟨a, c.ge n⟩).2.2.2; ⟨a', (a1_lr P (c.le a'.2)).2, i⟩
    rw [map_div₀] at this
    exact eq_of_div_eq_one this
  obtain ⟨f, f1, f2⟩ := p0_div h ξ (b := ⟨_, derivation_apply_mem_subring h z⟩) fun o => ((h.ker _).1 o).ne (vd _ u0)
  have := (e f).2 (by rw [f2, ← h.der z ⟨_, derivation_apply_mem_subring h z⟩ rfl]; exact k W _ hz)
  rw [f1, ← W'.valuation_le_one_iff, map_div₀] at this
  rw [← W'.valuation_le_one_iff, map_div₀, q s u, ← q _ u0]
  exact this⟩
end ProPGrothendieck.CurveTowers.V

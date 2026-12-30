import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part52
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part53
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.TameInertia

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open Polynomial in
theorem pt_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {R M : Subring F}
    (cM : ∀ c : Qb p, algebraMap _ F c ∈ M) (le : M ≤ R) (φ : R →+* ℂ_[p]) (φc : ∀ c, φ ⟨_, le (cM c)⟩ = c) (h : ∀ y : R, y.1 ∈ M → v y < 1 → ‖φ y‖ < 1) (S : Finset R) (l : ∀ y ∈ S, v y < 1)
    (i : ∀ c, (∏ y ∈ S, (⟨_, le (cM c)⟩ - y)).1 ∈ M) {y : R} (m : y ∈ S) : ‖φ y‖ < 1 := by
  have : ‖φ y‖ < 1 ∨ 1 ≤ ‖∏ b ∈ S, (φ y - φ b)‖ := (UniformSpace.Completion.denseRange_coe (α := Qb p)).induction_on (p := fun w => ‖w‖ < 1 ∨ 1 ≤ ‖∏ b ∈ S, (w - φ b)‖) (φ y)
    (IsClosed.union (s₁ := {w : ℂ_[p] | ‖w‖ < 1}) (by simpa [Metric.ball] using IsUltrametricDist.isClosed_ball (0 : ℂ_[p]) 1) (isClosed_le continuous_const (continuous_finsetProd _ fun _ _ => continuous_id.sub continuous_const).norm)) fun c => (lt_or_ge _ _).imp_right fun o => by
      rw [PadicComplex.norm_extends] at o
      have c0 : c ≠ 0 := norm_pos_iff.1 (one_pos.trans_le o)
      have c1 := (norm_inv c).trans_le (inv_le_one_of_one_le₀ o)
      have k := h (⟨_, le (cM c⁻¹)⟩ ^ S.card * ∏ y ∈ S, (⟨_, le (cM c)⟩ - y) - 1) (sub_mem (mul_mem (pow_mem (cM _) _) (i c)) (one_mem _)) (by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_induction _ (fun y : R => v (y - 1 : R) < 1) (fun a b a1 b1 => ?_) (by simp) fun y m => ?_
        · rw [show a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) by ring]
          exact abv_add_lt_of_lt_of_lt na ((v.map_mul _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) a1 b1.le)) (abv_add_lt_of_lt_of_lt na a1 b1)
        · change v (algebraMap _ F c⁻¹ * (algebraMap _ F c - y) - 1) < 1
          rw [mul_sub, ← map_mul, inv_mul_cancel₀ c0, map_one, sub_sub_cancel_left, v.map_neg, map_mul, vc]
          exact mul_lt_one_of_nonneg_of_lt_one_right c1 (v.nonneg _) (l y m))
      simp only [map_sub, map_mul, map_pow, map_prod, map_one, φc] at k
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (k.trans_eq (norm_one (α := ℂ_[p])).symm).ne
      rw [sub_add_cancel, norm_one, max_eq_right k.le, norm_mul, norm_pow, PadicComplex.norm_extends] at this
      exact this.ge.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) c1))
  refine this.resolve_right ?_
  rw [Finset.prod_eq_zero (f := fun b => φ y - φ b) m (sub_self _)]
  simp
theorem pt_of (ds : ResidueDiscLemma) : DiscPointsLemma := by
  intro p _ Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd iso _ W s ⟨pt, ms, un⟩
  obtain ⟨A, t, φ, hA, ut, φt, h1, h2, h3⟩ := (ds p Y T v D x auxiliaryFullCondition na vc mx dx ⊤ gd).2 W pt
  replace hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing (fx _ T.af ⊤) x W := Set.ext_iff.1 hA _
  have tr : ∀ y : T.KK, (∀ c, y ≠ algebraMap (Qb p) _ c) → Transcendental (Qb p) y := fun y o h => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ y (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    exact o c rfl
  have al : ∀ y ∈ fx (Qb p) T.af ⊤, Transcendental (Qb p) y → Algebra.IsAlgebraic (Qb p)⟮y⟯ T.KK := fun y m ht =>
    ⟨fun w => let ⟨U, h⟩ := SurfaceActionWeightCriterion.exists_openNormalSubgroup_fixes T.lin.2 w; (MarkedExtensions₂.M.isAlgebraic_and_exists_primitive_element_fixed_field T auxiliaryFullCondition m ht U.toOpenSubgroup).1 w ((tower_mem_fixedField_iff T _ w).2 h)⟩
  have := al x mx (tr x (by rintro c rfl; simp at dx))
  have ht := tr t fun c e => by simpa [φt, PowerSeries.coeff_C] using congrArg (PowerSeries.coeff 1) ((h1 t).1 c e)
  have hR : DiscRegularFunctions₂ T x W = ptR p A := Set.ext fun _ => pt_rw hA
  have pn : ∀ z, IsDiscPoint₂ T x W z ↔ pointCondition p W A z := fun z => by simp only [IsDiscPoint₂, hR, ← hA]; rfl
  simp only [hR, pn, SetLike.mem_coe, ← hA]
  have aW : ∀ {a}, a ∈ A → a ∈ W := fun m => a0_W pt (hA.1 m)
  have cR := fun c => discSubring_le_discRing (pt_cM hA c)
  have fM : ∀ d, ∀ a ∈ ptM p A, T.af d a = a := fun d a m => (tower_mem_fixedField_top_iff T a).1 (pt_MU (U := (fx (Qb p) T.af ⊤).toSubring) (fun _ m => a0_L (hA.1 m)) (IntermediateField.algebraMap_mem _) m) d
  let a : Y.Q → ptR p A →+* ptR p A := fun d => (T.af d).toRingHom.restrict _ _ fun _ i => IsIntegral.map_of_comp_eq (RingHom.id _) (T.af d).toRingHom (RingHom.ext fun r => (fM d _ r.2).symm) i
  have am : ∀ s u x, a s (a u x) = a (s * u) x := fun s u x => Subtype.ext (show T.af s (T.af u x) = T.af (s * u) x by rw [map_mul]; rfl)
  have a1 : ∀ x, a 1 x = x := fun x => Subtype.ext (show T.af 1 x = x by rw [map_one]; rfl)
  have op : ∀ x, IsOpen {s | a s x = x} := fun x => by simp only [Subtype.ext_iff]; exact T.lin.2 x
  have iM : ∀ y, (∀ s, a s y = y) → y.1 ∈ ptM p A := fun y h => pt_LM hA mx ((tower_mem_fixedField_top_iff T _).2 fun d => congrArg Subtype.val (h d)) y.2
  have fr : ∀ (φ : ptR p A →+* ℂ_[p]) s, (∀ x, φ (a s x) = φ x) → s = 1 := fun φ s h => by
    have : Algebra.IsAlgebraic (Algebra.adjoin (Qb p) {t.1}) T.KK := isAlgebraic_adjoin_iff_top.1 (al t ut.1 ht)
    have : IsPrincipalIdealRing (Algebra.adjoin (Qb p) {t.1}) := .of_surjective _ (Polynomial.algEquivOfTranscendental _ _ ht).surjective
    obtain e | ⟨V, v1, v2, v3⟩ := pt_fr (B := Algebra.adjoin (Qb p) {t.1}) (fun w h => isIntegral_of_forall_valuationSubring_mem fun U o => h U fun _ m => mem_valuationSubring_of_isIntegral₆ m U o)
      (fun c => Algebra.adjoin_induction (p := fun y _ => y ∈ ptR p A) (fun y (e : y = t.1) => e ▸ le_discRing₂ t.2) cR (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) c.2) φ (T.af s) (fun y => ⟨_, h y⟩) (by
        rw [show (T.af s).symm = T.af s⁻¹ from (map_inv ..).symm]
        exact fun y => ⟨_, (h (a s⁻¹ y)).symm.trans (by rw [am, mul_inv_cancel, a1])⟩)
    · exact T.inj ((RingEquiv.ext e).trans (map_one _).symm)
    · exact auxiliaryFullCondition.2 ⟨V, fun c => v2 (cR c), v1⟩ s v3
  have t1 : v t = 1 := le_antisymm (pt.1 _ (aW t.2)) ((h1 t).2.1.2 ⟨1, by simp [φt]⟩)
  have t0 : t.1 ≠ 0 := v.ne_zero_iff.1 (t1 ▸ one_ne_zero)
  have dv : ∀ a ∈ A, ∃ b : Qb p, ∃ a' ∈ A, a = algebraMap _ _ b + t * a' := fun a m => by
    obtain ⟨V, v1, v2⟩ := h2 0 (by simp)
    obtain ⟨b, -, -, o⟩ := (h3 V 0 v1 v2).2 ⟨a, m⟩
    exact ⟨b, _, o, by simp [mul_div_cancel₀ _ t0]⟩
  replace ms := hA.2 ms
  obtain ⟨b, u, mu, e⟩ := dv s ms
  have tl : ∀ a ∈ A, W.valuation (t * a) < 1 := fun a m => by rw [map_mul]; exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (aW m))).trans_lt ut.2.1
  have b1 : ‖b‖ < 1 := not_le.1 fun l => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 (eq_sub_of_add_eq e.symm ▸ W.valuation.map_sub_lt un.2.1 (tl u mu) : W.valuation (algebraMap _ _ b) < 1)).elim
    ((map_ne_zero _).2 (norm_pos_iff.1 (one_pos.trans_le l))) (· (map_inv₀ (algebraMap _ T.KK) b ▸ aW (algebraMap_inv_mem_of_one_le_norm₂ hA l)))
  have st : W.valuation (s / t) = 1 := by rw [map_div₀, le_antisymm (ut.2.2 s un.1 un.2.1) (un.2.2 t ut.1 ut.2.1), div_self ((map_ne_zero _).2 t0)]
  have u1 : W.valuation u = 1 := by
    rw [show u = s / t - algebraMap _ _ b / t by rw [e]; field_simp; ring, W.valuation.map_sub_eq_of_lt_left (st ▸ a0_lt pt (by rwa [map_div₀, vc, t1, div_one])), st]
  have s1 : v s = 1 := by simpa [t1] using a0_v1 pt st
  have lip := fun z z' n n' a m => pt_lip (z := z) (z' := z') (a := a) hA pt gd vc n n' t.2 ut.2.1 dv mu u1 e m
  have dA : ∀ a ∈ A, (D s)⁻¹ * D a ∈ A := fun a m => by
    obtain ⟨-, -, -, a', e1, -⟩ := h1 ⟨a, m⟩
    obtain ⟨-, -, -, u', e2, -⟩ := h1 ⟨u, mu⟩
    have := mul_mem (hA.2 (a0_inv (hA.1 (add_mem mu (mul_mem t.2 u'.2))) ((W.valuation.map_add_eq_of_lt_left (u1 ▸ tl _ u'.2)).trans u1))) a'.2
    rw [show D s = (u + t * u') * D t by rw [e]; simp [← show _ = D u from e2]; ring, ← show _ = D a from e1]
    by_cases o : D t = 0
    · simp [o]
    · rwa [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ o, mul_one]
  refine ⟨fun y m => mem_discRing_of_forall_place hA pt fun V sz => ?_, pt_ex hA ms lip fun c l => ?_, fun y => ⟨fun m V sz => mem_place_of_mem_discRing hA sz m, mem_discRing_of_forall_place hA pt⟩, fun z n => ⟨fun y m => pt_bd hA vc n m fun c l => ?_,
    fun d h => pt_in am a1 op n.h (fr _) _ O.isOpen d fun y o => h _ y.2 ((tower_mem_fixedField_iff T _ _).2 fun s m => congrArg Subtype.val (o s m)),
    fun z' n' => ⟨fun o y m => by simpa [o, sub_eq_zero] using lip z z' n n' y m, fun h => ?_⟩⟩⟩
  · rw [div_eq_inv_mul]
    refine pt_der (V := V.toSubring) (fun _ => mem_place_of_mem_discRing hA sz) am a1 op (pointCondition_value_at_place hA sz).h (fr _) (fun y o => (SurfaceActionLimitTower.A.placeValue_inv₃ _ x sz.1 (mem_place_of_mem_discRing hA sz y.2) o).1) ((D s)⁻¹ • D) (fun y o => ?_) ⟨y, m⟩
    obtain ⟨c, c0, -, o⟩ := iM y o
    have := mem_place_of_mem_discRing hA sz (mul_mem (cR c⁻¹) (le_discRing₂ (dA _ o)))
    rwa [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul, mul_smul_comm, inv_smul_smul₀ c0] at this
  · obtain ⟨V, sz, o⟩ := exists_valuation_lt_one_zero_in_disc pt gd hA (sub_mem ms (hA.2 (a0_c l.le))) ((d1_eq na (by simpa [s1, vc] using l)).trans s1) (W.valuation.map_sub_lt un.2.1 (a0_lt pt (vc c ▸ l)))
    exact ⟨_, pointCondition_value_at_place hA sz, SurfaceActionLimitTower.A.placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 o⟩
  · obtain ⟨S, k, i⟩ := pt_orb am a1 op ⟨_, mul_mem (cR c) m⟩
    refine pt_lt na vc (pt_cM hA) discSubring_le_discRing n.h n.1 (fun _ => pt_m1 hA pt gd n) S (fun y o => ?_) (fun c => iM _ fun d => ?_) ((k _).2 ⟨1, a1 _⟩)
    · obtain ⟨d, rfl⟩ := (k y).1 o
      exact (iso d _).trans_lt l
    · have f : a d ⟨_, cR c⟩ = ⟨_, cR c⟩ := Subtype.ext (T.lin.1 d c)
      simpa [Polynomial.eval_prod, Polynomial.map_prod, f] using congrArg (Polynomial.eval ⟨_, cR c⟩) (i d)
  · obtain ⟨d, m, o⟩ := exists_mem_eq_comp_act_of_eq_on_fixed am a1 op _ O.isOpen n.h n'.h fun y o => h _ y.2 ((tower_mem_fixedField_iff T _ _).2 fun s m => congrArg Subtype.val (o s m))
    exact ⟨d, m, fun y k => o ⟨y, k⟩⟩
end ProPGrothendieck.CurveTowers.O

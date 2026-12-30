import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part23

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open IntermediateField ProPGrothendieck.CurveTowers.F Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {y : F} {W : ValuationSubring F}

theorem fg_inf_of_saturated_valuationRing {R M : Type} [CommRing R] [IsDomain R] [ValuationRing R] [AddCommGroup M] [Module R M] (A H : Submodule R M) (hH : H.FG) (h : ∀ z ∈ H, ∀ c : R, c ≠ 0 → c • z ∈ A → z ∈ A) : (H ⊓ A).FG := by
  have := Module.Finite.of_fg hH
  let B := A.comap H.subtype
  have : Module.Flat R (H ⧸ B) := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (eq_bot_iff.2 fun z hz => by
    obtain ⟨z, rfl⟩ := B.mkQ_surjective z
    obtain ⟨c, hc⟩ := hz
    exact (Submodule.Quotient.mk_eq_zero B).2 (h z z.2 c (nonZeroDivisors.coe_ne_zero c) ((Submodule.Quotient.mk_eq_zero B (x := c.1 • z)).1 hc)))
  have : Module.Free R (H ⧸ B) := Module.free_of_flat_of_isLocalRing
  have := Module.finitePresentation_of_projective R (H ⧸ B)
  have := (Module.FinitePresentation.fg_ker B.mkQ B.mkQ_surjective).map H.subtype
  rwa [Submodule.ker_mkQ, Submodule.map_comap_subtype] at this

theorem dsC.md2 (H : dsC v D L y) : ∃ G : Set F, G.Finite ∧ G ⊆ dsB L y ∧ ∃ u ∈ integralPolynomialRing p y, v (u - 1) < 1 ∧ ∀ g' : (unitBallValuationSubring₂ p)[X], g'.Monic → ∃ N : Submodule (unitBallValuationSubring₂ p) F, N.FG ∧ (∀ z ∈ N, z ∈ dsB L y) ∧
    ∀ b ∈ dsB L y, ∃ z ∈ N, ∃ e ∈ Algebra.adjoin (unitBallValuationSubring₂ p) G, u * b = z + aeval y g' * e := by
  obtain ⟨n, f, _, hf, ⟨g, hg, u, hu, u1, rfl⟩, h⟩ := H.exists_finite_model_of_chart
  have yB := mem_dsB_of_mem_integralPolynomialRing H.sm.1.1 (self_mem_integralPolynomialRing (p := p))
  have g1 := abv_aeval_eq_one_of_monic H.hv H.hc H.sm.1 g hg
  have g0 : aeval y g ≠ 0 := fun o => by simp [o] at g1
  have hG : insert y (Set.range f) ⊆ dsB L y := by rintro _ (rfl | ⟨j, rfl⟩); exacts [yB, hf j]
  refine ⟨insert y (Set.range f), (Set.finite_range f).insert y, hG, u, hu, u1, fun g' hg' => ?_⟩
  let m := (g * g').natDegree + 1
  let N := Submodule.span (unitBallValuationSubring₂ p) (Set.range fun i : Fin m × Fin n => y ^ i.1.1 * f i.2 / aeval y g)
  refine ⟨N ⊓ (dsB L y).toSubmodule, fg_inf_of_saturated_valuationRing _ _ (Submodule.fg_span (Set.finite_range _)) fun z hz c c0 hc => ?_, fun z hz => hz.2, fun b hb => ?_⟩
  · have z1 : v z ≤ 1 := by
      refine Submodule.span_induction (p := fun z _ => v z ≤ 1) ?_ (by simp) (fun a b _ _ ha hb => (H.hv _ _).trans (max_le ha hb)) (fun c a _ ha => ?_) hz
      · rintro _ ⟨i, rfl⟩
        rw [map_div₀, g1, div_one]
        exact H.abs_le_one_of_isIntegral_polynomialRing (mul_mem (pow_mem yB _) (hf _) : _ ∈ dsB L y).2
      · exact (H.smul c.1 a).trans_le (mul_le_one₀ c.2 (v.nonneg _) ha)
    have e : c.1⁻¹ • c.1 • z = z := inv_smul_smul₀ (by simpa using c0) z
    exact e ▸ H.sat _ hc c.1⁻¹ (e.symm ▸ z1)
  obtain ⟨r, hr, e⟩ := h b hb
  choose R hR using fun j => mem_integralPolynomialRing_iff.1 (hr j)
  have he : ∑ j, aeval y (R j /ₘ (g * g')) * f j ∈ Algebra.adjoin (unitBallValuationSubring₂ p) (insert y (Set.range f)) := sum_mem fun j _ =>
    mul_mem (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (.inl rfl)) (aeval_mem_adjoin_singleton _ y)) (Algebra.subset_adjoin (.inr ⟨j, rfl⟩))
  have e2 : u * b = ∑ j, aeval y (R j %ₘ (g * g')) * f j / aeval y g + aeval y g' * ∑ j, aeval y (R j /ₘ (g * g')) * f j := by
    rw [← Finset.sum_div, div_add' _ _ _ g0, eq_div_iff g0, mul_comm, ← mul_assoc, e, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hR, ← congrArg (aeval y) (modByMonic_add_div (R j) (g * g')), map_add, map_mul, map_mul]; ring
  refine ⟨_, ⟨sum_mem fun j _ => ?_, ?_⟩, _, he, e2⟩
  · rw [aeval_eq_sum_range' (n := m) (Nat.lt_succ_of_le (natDegree_le_natDegree (degree_modByMonic_lt _ (hg.mul hg')).le)), Finset.sum_mul, Finset.sum_div]
    exact sum_mem fun i hi => by
      rw [smul_mul_assoc, smul_div_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨i, Finset.mem_range.1 hi⟩, j), rfl⟩)
  · rw [← sub_eq_iff_eq_add.2 e2]
    show _ ∈ dsB L y
    exact sub_mem (mul_mem (mem_dsB_of_mem_integralPolynomialRing H.sm.1.1 hu) hb) (mul_mem (mem_dsB_of_mem_integralPolynomialRing H.sm.1.1 (mem_integralPolynomialRing_iff.2 ⟨_, rfl⟩)) (Algebra.adjoin_le hG he))

variable (L y W) in
def chartLocalRing : Subalgebra (unitBallValuationSubring₂ p) F where
  carrier := {a | ∃ b ∈ dsB L y, W.valuation b = 1 ∧ a * b ∈ dsB L y}
  mul_mem' := fun ⟨b, h1, h2, h3⟩ ⟨c, k1, k2, k3⟩ => ⟨b * c, mul_mem h1 k1, by rw [map_mul, h2, k2, mul_one], mul_mul_mul_comm _ b _ c ▸ mul_mem h3 k3⟩
  add_mem' := fun {s t} ⟨b, h1, h2, h3⟩ ⟨c, k1, k2, k3⟩ => ⟨b * c, mul_mem h1 k1, by rw [map_mul, h2, k2, mul_one], by
    convert add_mem (mul_mem h3 k1) (mul_mem k3 h1) using 1; ring⟩
  algebraMap_mem' := fun c => ⟨1, one_mem _, map_one _, mul_mem (Subalgebra.algebraMap_mem _ c) (one_mem _)⟩

theorem mem_chartLocalRing_of_mem_dsB {a : F} (h : a ∈ dsB L y) : a ∈ chartLocalRing L y W := ⟨1, one_mem _, map_one _, mul_mem h (one_mem _)⟩
theorem ne_zero_of_valuation_eq_one₂ {a : F} (h : W.valuation a = 1) : a ≠ 0 := fun o => by simp [o] at h
theorem inv_mem_chartLocalRing {a : F} (h : a ∈ chartLocalRing L y W) (e : W.valuation a = 1) : a⁻¹ ∈ chartLocalRing L y W :=
  let ⟨b, h1, h2, h3⟩ := h; ⟨a * b, h3, by rw [map_mul, e, h2, mul_one], by rwa [inv_mul_cancel_left₀ (ne_zero_of_valuation_eq_one₂ e)]⟩
theorem mem_field_of_mem_chartLocalRing {a : F} (h : a ∈ chartLocalRing L y W) : a ∈ L :=
  let ⟨_, h1, h2, h3⟩ := h; mul_div_cancel_right₀ a (ne_zero_of_valuation_eq_one₂ h2) ▸ div_mem h3.1 h1.1
theorem valuation_eq_one_of_inv_mem₅ {a : F} (h : a ∈ W) (h' : a⁻¹ ∈ W) (a0 : a ≠ 0) : W.valuation a = 1 :=
  le_antisymm ((W.valuation_le_one_iff _).2 h) (not_lt.1 fun o => ((valuation_lt_one_iff_eq_zero_or_inv_notMem W a).1 o).elim a0 (· h'))
theorem valuation_mul_lt_one_of_lt_one_of_mem {a b : F} (h : W.valuation a < 1) (h' : b ∈ W) : W.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h ((W.valuation_le_one_iff _).2 h')
theorem valuation_algebraMap_eq_one_of_norm_eq_one (hO : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ W) {c : Qb p} (h : ‖c‖ = 1) : W.valuation (algebraMap _ F c) = 1 :=
  valuation_eq_one_of_inv_mem₅ (hO c h.le) (by rw [← map_inv₀]; exact hO _ (by simp [h])) (by rw [_root_.map_ne_zero, ← norm_ne_zero_iff, h]; exact one_ne_zero)

theorem valuation_sub_algebraMap_div_lt_one (hO : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ W) {a b : F} {c β : Qb p} (h : W.valuation (a * b - algebraMap _ F c) < 1) (h' : W.valuation (b - algebraMap _ F β) < 1)
    (c1 : ‖c‖ ≤ 1) (β1 : ‖β‖ = 1) : W.valuation (a - algebraMap _ F (c / β)) < 1 := by
  have e1 := valuation_algebraMap_eq_one_of_norm_eq_one hO β1
  have e2 : W.valuation b = 1 := e1 ▸ W.valuation.map_eq_of_sub_lt (e1 ▸ h')
  have := W.valuation.map_sub_lt h (valuation_mul_lt_one_of_lt_one_of_mem h' (hO (c / β) (by simp [c1, β1])))
  rw [show a * b - algebraMap _ F c - (b - algebraMap _ F β) * algebraMap _ F (c / β) = (a - algebraMap _ F (c / β)) * b by
    have := ne_zero_of_valuation_eq_one₂ e1
    rw [map_div₀]; field_simp; ring, map_mul, e2, mul_one] at this
  exact this

section
variable (hW : IsSpecialFibrePoint₂ p v W)
include hW
theorem valuation_lt_one_of_abv_lt_one {a : F} (h : v a < 1) : W.valuation a < 1 := (valuation_lt_one_iff_eq_zero_or_inv_notMem W a).2 (or_iff_not_imp_left.2 fun a0 o => by
  have := hW.1 _ o
  rw [map_inv₀, inv_le_one₀ (v.pos a0)] at this
  exact this.not_gt h)
theorem abv_eq_one_of_valuation_eq_one {a : F} (h : W.valuation a = 1) : v a = 1 := le_antisymm (hW.1 _ ((W.valuation_le_one_iff _).1 h.le)) (not_lt.1 fun o => (valuation_lt_one_of_abv_lt_one hW o).ne h)
theorem valuation_lt_valuation_of_abv_lt_one {a t : F} (h : v a < 1) (ht : v t = 1) : W.valuation a < W.valuation t := by
  have := valuation_lt_one_of_abv_lt_one hW (a := a / t) (by rwa [map_div₀, ht, div_one])
  rwa [map_div₀, div_lt_one₀ (by rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact fun o => by simp [o] at ht)] at this
theorem norm_lt_one_of_valuation_algebraMap_lt_one {c : Qb p} (c1 : ‖c‖ ≤ 1) (h : W.valuation (algebraMap _ F c) < 1) : ‖c‖ < 1 := c1.lt_of_ne fun o => h.ne (valuation_algebraMap_eq_one_of_norm_eq_one hW.2.2.1 o)
theorem valuation_eq_one_of_abv_sub_one_lt_one {u : F} (h : v (u - 1) < 1) : W.valuation u = 1 := by simpa using W.valuation.map_eq_of_sub_lt (x := 1) (by simpa using valuation_lt_one_of_abv_lt_one hW h)
end

variable (v D L y W) in
structure dsW : Prop extends dsC v D L y where
  pt : IsSpecialFibrePoint₂ p v W
  hy : y ∈ W
  nor : ∀ a ∈ L, a ∈ W → ∃ b ∈ chartLocalRing L y W, v (a - b) < 1

namespace dsW
variable (H : dsW v D L y W)
include H
theorem mem_valuationSubring_of_mem_localRing {a : F} (h : a ∈ chartLocalRing L y W) : a ∈ W := by
  obtain ⟨b, -, h2, h3⟩ := h
  have := (W.valuation_le_one_iff _).2 (mem_valuationSubring_of_isIntegral_integralPolynomialRing W H.pt.2.2.1 H.hy h3.2)
  rwa [map_mul, h2, mul_one, W.valuation_le_one_iff] at this
theorem v1 {a : F} (h : a ∈ chartLocalRing L y W) : v a ≤ 1 := H.pt.1 _ (H.mem_valuationSubring_of_mem_localRing h)
theorem sa {a : F} (h : a ∈ chartLocalRing L y W) (c : Qb p) (e : v (c • a) ≤ 1) : c • a ∈ chartLocalRing L y W :=
  let ⟨b, h1, h2, h3⟩ := h; ⟨b, h1, h2, by rw [smul_mul_assoc]; exact H.sat _ h3 c (by rwa [← smul_mul_assoc, map_mul, abv_eq_one_of_valuation_eq_one H.pt h2, mul_one])⟩
theorem mem_chartLocalRing_of_mem_polynomialRing {a : F} (h : a ∈ integralPolynomialRing p y) : a ∈ chartLocalRing L y W := mem_chartLocalRing_of_mem_dsB (mem_dsB_of_mem_integralPolynomialRing H.sm.1.1 h)
theorem cs {c : Qb p} (h : ‖c‖ < 1) {t : F} (ht : v t = 1) : W.valuation (t - algebraMap _ F c) = W.valuation t :=
  W.valuation.map_sub_eq_of_lt_left (valuation_lt_valuation_of_abv_lt_one H.pt ((H.hc c).trans_lt h) ht)

theorem vy : ∃ γ : unitBallValuationSubring₂ p, W.valuation (y - algebraMap _ F γ) < 1 := by
  by_contra! h
  have h1 : ∀ g : (unitBallValuationSubring₂ p)[X], g.Monic → W.valuation (aeval y g) = 1 := fun g hg => by
    obtain ⟨l, rfl⟩ := exists_monic_eq_prod_X_sub_C_unitBall g hg
    rw [aeval_list_prod_X_sub_C]
    clear hg
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, mul_one]
      exact le_antisymm ((W.valuation_le_one_iff _).2 (sub_mem H.hy (H.pt.2.2.1 _ c.2))) (h c)
  obtain ⟨a, a1, a2⟩ := H.pt.2.2.2
  have := H.alg
  refine a2 (valuationSubring_le_of_le_of_isAlgebraic (K := (Qb p)⟮y⟯) (U' := abvValuationSubring v H.hv) H.pt.1 (fun r hr => ?_) a1)
  obtain ⟨_, ⟨g, hg, u, -, u1, rfl⟩, hq⟩ := H.den (H.le r.2) hr
  have := (W.valuation_le_one_iff _).2 (H.mem_valuationSubring_of_mem_localRing (mem_chartLocalRing_of_mem_dsB hq))
  rwa [map_mul, map_mul, h1 g hg, valuation_eq_one_of_abv_sub_one_lt_one H.pt u1, one_mul, one_mul, W.valuation_le_one_iff] at this

theorem val {a : F} (h : a ∈ chartLocalRing L y W) : ∃ c : unitBallValuationSubring₂ p, W.valuation (a - algebraMap _ F c) < 1 := by
  obtain ⟨b, h1, h2, h3⟩ := h
  obtain ⟨γ, hγ⟩ := H.vy
  obtain ⟨c, hc⟩ := exists_valuation_sub_lt_one_of_isIntegral W H.pt.2.2.1 γ hγ h3.2
  obtain ⟨β, hβ⟩ := exists_valuation_sub_lt_one_of_isIntegral W H.pt.2.2.1 γ hγ h1.2
  have β1 : ‖β.1‖ = 1 := (norm_coe_unitBall_le_one β).eq_of_not_lt fun o => hβ.ne ((H.cs o (abv_eq_one_of_valuation_eq_one H.pt h2)).trans h2)
  exact ⟨⟨c / β, by simp [mem_unitBallValuationSubring_iff, β1, norm_coe_unitBall_le_one]⟩, valuation_sub_algebraMap_div_lt_one H.pt.2.2.1 hc hβ c.2 β1⟩

theorem mon {t : F} (h : t ∈ L) (t1 : v t = 1) : ∃ g : (unitBallValuationSubring₂ p)[X], g.Monic ∧ ∃ a ∈ chartLocalRing L y W, aeval y g = t * a := by
  obtain ⟨_, ⟨g, hg, u, hu, u1, rfl⟩, hq⟩ := H.den (inv_mem h) (by simp [t1])
  have := valuation_eq_one_of_abv_sub_one_lt_one H.pt u1
  refine ⟨g, hg, _, mul_mem (mem_chartLocalRing_of_mem_dsB hq) (inv_mem_chartLocalRing (H.mem_chartLocalRing_of_mem_polynomialRing hu) this), ?_⟩
  have := ne_zero_of_valuation_eq_one₂ this
  have : t ≠ 0 := fun o => by simp [o] at t1
  field_simp

theorem exists_list_prod_sub_eq_mul {t : F} (h : t ∈ chartLocalRing L y W) (t1 : v t = 1) {b : F} (hb : b ∈ dsB L y) : ∃ l : List (unitBallValuationSubring₂ p), ∃ a ∈ chartLocalRing L y W, (l.map fun c => b - algebraMap _ F c).prod = t * a := by
  obtain ⟨g, hg, a, ha, e⟩ := H.mon (mem_field_of_mem_chartLocalRing h) t1
  obtain ⟨l, z, hz, e'⟩ := exists_mem_ideal_eq_prod_sub_algebraMap (chartLocalRing L y W) (Ideal.span {⟨t, h⟩}) (H.mem_chartLocalRing_of_mem_polynomialRing self_mem_integralPolynomialRing) g hg (by
    rw [Ideal.mem_span_singleton]
    exact ⟨⟨a, ha⟩, Subtype.ext ((aeval_algHom_apply (chartLocalRing L y W).val (⟨y, H.mem_chartLocalRing_of_mem_polynomialRing self_mem_integralPolynomialRing⟩ : chartLocalRing L y W) g :).symm.trans e)⟩) ⟨b, mem_chartLocalRing_of_mem_dsB hb⟩ hb.2
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hz
  exact ⟨l, c, c.2, e'.symm⟩

theorem inv {t : F} (h : t ∈ chartLocalRing L y W) (t1 : v t = 1) {w : F} (hw : w ∈ dsB L y) (w1 : W.valuation w = 1) : ∃ w' ∈ dsB L y, ∃ a ∈ chartLocalRing L y W, 1 = w * w' + t * a := by
  obtain ⟨l, a, ha, e⟩ := H.exists_list_prod_sub_eq_mul h t1 hw
  have : ∀ l : List (unitBallValuationSubring₂ p), ∃ ε ∈ chartLocalRing L y W, W.valuation ε = 1 ∧ ∃ h ∈ dsB L y, (l.map fun c => w - algebraMap _ F c).prod = ε * (1 - w * h) := fun l => by
    induction l with
    | nil => exact ⟨1, one_mem _, map_one _, 0, zero_mem _, by simp⟩
    | cons c l ih =>
      obtain ⟨ε, e1, e2, h, h1, h2⟩ := ih
      rw [List.map_cons, List.prod_cons, h2]
      rcases (norm_coe_unitBall_le_one c).eq_or_lt with o | o
      · have c1 : W.valuation (algebraMap _ F c) = 1 := valuation_algebraMap_eq_one_of_norm_eq_one H.pt.2.2.1 o
        have c2 : (algebraMap _ F c)⁻¹ ∈ dsB L y := by
          have := (dsB L y).algebraMap_mem ⟨c.1⁻¹, by simp [mem_unitBallValuationSubring_iff, o]⟩
          exact (map_inv₀ (algebraMap (Qb p) F) c.1) ▸ this
        refine ⟨-(algebraMap _ F c * ε), neg_mem (mul_mem (Subalgebra.algebraMap_mem _ c) e1), by rw [Valuation.map_neg, map_mul, c1, e2, mul_one],
          h + (algebraMap _ F c)⁻¹ * (1 - w * h), add_mem h1 (mul_mem c2 (sub_mem (one_mem _) (mul_mem hw h1))), ?_⟩
        have := ne_zero_of_valuation_eq_one₂ c1
        field_simp; ring
      · exact ⟨_, mul_mem (sub_mem (mem_chartLocalRing_of_mem_dsB hw) (Subalgebra.algebraMap_mem _ c)) e1, by
          rw [map_mul, e2, mul_one]; exact (H.cs o (abv_eq_one_of_valuation_eq_one H.pt w1)).trans w1, h, h1, (mul_assoc _ _ _).symm⟩
  obtain ⟨ε, e1, e2, h, h1, h2⟩ := this l
  refine ⟨h, h1, _, mul_mem ha (inv_mem_chartLocalRing e1 e2), ?_⟩
  rw [← mul_assoc, ← e, h2, mul_comm ε, mul_inv_cancel_right₀ (ne_zero_of_valuation_eq_one₂ e2)]; ring

theorem fg {t : F} (h : t ∈ chartLocalRing L y W) (t1 : v t = 1) : ∃ N : Submodule (unitBallValuationSubring₂ p) F, N.FG ∧ (∀ z ∈ N, z ∈ chartLocalRing L y W) ∧ ∀ a ∈ chartLocalRing L y W, ∃ z ∈ N, ∃ b ∈ chartLocalRing L y W, a = z + t * b := by
  obtain ⟨G, -, hG, u, hu, u1, k⟩ := H.md2
  obtain ⟨g, hg, s, hs, e⟩ := H.mon (mem_field_of_mem_chartLocalRing h) t1
  obtain ⟨N, n1, n2, n3⟩ := k g hg
  refine ⟨N, n1, fun z hz => mem_chartLocalRing_of_mem_dsB (n2 z hz), fun a ha => ?_⟩
  obtain ⟨w, w1, w2, w3⟩ := id ha
  obtain ⟨w', q1, r, q2, q3⟩ := H.inv h t1 (mul_mem w1 (mem_dsB_of_mem_integralPolynomialRing H.sm.1.1 hu)) (by rw [map_mul, w2, valuation_eq_one_of_abv_sub_one_lt_one H.pt u1, mul_one])
  obtain ⟨z, hz, f, hf, e'⟩ := n3 _ (mul_mem w3 q1)
  refine ⟨z, hz, s * f + a * r, add_mem (mul_mem hs (mem_chartLocalRing_of_mem_dsB (Algebra.adjoin_le hG hf))) (mul_mem ha q2), ?_⟩
  rw [e] at e'
  linear_combination e' + a * q3

theorem gen : ∃ G : Set F, G.Finite ∧ G ⊆ chartLocalRing L y W ∧ ∀ a ∈ chartLocalRing L y W, ∃ w ∈ Algebra.adjoin (unitBallValuationSubring₂ p) G, W.valuation w = 1 ∧ a * w ∈ Algebra.adjoin (unitBallValuationSubring₂ p) G := by
  obtain ⟨G, g1, hG, u, hu, u1, k⟩ := H.md2
  obtain ⟨_, ⟨S, rfl⟩, n2, n3⟩ := k 1 monic_one
  have : ∀ b ∈ dsB L y, u * b ∈ Algebra.adjoin (unitBallValuationSubring₂ p) (G ∪ S) := fun b hb => by
    obtain ⟨z, hz, f, hf, e⟩ := n3 b hb
    rw [e, map_one, one_mul]
    exact add_mem (Algebra.adjoin_mono Set.subset_union_right (Algebra.span_le_adjoin _ _ hz)) (Algebra.adjoin_mono Set.subset_union_left hf)
  refine ⟨G ∪ S, g1.union S.finite_toSet, Set.union_subset (fun a ha => mem_chartLocalRing_of_mem_dsB (hG ha)) fun a ha => mem_chartLocalRing_of_mem_dsB (n2 a (Submodule.subset_span ha)), ?_⟩
  rintro a ⟨w, w1, w2, w3⟩
  exact ⟨_, this w w1, by rw [map_mul, w2, valuation_eq_one_of_abv_sub_one_lt_one H.pt u1, mul_one], mul_left_comm u a w ▸ this _ w3⟩

theorem par : ∃ s ∈ chartLocalRing L y W, IsParameterAt L W s := by
  classical
  obtain ⟨γ, hγ⟩ := H.vy
  have t1 : v (y - algebraMap _ F γ) = 1 := abv_sub_algebraMap_eq_one H.hv H.hc H.sm.1 γ.1 γ.2
  have tL := H.mem_chartLocalRing_of_mem_polynomialRing (sub_mem self_mem_integralPolynomialRing (algebraMap_mem_integralPolynomialRing γ))
  generalize y - algebraMap _ F γ = t at hγ t1 tL
  obtain ⟨_, ⟨S, rfl⟩, n2, n3⟩ := H.fg tL t1
  choose! c hc using fun a (ha : a ∈ chartLocalRing L y W) => H.val ha
  obtain ⟨s, hs, hm⟩ := Finset.exists_max_image (insert t (S.image fun a => a - algebraMap _ F (c a))) W.valuation (Finset.insert_nonempty _ _)
  have s1 : s ∈ chartLocalRing L y W ∧ W.valuation s < 1 := by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ⟨tL, hγ⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
    have := n2 a (Submodule.subset_span ha)
    exact ⟨sub_mem this (Subalgebra.algebraMap_mem _ _), hc a this⟩
  have ts := hm t (Finset.mem_insert_self _ _)
  refine ⟨s, s1.1, mem_field_of_mem_chartLocalRing s1.1, s1.2, fun a ha a1 => ?_⟩
  obtain ⟨b, hb, ab⟩ := H.nor a ha ((W.valuation_le_one_iff _).1 a1.le)
  obtain ⟨z, hz, r, hr, rfl⟩ := n3 b hb
  obtain ⟨d, hd⟩ : ∃ d : unitBallValuationSubring₂ p, W.valuation (z - algebraMap _ F d) ≤ W.valuation s := by
    refine Submodule.span_induction (p := fun z _ => ∃ d : unitBallValuationSubring₂ p, W.valuation (z - algebraMap _ F d) ≤ W.valuation s)
      (fun a ha => ⟨c a, hm _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))⟩) ⟨0, by simp⟩ ?_ ?_ hz
    · rintro a b - - ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_add, add_sub_add_comm]; exact W.valuation.map_add_le hd he⟩
    · rintro e a - ⟨d, hd⟩
      refine ⟨e * d, ?_⟩
      rw [map_mul, Algebra.smul_def, ← mul_sub, map_mul]
      exact mul_le_of_le_one_of_le ((W.valuation_le_one_iff _).2 (H.pt.2.2.1 _ e.2)) hd
  have k : W.valuation (a - algebraMap _ F d) ≤ W.valuation s := by
    rw [show a - algebraMap _ F d = a - (z + t * r) + (z - algebraMap _ F d) + t * r by ring]
    refine W.valuation.map_add_le (W.valuation.map_add_le ((valuation_lt_valuation_of_abv_lt_one H.pt ab t1).le.trans ts) hd) ?_
    rw [map_mul]; exact mul_le_of_le_of_le_one ts ((W.valuation_le_one_iff _).2 (H.mem_valuationSubring_of_mem_localRing hr))
  have := W.valuation.map_sub_lt a1 (k.trans_lt s1.2)
  rw [sub_sub_cancel] at this
  have := W.valuation.map_add_le k ((valuation_lt_valuation_of_abv_lt_one H.pt ((H.hc d.1).trans_lt (norm_lt_one_of_valuation_algebraMap_lt_one H.pt d.2 this)) t1).le.trans ts)
  exact (congrArg W.valuation (sub_add_cancel a (algebraMap _ F d)).symm).trans_le this

theorem un1 {s : F} (h : IsParameterAt L W s) : v s = 1 := by
  obtain ⟨γ, hγ⟩ := H.vy
  exact (H.pt.1 _ ((W.valuation_le_one_iff _).1 h.2.1.le)).eq_of_not_lt fun o =>
    (valuation_lt_valuation_of_abv_lt_one H.pt o (abv_sub_algebraMap_eq_one H.hv H.hc H.sm.1 γ.1 γ.2)).not_ge (h.2.2 _ (sub_mem H.sm.1.1 (L.algebraMap_mem _)) hγ)

theorem unc {s : F} (h : IsParameterAt L W s) {c : Qb p} (hc : ‖c‖ < 1) : IsParameterAt L W (s - algebraMap _ F c) :=
  ⟨sub_mem h.1 (L.algebraMap_mem _), by rw [H.cs hc (H.un1 h)]; exact h.2⟩

theorem star {t : F} (ht : t ∈ chartLocalRing L y W) (h : IsParameterAt L W t) {a : F} (ha : a ∈ chartLocalRing L y W) : ∃ c : unitBallValuationSubring₂ p, ∃ b ∈ chartLocalRing L y W, a = algebraMap _ F c + t * b := by
  have t1 := H.un1 h
  have t0 : t ≠ 0 := fun o => by simp [o] at t1
  obtain ⟨N, n1, n2, n3⟩ := H.fg ht t1
  let P : Submodule (unitBallValuationSubring₂ p) F :=
    { carrier := {a | ∃ c : unitBallValuationSubring₂ p, ∃ b ∈ chartLocalRing L y W, a = algebraMap _ F c + t * b}
      add_mem' := by rintro _ _ ⟨c, b, hb, rfl⟩ ⟨d, e, he, rfl⟩; exact ⟨c + d, b + e, add_mem hb he, by rw [map_add]; ring⟩
      zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
      smul_mem' := by rintro d _ ⟨c, b, hb, rfl⟩; exact ⟨d * c, d • b, Subalgebra.smul_mem _ hb _, by simp only [Algebra.smul_def, map_mul]; ring⟩ }
  have : N ≤ P := Submodule.le_of_le_smul_of_le_jacobson_bot n1 (IsLocalRing.maximalIdeal_le_jacobson _) fun a ha => by
    have ha := n2 a ha
    obtain ⟨c, hc⟩ := H.val ha
    have m1 := sub_mem ha ((chartLocalRing L y W).algebraMap_mem c)
    obtain ⟨b, hb, e⟩ := H.nor _ (div_mem (mem_field_of_mem_chartLocalRing m1) h.1) (by
      rw [← W.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (h.2.2 _ (mem_field_of_mem_chartLocalRing m1) hc) zero_le)
    have m2 := sub_mem m1 (mul_mem ht hb)
    rw [div_sub' t0, map_div₀, t1, div_one] at e
    by_cases z0 : a - algebraMap _ F c - t * b = 0
    · exact Submodule.mem_sup_left ⟨c, b, hb, by linear_combination z0⟩
    obtain ⟨d, d0, d1, d2⟩ := H.nrm' (mem_field_of_mem_chartLocalRing m2) z0
    obtain ⟨z, hz, r, hr, e'⟩ := n3 _ (H.sa m2 _ d2.le)
    rw [inv_smul_eq_iff₀ d0, Algebra.smul_def] at e'
    rw [d1] at e
    let d' : unitBallValuationSubring₂ p := ⟨d, e.le⟩
    refine Submodule.mem_sup.2 ⟨_, ⟨c, b + d' • r, add_mem hb (Subalgebra.smul_mem _ hr _), rfl⟩, d' • z,
      Submodule.smul_mem_smul (((unitBallValuationSubring₂ p).valuation_lt_one_iff d').2 ((abvValuationSubring_valuation_lt_one_iff _ _).2 e)) hz, ?_⟩
    show _ + t * (b + d • r) + d • z = a
    simp only [Algebra.smul_def]
    linear_combination -e'
  obtain ⟨z, hz, r, hr, rfl⟩ := n3 a ha
  exact add_mem (this hz) (⟨0, r, hr, by simp⟩ : _ ∈ P)
end dsW
end ProPGrothendieck.CurveTowers.G

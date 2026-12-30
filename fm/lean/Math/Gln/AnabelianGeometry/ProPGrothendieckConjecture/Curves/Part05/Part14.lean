import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Ultraproducts.Orders

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial ProPGrothendieck.CurveTowers.F AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {M : NodalCurveReduction.CoordinatisedFunctionField (Qb p)} (i : M.F →ₐ[Qb p] F)
theorem mem_valuationSubring_of_mem_chart {y a : M.F} (h : i a ∈ ModelChart i.fieldRange (i y)) (U : ValuationSubring M.F) (h1 : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ _ c ∈ U) (h2 : y ∈ U) : a ∈ U := by
  let _ : Algebra U F := (i.toRingHom.comp U.subtype).toAlgebra
  have : IsIntegral U (i a) := isIntegral_of_forall_valuationSubring_mem fun W hW => mem_valuationSubring_of_isIntegral₆ h.2 W fun r => (Subring.closure_le (t := W.toSubring)).2 (by
    rintro _ (rfl | ⟨c, hc, rfl⟩)
    · exact hW ⟨y, h2⟩
    · rw [← i.commutes]; exact hW ⟨_, h1 c hc⟩) r.2
  obtain ⟨q, hq, e⟩ := this
  exact places_mem_of_isIntegral U U.subtype (fun r => r.2) ⟨q, hq, i.toRingHom.injective (by rw [hom_eval₂, map_zero]; exact e)⟩
theorem derivation_apply_eq_map_dx (h : ∀ a ∈ i.fieldRange, D a ∈ i.fieldRange) (h1 : D (i M.x) = 1) (a : M.F) : D (i a) = i (dx (Qb p) M.F a) := by
  choose f hf using fun a => h (i a) ⟨a, rfl⟩
  have hf' : ∀ a, i (f a) = D (i a) := hf
  have j : Function.Injective i := i.toRingHom.injective
  let D' : Derivation (Qb p) M.F M.F := Derivation.mk' ⟨⟨f, fun a b => j (by simp [hf'])⟩, fun c a => j (by simp [hf'])⟩ fun a b => j (by simp [hf'])
  rw [← NodalCurveReduction.derivation_eq_dx M D' (j ((hf' _).trans (h1.trans (map_one i).symm)))]
  exact (hf' a).symm
variable {i} (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (G : Gd v D i.fieldRange (i M.x))
include G
theorem d1_chi {y a : M.F} (hy : y = M.x ∨ y = M.x⁻¹) (h : regularFunctionAlong (Qb p) y a) (h1 : v (i a) ≤ 1) : i a ∈ ModelChart i.fieldRange (i y) := by
  have i1 : IsIntegral (Subring.closure (insert (i y) (Set.range (algebraMap (Qb p) F)))) (i a) := isIntegral_of_forall_valuationSubring_mem fun W hW => by
    by_cases t : W.comap i.toRingHom = ⊤
    · exact (show a ∈ W.comap i.toRingHom from t ▸ trivial)
    · exact h ⟨W.comap i.toRingHom, fun c => hW ⟨_, Subring.subset_closure (.inr ⟨c, (i.commutes c).symm⟩)⟩, t⟩ (hW ⟨_, Subring.subset_closure (.inl rfl)⟩)
  let N : Submonoid (Qb p) := ⟨⟨{c | c ≠ 0 ∧ ‖c‖ ≤ 1}, fun h h' => ⟨mul_ne_zero h.1 h'.1, (norm_mul _ _).trans_le (mul_le_one₀ h.2 (norm_nonneg _) h'.2)⟩⟩, one_ne_zero, norm_one.le⟩
  set R := Subring.closure (insert (i y) (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1})) with hR
  have hN : ∀ m ∈ N.map (algebraMap (Qb p) F), m ∈ R := by rintro _ ⟨c, hc, rfl⟩; exact Subring.subset_closure (.inr ⟨c, hc.2, rfl⟩)
  obtain ⟨_, ⟨c, hc, rfl⟩, hi⟩ := d1_sc R _ (N.map (algebraMap (Qb p) F)) hN (fun s hs => by
    induction hs using Subring.closure_induction with
    | mem s hs =>
      rcases hs with rfl | ⟨c, rfl⟩
      · exact ⟨1, one_mem _, by rw [one_mul]; exact Subring.subset_closure (.inl rfl)⟩
      · rcases le_or_gt ‖c‖ 1 with g | g
        · exact ⟨1, one_mem _, by rw [one_mul]; exact Subring.subset_closure (.inr ⟨c, g, rfl⟩)⟩
        · have c0 : c ≠ 0 := norm_pos_iff.1 (one_pos.trans g)
          exact ⟨_, ⟨c⁻¹, ⟨inv_ne_zero c0, (norm_inv c).trans_le (inv_le_one_of_one_le₀ g.le)⟩, rfl⟩, by rw [← map_mul, inv_mul_cancel₀ c0, map_one]; exact one_mem _⟩
    | zero => exact ⟨1, one_mem _, by rw [mul_zero]; exact zero_mem _⟩
    | one => exact ⟨1, one_mem _, by rw [mul_one]; exact one_mem _⟩
    | add s t _ _ h h' =>
      obtain ⟨m, h1, h2⟩ := h
      obtain ⟨n, h3, h4⟩ := h'
      exact ⟨m * n, mul_mem h1 h3, by rw [show m * n * (s + t) = n * (m * s) + m * (n * t) by ring]; exact add_mem (mul_mem (hN _ h3) h2) (mul_mem (hN _ h1) h4)⟩
    | neg s _ h =>
      obtain ⟨m, h1, h2⟩ := h
      exact ⟨m, h1, by rw [mul_neg]; exact neg_mem h2⟩
    | mul s t _ _ h h' =>
      obtain ⟨m, h1, h2⟩ := h
      obtain ⟨n, h3, h4⟩ := h'
      exact ⟨m * n, mul_mem h1 h3, by rw [mul_mul_mul_comm]; exact mul_mem h2 h4⟩) i1
  have e : c⁻¹ • (algebraMap (Qb p) F c * i a) = i a := by rw [← Algebra.smul_def, inv_smul_smul₀ hc.1]
  have := G.2.1 (i y) (hy.imp (congrArg i) fun e => by rw [e, map_inv₀]) (algebraMap (Qb p) F c * i a) ⟨mul_mem (IntermediateField.algebraMap_mem _ c) ⟨a, rfl⟩, hi⟩ c⁻¹ (by rwa [e])
  rwa [e] at this
include hv hc
theorem d1_H : d1H (Qb p) (v.comp i.toRingHom.injective) where
  na a b := (congrArg v (map_add i a b)).trans_le (hv (i a) (i b))
  hc c := (congrArg v (i.commutes c)).trans (hc c)
  x1 := G.1.1.2.1
  x2 c := by
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
    have := G.1.1.2.2 _ (IntermediateField.algebraMap_mem _ b)
    rwa [← map_pow, ← i.commutes, ← map_sub] at this
  vg a := by
    by_cases a0 : i a = 0
    · exact ⟨0, (congrArg v a0).trans (by simp)⟩
    obtain ⟨N, ϖ, -, h, -, h'⟩ := G.1.2.1 {⟨i a, a, rfl⟩}
    obtain ⟨n, hn⟩ := (h' _ (h _ (Finset.mem_singleton_self _))).1 a0
    exact ⟨ϖ ^ n, hn.trans (norm_zpow _ _).symm⟩
  sat y hy a h h1 := mem_valuationSubring_of_mem_chart i (d1_chi G hy h h1)
omit G hv hc in
theorem d1_lr {W : ValuationSubring F} {y : M.F} (hy : y = M.x ∨ y = M.x⁻¹) (yW : i y ∈ W) {h : F} (hh : h ∈ ModelLocalRing i.fieldRange (i M.x) W) :
    ∃ a b, regularFunctionAlong (Qb p) y a ∧ regularFunctionAlong (Qb p) y b ∧ W.valuation (i b) = 1 ∧ h * i b = i a := by
  obtain ⟨z, zW, hz, b, hb, b1, ha⟩ := hh
  obtain ⟨b, rfl⟩ : ∃ c, i c = b := hb.1
  obtain ⟨a, e⟩ : ∃ a, i a = h * i b := ha.1
  rw [← e] at ha
  have k : ∀ y a, i a ∈ ModelChart i.fieldRange (i y) → regularFunctionAlong (Qb p) y a := fun y a h V => mem_valuationSubring_of_mem_chart i h V.1 fun c _ => V.2.1 c
  have y0 : y ≠ 0 := by rcases hy with rfl | rfl; exacts [d1_x0, inv_ne_zero d1_x0]
  obtain rfl | rfl : z = i y ∨ z = i y⁻¹ := by rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp
  · exact ⟨a, b, k _ _ ha, k _ _ hb, b1, e.symm⟩
  · obtain ⟨m, hm⟩ := exists_regularFunctionAlong_pow_mul y0 (k _ _ ha)
    obtain ⟨n, hn⟩ := exists_regularFunctionAlong_pow_mul y0 (k _ _ hb)
    have y1 : W.valuation (i y) = 1 := by
      rw [← W.valuation_le_one_iff] at yW zW
      rw [map_inv₀, map_inv₀, inv_le_one₀ (W.valuation.pos_iff.2 ((_root_.map_ne_zero i).2 y0))] at zW
      exact le_antisymm yW zW
    refine ⟨y ^ n * (y ^ m * a), y ^ m * (y ^ n * b), fun V hV => mul_mem (pow_mem hV _) (hm V hV), fun V hV => mul_mem (pow_mem hV _) (hn V hV), by simp [y1, b1], ?_⟩
    simp only [map_mul, e]; ring
variable (hD : D (i M.x) = 1) {ξ : F} (hξ : ReducesToRegularForm v D i.fieldRange ξ)
include hD hξ
theorem d1_loc {W : ValuationSubring F} (h1 : ∀ a, v a < 1 → a ∈ W) (h2 : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ W) {u : M.F} (u1 : v (i u) ≤ 1) (u2 : i u ∉ W)
    {y : M.F} (hy : y = M.x ∨ y = M.x⁻¹) (yW : i y ∈ W) : v ξ ≤ 1 ∧ ∃ b ω, regularFunctionAlong (Qb p) y b ∧ W.valuation (i b) = 1 ∧ regularFormAlong (Qb p) y ω ∧ v (i b * ξ - i ω) < 1 := by
  have h0 := d1_pt W h1 u1 u2
  have P : IsSpecialFibrePoint₂ p v W := ⟨h0, h1, h2, _, u1, u2⟩
  have h3 : ∀ a, W.valuation a ≤ 1 → v a ≤ 1 := fun a h => h0 a ((W.valuation_le_one_iff a).1 h)
  obtain ⟨s, s1, s2⟩ := exists_greatest_valuation_lt_one (d1_H hv hc G) (W.valuation.comap i.toRingHom) (fun a h => h3 _ h)
    (fun c l => (W.valuation_le_one_iff _).2 (by have := h2 c l; rwa [← i.commutes] at this)) u1 (not_le.1 fun l => u2 ((W.valuation_le_one_iff _).1 l))
  have U : IsParameterAt i.fieldRange W (i s) := ⟨⟨s, rfl⟩, s1, by rintro _ ⟨a, rfl⟩; exact s2 a⟩
  have dL := fun a h => (G.1.2.2.2.2 a h).1
  have dv : ∀ a ∈ i.fieldRange, v (D a) ≤ v a := fun a h => by simpa [hD] using (G.1.2.2.2.2 a h).2
  have dd := derivation_apply_eq_map_dx i dL hD
  have s0 : D (i s) ≠ 0 := fun e => by
    rw [dd, _root_.map_eq_zero] at e
    obtain ⟨c, rfl⟩ := exists_const_of_dx_eq_zero e
    have u0 : i u ≠ 0 := fun e => u2 (e ▸ zero_mem _)
    have l := U.2.2 (i u)⁻¹ (inv_mem ⟨u, rfl⟩) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 fun l => u2 ((W.valuation_le_one_iff _).1 l)))
    rw [i.commutes] at l U
    obtain ⟨z, hz⟩ := (W.valuation_le_iff _ _).1 l
    have k : 1 ≤ ‖c‖ := by
      have := st_mul u1 (st_mul (h0 _ z.2) (hc c).le)
      rwa [hz, mul_inv_cancel₀ u0, v.map_one] at this
    have := (W.valuation_le_one_iff _).2 (h2 c⁻¹ ((norm_inv c).trans_le (inv_le_one_of_one_le₀ k)))
    rw [map_inv₀, map_inv₀, inv_le_one₀ (W.valuation.pos_iff.2 ((_root_.map_ne_zero _).2 (norm_pos_iff.1 (one_pos.trans_le k))))] at this
    exact absurd U.2.1 (not_lt.2 this)
  have hW := hξ.2 W _ P U
  have vs : v (D (i s)) ≤ 1 := (dv _ U.1).trans (h3 _ U.2.1.le)
  obtain ⟨h, hh, e1⟩ := G.2.2 W P _ (div_mem hξ.1 (dL _ U.1)) hW
  obtain ⟨t, ht, e2⟩ := G.2.2 W P _ U.1 ((W.valuation_le_one_iff _).1 U.2.1.le)
  obtain ⟨a, b, ra, rb, b1, e3⟩ := d1_lr hy yW hh
  obtain ⟨a', b', ra', rb', b2, e4⟩ := d1_lr hy yW ht
  have tL : t ∈ i.fieldRange := by
    rw [eq_div_of_mul_eq (fun e => by simp [e] at b2) e4]; exact div_mem ⟨a', rfl⟩ ⟨b', rfl⟩
  refine ⟨by rw [← div_mul_cancel₀ ξ s0]; exact st_mul (h0 _ hW) vs, b * b' * b', a * (b' * dx (Qb p) _ a' - a' * dx (Qb p) _ b'), fun V l => mul_mem (mul_mem (rb V l) (rb' V l)) (rb' V l),
    by simp [b1, b2], regularFormAlong_mul ra (regularFormAlong_sub (regularFormAlong_mul rb' fun V l => ordw_dx_nonneg_of_mem V (ra' V l)) (regularFormAlong_mul ra' fun V l => ordw_dx_nonneg_of_mem V (rb' V l))), ?_⟩
  have e5 : i (b * b' * b') * ξ - i (a * (b' * dx (Qb p) _ a' - a' * dx (Qb p) _ b')) = i b * i b' * i b' * (D (i s) * (ξ / D (i s) - h) + h * D (i s - t)) := by
    simp only [map_mul, map_sub, ← dd, ← e3, ← e4, Derivation.leibniz, smul_eq_mul, mul_sub, mul_div_cancel₀ _ s0]; ring
  rw [e5]
  exact (st_mul (st_mul (st_mul (h3 _ b1.le) (h3 _ b2.le)) (h3 _ b2.le)) le_rfl).trans_lt
    (st_lt hv ((st_mul vs le_rfl).trans_lt e1) ((st_mul (st_of_sub hv e1 (h0 _ hW)) (dv _ (sub_mem U.1 tL))).trans_lt e2))
theorem d1_le : v ξ ≤ 1 := by
  by_contra n
  obtain ⟨c, l⟩ := d1_const hv hc G.1.1.2.1 fun W h1 h2 => by_contra fun m =>
    n (d1_loc hv hc G hD hξ h1 h2 G.1.1.2.1 m (.inr rfl) (by rw [map_inv₀]; exact (W.mem_or_inv_mem _).resolve_left m)).1
  rw [← i.commutes, ← map_sub] at l
  exact absurd l (not_lt.2 ((d1_H hv hc G).x2 c))
theorem d1_glob {y : M.F} (hy : y = M.x ∨ y = M.x⁻¹) : ∃ ω, regularFormAlong (Qb p) y ω ∧ v (ξ - i ω) < 1 := by
  have H := d1_H hv hc G
  have ξ1 := d1_le hv hc G hD hξ
  have y1 : v (i y) = 1 := by
    have : v (i M.x) = 1 := abv_coordinate_eq_one H
    rcases hy with rfl | rfl <;> simp [this]
  let R : Subring F :=
    { carrier := {z | v z ≤ 1 ∧ ∃ a, regularFunctionAlong (Qb p) y a ∧ v (z - i a) < 1}
      zero_mem' := ⟨by simp, 0, fun V _ => zero_mem _, by simp⟩
      one_mem' := ⟨by simp, 1, fun V _ => one_mem _, by simp⟩
      add_mem' := by
        rintro z t ⟨h1, a, h2, h3⟩ ⟨h4, b, h5, h6⟩
        exact ⟨st_le hv h1 h4, a + b, fun V l => add_mem (h2 V l) (h5 V l), by rw [map_add, add_sub_add_comm]; exact st_lt hv h3 h6⟩
      neg_mem' := by
        rintro z ⟨h1, a, h2, h3⟩
        exact ⟨by rwa [v.map_neg], -a, fun V l => neg_mem (h2 V l), by rwa [map_neg, ← neg_sub', v.map_neg]⟩
      mul_mem' := by
        rintro z t ⟨h1, a, h2, h3⟩ ⟨h4, b, h5, h6⟩
        refine ⟨st_mul h1 h4, a * b, fun V l => mul_mem (h2 V l) (h5 V l), ?_⟩
        rw [show z * t - i (a * b) = z * (t - i b) + i b * (z - i a) by rw [map_mul]; ring]
        exact st_lt hv ((st_mul h1 le_rfl).trans_lt h6) ((st_mul (st_of_sub hv h6 h4) le_rfl).trans_lt h3) }
  let J : Ideal R :=
    { carrier := {z | ∃ ω, regularFormAlong (Qb p) y ω ∧ v (z * ξ - i ω) < 1}
      zero_mem' := ⟨0, fun V _ => (ordw_zero_eq_zero V).ge, by simp⟩
      add_mem' := by
        rintro z t ⟨a, h2, h3⟩ ⟨b, h5, h6⟩
        exact ⟨a + b, regularFormAlong_add h2 h5, by rw [map_add, Subring.coe_add, add_mul, add_sub_add_comm]; exact st_lt hv h3 h6⟩
      smul_mem' := by
        rintro ⟨z, h1, a, h2, h3⟩ t ⟨b, h5, h6⟩
        refine ⟨a * b, regularFormAlong_mul h2 h5, ?_⟩
        rw [smul_eq_mul, Subring.coe_mul, show z * t * ξ - i (a * b) = z * (t * ξ - i b) + i b * (z - i a) by rw [map_mul]; ring]
        exact st_lt hv ((st_mul h1 le_rfl).trans_lt h6) ((st_mul (st_of_sub hv h6 (st_mul t.2.1 ξ1)) le_rfl).trans_lt h3) }
  by_contra n
  obtain ⟨W, w1, w2⟩ := J.image_subset_nonunits_valuationSubring fun e => n (by simpa [J] using (Ideal.eq_top_iff_one J).1 e)
  have k : ∀ b ω, regularFunctionAlong (Qb p) y b → v (i b) ≤ 1 → regularFormAlong (Qb p) y ω → v (i b * ξ - i ω) < 1 → W.valuation (i b) < 1 := fun b ω a1 a2 a3 a4 =>
    w2 ⟨⟨i b, a2, b, a1, by simp⟩, ⟨ω, a3, a4⟩, rfl⟩
  have h1 : ∀ a, v a < 1 → a ∈ W := fun a l => w1 ⟨l.le, 0, fun V _ => zero_mem _, by simpa using l⟩
  obtain ⟨u, u1, u2⟩ : ∃ u, v (i u) ≤ 1 ∧ i u ∉ W := by
    obtain ⟨f, rfl⟩ : ∃ f, i f = ξ := hξ.1
    obtain ⟨q, q0, hq⟩ := d1_den (K := Qb p) f
    have r1 : regularFormAlong (Qb p) M.x (aeval M.x q * f) := by
      rw [← mul_one (_ * f)]; exact regularFormAlong_mul hq fun V l => dx_X_eq_one (k := Qb p) (F := M.F) ▸ ordw_dx_nonneg_of_mem V l
    have r2 : regularFunctionAlong (Qb p) M.x (aeval M.x q) := fun V l => aeval_mem_place₉ V l q
    have q1 : aeval M.x q ≠ 0 := fun e => RatFunc.algebraMap_ne_zero q0 ((_root_.map_eq_zero _).1 ((algebraMap_ratFunc_eq_aeval q).trans e))
    obtain ⟨b, b0, r3, r4⟩ : ∃ b, b ≠ 0 ∧ regularFunctionAlong (Qb p) y b ∧ regularFormAlong (Qb p) y (b * f) := by
      rcases hy with rfl | rfl
      · exact ⟨_, q1, r2, r1⟩
      · have x0 : M.x⁻¹ ≠ 0 := inv_ne_zero d1_x0
        obtain ⟨m, hm⟩ := exists_regularFunctionAlong_pow_mul x0 (by rwa [inv_inv] : regularFunctionAlong (Qb p) M.x⁻¹⁻¹ _)
        obtain ⟨n, hn⟩ := exists_pow_mul_regularForm x0 (by rwa [inv_inv] : regularFormAlong (Qb p) M.x⁻¹⁻¹ _)
        refine ⟨_, mul_ne_zero (pow_ne_zero n x0) (mul_ne_zero (pow_ne_zero m x0) q1), fun V l => mul_mem (pow_mem l _) (hm V l), ?_⟩
        rw [mul_left_comm, mul_assoc, mul_assoc]
        exact regularFormAlong_mul (fun V l => pow_mem l _) hn
    obtain ⟨c, e⟩ := H.vg b
    have e1 : v (i (c⁻¹ • b)) = 1 := by
      refine (d1_smul H.hc _ _).trans ?_
      rw [norm_inv, ← e, inv_mul_cancel₀ (AbsoluteValue.pos _ b0).ne']
    have := k _ (algebraMap _ _ c⁻¹ * (b * f)) (regularFunctionAlong_smul c⁻¹ r3) e1.le (regularFormAlong_mul (fun V _ => V.2.1 _) r4) (by rw [← map_mul, ← Algebra.smul_def, smul_mul_assoc]; simp)
    refine ⟨(c⁻¹ • b)⁻¹, by rw [map_inv₀, map_inv₀, e1, inv_one], ?_⟩
    rw [← W.valuation_le_one_iff, map_inv₀, map_inv₀, not_le]
    exact (one_lt_inv₀ (W.valuation.pos_iff.2 fun e => by simp only [e, map_zero, zero_ne_one] at e1)).2 this
  obtain ⟨-, b, ω, a1, a2, a3, a4⟩ := d1_loc hv hc G hD hξ h1 (fun c l => w1 ⟨(hc c).trans_le l, algebraMap _ _ c, fun V _ => V.2.1 c, by simp⟩) u1 u2 hy
    (w1 ⟨y1.le, y, fun V l => l, by simp⟩)
  exact (k b ω a1 (d1_pt W h1 u1 u2 _ ((W.valuation_le_one_iff _).1 a2.le)) a3 a4).ne a2
end

theorem d1_of : S0 → D1 := by
  intro _ p _ Y T v D x hT hv hc hx hD O G n hn
  have tr : Transcendental (Qb p) x := fun h => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    rw [Derivation.map_algebraMap] at hD
    exact zero_ne_one hD
  obtain ⟨M, i, e1, rfl, e2, -⟩ := SurfaceActionWeightCriterion.towerLevelFields_holds p Y (Qb p) T hT x hx tr O
  rw [← e1] at G ⊢
  have H := d1_H hv hc G
  have hn' : n = gen (Qb p) M.F + 1 := by rw [e2, hn]
  refine ⟨fun ξ hξ hI => ?_, fun a k ha => ?_⟩
  · choose ω r1 l1 using fun j => d1_glob hv hc G hD (hξ j) (.inl rfl)
    choose ω' r2 l2 using fun j => d1_glob hv hc G hD (hξ j) (.inr rfl)
    refine d1_p1 H hn' ω ω' r1 r2 (fun j => st_of_sub hv (l1 j) (d1_le hv hc G hD (hξ j))) (fun j => ?_) fun c j => ?_
    · have := st_tr hv ((v.map_sub _ _).trans_lt (l1 j)) (l2 j)
      rwa [← map_sub] at this
    · rcases (v.nonneg (∑ j, c j • ξ j)).eq_or_lt with z | z
      · exact ((hI c j).trans z.ge).trans (AbsoluteValue.nonneg _ _)
      refine (hI c j).trans (d1_eq hv (b := i (∑ j, c j • ω j)) ?_).ge
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine valuation_sum_lt hv _ _ z fun l _ => ?_
      rw [map_smul, ← smul_sub, d1_smul hc]
      exact (mul_le_mul_of_nonneg_right (hI c l) (v.nonneg _)).trans_lt (mul_lt_of_lt_one_right z (l1 l))
  · have x0 : i M.x ≠ 0 := (_root_.map_ne_zero i).2 d1_x0
    have aL : ∀ j, ∃ b, i b = a j := fun j => by
      have := div_mem (ha j).1 (pow_mem (show i M.x ∈ i.fieldRange from ⟨_, rfl⟩) k)
      rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ x0)] at this
    choose a' e using aL
    obtain rfl : (fun j => i (a' j)) = a := funext e
    simp only [← map_pow, ← map_mul] at ha
    obtain ⟨c, j, c1, c2, b, b', r1, r2, b1, b2, e⟩ := d1_p2 H hn' a' (fun j => ⟨k, fun V => mem_valuationSubring_of_mem_chart i (ha j) V.1 fun c _ => V.2.1 c⟩) fun j => by
      have := (mem_normValuationSubring_iff _).1 (mem_valuationSubring_of_mem_chart i (ha j) (normValuationSubring H.na) (fun c l => (H.hc c).trans_le l) H.x1)
      rwa [map_mul, map_pow, show v.comp i.toRingHom.injective M.x = 1 from abv_coordinate_eq_one H, one_pow, one_mul] at this
    refine ⟨c, j, c1, c2, i b, d1_chi G (.inl rfl) r1 b1, i b', map_inv₀ i M.x ▸ d1_chi G (.inr rfl) r2 b2, ?_⟩
    have := congrArg i e
    simp only [map_sum, map_smul, map_add] at this
    simp [this]
end ProPGrothendieck.CurveTowers.G

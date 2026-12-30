import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open IntermediateField ProPGrothendieck.CurveTowers.F Polynomial ProPGrothendieck.SurfaceActionLimitTower.A
open AbsoluteGrothendieck.L0 (Qb)
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {X Y : F} {β γ c e : k} (E : Y = X ^ 2 * (1 + β • Y + γ • Y ^ 2))
include E
theorem residue_values_quadratic_relation {V : ValuationSubring F} (pl : IsPlaceTrivialOnConstants k V) (a : V.valuation (X - algebraMap _ F c) < 1) (b : V.valuation (Y - algebraMap _ F e) < 1) : e = c ^ 2 * (1 + β * e + γ * e ^ 2) := by
  have z : ∀ c : k, V.valuation (algebraMap _ F c - algebraMap _ F c) < 1 := by simp
  have := place_valuation_mul_sub_lt_one pl (place_valuation_mul_sub_lt_one pl a a) (place_valuation_add_sub_lt_one (place_valuation_add_sub_lt_one (z 1) (place_valuation_mul_sub_lt_one pl (z β) b)) (place_valuation_mul_sub_lt_one pl (z γ) (place_valuation_mul_sub_lt_one pl b b)))
  rw [map_one, ← Algebra.smul_def, ← Algebra.smul_def, ← sq, ← sq, ← E, ← sq, ← sq] at this
  exact place_residue_unique pl b this
theorem isAlgebraic_of_quadratic_relation {M : IntermediateField k F} (m : X ∈ M) (x0 : X ≠ 0) : IsAlgebraic M Y := by
  lift X to M using m
  refine ⟨C (γ • X ^ 2) * Polynomial.X ^ 2 + C (β • X ^ 2 - 1) * Polynomial.X + C (X ^ 2), fun h => x0 ?_, ?_⟩
  · simpa [-map_pow] using congrArg (coeff · 0) h
  · simp only [Algebra.smul_def] at E
    simp [Algebra.smul_def]
    linear_combination -E
theorem valuation_lt_one_on_adjoin_of_same_residues {V V₀ : ValuationSubring F} (h : ∀ U, U = V ∨ U = V₀ → IsPlaceTrivialOnConstants k U ∧ U.valuation (X - algebraMap _ F c) < 1 ∧ U.valuation (Y - algebraMap _ F e) < 1) (x0 : X ≠ 0) (t0 : X - algebraMap _ F c ≠ 0)
    (w0 : 1 - c ^ 2 * (β + γ * (e + e)) ≠ 0) : ∀ a ∈ adjoin k {X, Y}, V₀.valuation a < 1 → V.valuation a < 1 := by
  obtain ⟨w, hw⟩ : ∃ w, w = algebraMap k F (1 - c ^ 2 * (β + γ * (e + e))) + algebraMap k F (-c ^ 2 * γ) * (Y - algebraMap k F e) := ⟨_, rfl⟩
  have v1 : ∀ U, U = V ∨ U = V₀ → U.valuation w = 1 := fun U u => by
    obtain ⟨pl, -, b⟩ := h U u
    have o := FinitelyGeneratedFields.valuation_eq_one_of_mem_of_inv_mem₉ U ((_root_.map_ne_zero _).2 w0) (place_algebraMap_mem pl _) (by rw [← map_inv₀]; exact place_algebraMap_mem pl _)
    rw [hw, U.valuation.map_add_eq_of_lt_left, o]
    rw [o, map_mul]
    exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (place_algebraMap_mem pl _))).trans_lt b
  have w1 : w ≠ 0 := fun z => by simpa [z] using v1 V (.inl rfl)
  have ee := congrArg (algebraMap k F) (residue_values_quadratic_relation E (h V (.inl rfl)).1 (h V (.inl rfl)).2.1 (h V (.inl rfl)).2.2)
  let R := Algebra.adjoin k {X, Y, w⁻¹}
  have mX : X ∈ R := Algebra.subset_adjoin (by simp)
  have mY : Y ∈ R := Algebra.subset_adjoin (by simp)
  have mw : w⁻¹ ∈ R := Algebra.subset_adjoin (by simp)
  have mc := R.algebraMap_mem
  obtain ⟨g, mg, eg⟩ : ∃ g ∈ R, Y = algebraMap k F e + (X - algebraMap _ F c) * g := ⟨_, mul_mem (mul_mem (add_mem mX (mc c)) (add_mem (add_mem (one_mem _) (mul_mem (mc β) mY)) (mul_mem (mc γ) (pow_mem mY 2)))) mw, by
    rw [← sub_eq_iff_eq_add', ← mul_assoc, eq_mul_inv_iff_mul_eq₀ w1, hw]
    simp only [Algebra.smul_def, map_mul, map_add, map_sub, map_pow, map_one, map_neg] at E ee ⊢
    linear_combination E - ee⟩
  have dec : ∀ a ∈ R, (∀ U, U = V ∨ U = V₀ → a ∈ U) ∧ ∃ b : k, ∃ g ∈ R, a = algebraMap k F b + (X - algebraMap _ F c) * g := fun a m => by
    induction m using Algebra.adjoin_induction with
    | mem x m =>
      obtain rfl | rfl | rfl := m
      · exact ⟨fun U u => mem_place_of_valuation_sub_lt_one₃ (h U u).1 (h U u).2.1, c, 1, one_mem _, by ring⟩
      · exact ⟨fun U u => mem_place_of_valuation_sub_lt_one₃ (h U u).1 (h U u).2.2, e, g, mg, eg⟩
      · refine ⟨fun U u => (U.valuation_le_one_iff _).1 (by rw [map_inv₀, v1 U u, inv_one]), (1 - c ^ 2 * (β + γ * (e + e)))⁻¹, _, neg_mem (mul_mem (mul_mem (mul_mem (mc (-c ^ 2 * γ)) mg) mw) (mc (1 - c ^ 2 * (β + γ * (e + e)))⁻¹)), ?_⟩
        rw [sub_eq_iff_eq_add'.2 eg] at hw
        have w2 := (_root_.map_ne_zero (algebraMap k F)).2 w0
        rw [map_inv₀, ← sub_eq_iff_eq_add', inv_sub_inv w1 w2]
        generalize algebraMap k F (1 - c ^ 2 * (β + γ * (e + e))) = z, algebraMap k F (-c ^ 2 * γ) = u at *
        field_simp
        linear_combination -hw
    | algebraMap r => exact ⟨fun U u => place_algebraMap_mem (h U u).1 r, r, 0, zero_mem _, by ring⟩
    | add _ _ _ _ a b =>
      obtain ⟨a0, q, g, a2, rfl⟩ := a
      obtain ⟨b0, q', g', b2, rfl⟩ := b
      exact ⟨fun U u => add_mem (a0 U u) (b0 U u), q + q', _, add_mem a2 b2, by rw [map_add]; ring⟩
    | mul _ _ _ m a b =>
      obtain ⟨a0, q, g, a2, rfl⟩ := a
      obtain ⟨b0, q', g', b2, rfl⟩ := b
      exact ⟨fun U u => mul_mem (a0 U u) (b0 U u), q * q', _, add_mem (mul_mem (mc q) b2) (mul_mem a2 m), by rw [map_mul]; ring⟩
  have sm : ∀ U, U = V ∨ U = V₀ → ∀ g ∈ R, U.valuation ((X - algebraMap _ F c) * g) < 1 := fun U u g m => by
    rw [map_mul]; exact (mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 ((dec g m).1 U u))).trans_lt (h U u).2.1
  have dv : ∀ a ∈ R, V₀.valuation a < 1 → ∃ g ∈ R, a = (X - algebraMap _ F c) * g := fun a m l => by
    obtain ⟨b, g, mg, e⟩ := (dec a m).2
    obtain rfl := place_residue_unique (h _ (.inr rfl)).1 (c := 0) (d := b) (by simpa using l) (sub_eq_iff_eq_add'.2 e ▸ sm _ (.inr rfl) g mg)
    exact ⟨g, mg, by simpa using e⟩
  have ind : ∀ n, ∀ a ∈ R, V₀.valuation a < V₀.valuation (X - algebraMap _ F c) ^ n → V.valuation a < V.valuation (X - algebraMap _ F c) ^ n := fun n => by
    induction n with
    | zero =>
      intro a m l
      obtain ⟨g, mg, rfl⟩ := dv a m (by simpa using l)
      simpa using sm _ (.inl rfl) g mg
    | succ n ih =>
      intro a m l
      obtain ⟨g, mg, rfl⟩ := dv a m (l.trans_le (pow_le_one' (h _ (.inr rfl)).2.1.le _))
      rw [map_mul, pow_succ'] at l ⊢
      exact mul_lt_mul_of_pos_left (ih g mg (lt_of_mul_lt_mul_left' l)) (zero_lt_iff.2 ((_root_.map_ne_zero _).2 t0))
  have pR : ∀ q : k[X], aeval X q ∈ R := fun q => (Algebra.adjoin_le (Set.singleton_subset_iff.2 mX) : Algebra.adjoin k {X} ≤ R) (aeval_mem_adjoin_singleton k X)
  intro a m l
  rw [← adjoin_simple_adjoin_simple, mem_restrictScalars, ← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic (isAlgebraic_of_quadratic_relation E (mem_adjoin_simple_self k X) x0)] at m
  obtain ⟨q, q0, mq⟩ : ∃ q : k[X], aeval X q ≠ 0 ∧ aeval X q * a ∈ R := by
    clear l
    induction m using Algebra.adjoin_induction with
    | mem x m => exact ⟨1, by simp, by rw [map_one, one_mul, m]; exact mY⟩
    | algebraMap r =>
      obtain ⟨f, q, e⟩ := (mem_adjoin_simple_iff _ _).1 r.2
      rw [show algebraMap _ F r = _ from e]
      by_cases q0 : aeval X q = 0
      · exact ⟨1, by simp, by simp [q0]⟩
      · exact ⟨q, q0, by rw [mul_div_cancel₀ _ q0]; exact pR f⟩
    | add _ _ _ _ a b =>
      obtain ⟨q, q0, a⟩ := a
      obtain ⟨r, r0, b⟩ := b
      exact ⟨q * r, by simp [q0, r0], by convert add_mem (mul_mem (pR r) a) (mul_mem (pR q) b) using 1; rw [map_mul]; ring⟩
    | mul _ _ _ _ a b =>
      obtain ⟨q, q0, a⟩ := a
      obtain ⟨r, r0, b⟩ := b
      exact ⟨q * r, by simp [q0, r0], by convert mul_mem a b using 1; rw [map_mul]; ring⟩
  have vq := fun U u => FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ U X c (place_algebraMap_mem (h U u).1) (h U u).2.1 q (by rintro rfl; simp at q0)
  have := ind _ _ mq (by rw [← vq _ (.inr rfl), map_mul]; exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((_root_.map_ne_zero _).2 q0)) l)
  rw [← vq _ (.inl rfl), map_mul] at this
  exact lt_of_mul_lt_mul_left' (this.trans_eq (mul_one _).symm)
end
theorem discExpansion_core (h0 : T.B.H0') (p2 : p ≠ 2) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {X Y : F} {π β γ ω : Qb p}
    (h : CircleCoordinateCondition (p := p) v X) (y : v Y ≤ 1) (w : ‖π‖ < 1) (b : ‖β‖ ≤ 1) (c : ‖γ‖ ≤ 1) (o : ‖ω‖ ≤ 1) (E : Y = X ^ 2 * (1 + (π * β) • Y + (π * (π * γ)) • Y ^ 2)) (eL : adjoin (Qb p) {X, Y} = L) (al : Algebra.IsAlgebraic L F) (d : D X ≠ 0) :
    ∃ W, T.L.IsDiscParameter₂ v D L W (X - algebraMap _ F ω) ∧ ∀ V, T.L.PlaceLiesInLocalDisc p W V ↔ IsPlaceTrivialOnConstants (Qb p) V ∧ ∃ c e : Qb p, ‖c - ω‖ < 1 ∧ ‖e‖ = ‖c‖ ^ 2 ∧ V.valuation (X - algebraMap _ F c) < 1 ∧ V.valuation (Y - algebraMap _ F e) < 1 := by
  have t0 : ∀ c : Qb p, X - algebraMap _ F c ≠ 0 := fun c => v.pos_iff.1 (by rw [h]; positivity)
  have x0 : X ≠ 0 := by simpa using t0 0
  have mX : ∀ M : IntermediateField (Qb p) F, X - algebraMap _ F ω ∈ M ↔ X ∈ M := fun M => by rw [sub_eq_add_neg, add_mem_cancel_right (neg_mem (M.algebraMap_mem ω))]
  have eL' : adjoin (Qb p) {X - algebraMap _ F ω, Y} = L := eL ▸ eq_of_forall_ge_iff fun M => by simp only [adjoin_le_iff, Set.insert_subset_iff, SetLike.mem_coe, mX]
  obtain ⟨A, em, mY⟩ := exists_expansion_on_disc na vc (gs_integral_series_property h o) y w b (norm_mul_lt_one_of_lt_one_of_le_one w c).le o (by rwa [sub_add_cancel])
  rw [eL'] at em
  have al' : Algebra.IsAlgebraic (Qb p)⟮X - algebraMap _ F ω⟯ F := by
    have a := isAlgebraic_adjoin_simple (isAlgebraic_of_quadratic_relation E ((mX _).1 (mem_adjoin_simple_self _ _)) x0).isIntegral
    rw [← eL', ← adjoin_simple_adjoin_simple] at al
    have : Algebra.IsAlgebraic (Qb p)⟮X - algebraMap _ F ω⟯⟮Y⟯ F := al
    exact .trans _ (Qb p)⟮X - algebraMap _ F ω⟯⟮Y⟯ F
  obtain ⟨W, dk, aW⟩ := (h0 p F v D L p2 na vc _ al' (by simpa using d)).2 A em
  have co : ∀ {c : Qb p}, ‖c - ω‖ < 1 → ‖c‖ ≤ 1 := fun l => by simpa using! abv_add_le_of_le_of_le isNonarchimedean_toAbsoluteValue_qb l.le o
  have fw : ∀ V, T.L.PlaceLiesInLocalDisc p W V → ∃ c e : Qb p, ‖c - ω‖ < 1 ∧ ‖e‖ = ‖c‖ ^ 2 ∧ V.valuation (X - algebraMap _ F c) < 1 ∧ V.valuation (Y - algebraMap _ F e) < 1 := fun V sz => by
    obtain ⟨a, a1, a2⟩ := sz.2 _ dk.2.2.2.2.2.fst
    obtain ⟨e, e1, -⟩ := sz.2 Y (aW _ mY y)
    have l : v (algebraMap _ F π * Y) < 1 := by rw [map_mul, vc]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) w y
    obtain ⟨u, u1, u2⟩ := sz.2 _ (aW _ (mul_mem (em.2.1 π w.le) mY) l.le)
    obtain rfl := place_residue_unique sz.1 u1 (place_valuation_mul_sub_lt_one sz.1 (c := π) (by simp) e1)
    replace u2 := u2 (G.a0_lt dk.1 l)
    rw [sub_sub, ← map_add] at a1
    refine ⟨_, e, by simpa using a2 dk.2.1.2.1, ?_, a1, e1⟩
    rw [residue_values_quadratic_relation E sz.1 a1 e1, norm_mul, norm_pow, show 1 + π * β * e + π * (π * γ) * e ^ 2 = 1 + (π * e * β + π * e * (π * e * γ)) by ring,
      norm_one_add_eq_one_of_lt_one₂ (abv_add_lt_of_lt_of_lt isNonarchimedean_toAbsoluteValue_qb (norm_mul_lt_one_of_lt_one_of_le_one u2 b) (norm_mul_lt_one_of_lt_one_of_le_one u2 (norm_mul_lt_one_of_lt_one_of_le_one u2 c).le)), mul_one]
  refine ⟨W, dk, fun V => ⟨fun sz => ⟨sz.1, fw V sz⟩, fun ⟨pl, a, e, a1, e1, a2, e2⟩ => ⟨pl, fun z m => ?_⟩⟩⟩
  obtain ⟨-, -, -, -, ex, -⟩ := dk.2.2.2.2.2
  obtain ⟨U, sz, u⟩ := ex _ a1
  obtain ⟨a', e', -, e3, a4, e4⟩ := fw U sz
  rw [sub_sub, ← map_add, add_sub_cancel] at u
  obtain rfl := place_residue_unique sz.1 u a4
  have w0 : ∀ e e' : Qb p, ‖e‖ = ‖a‖ ^ 2 → ‖e'‖ = ‖a‖ ^ 2 → 1 - a ^ 2 * (π * β + π * (π * γ) * (e + e')) ≠ 0 := fun e e' k k' z => by
    have a5 := norm_pow_le_one_qb (co a1) 2
    rw [← norm_pow] at k k'
    have := norm_mul_lt_one_of_lt_one_of_le_one w ((integralElementsSubring₂ isNonarchimedean_toAbsoluteValue_qb).mul_mem a5 (add_mem b (mul_mem (norm_mul_lt_one_of_lt_one_of_le_one w c).le (add_mem (k.trans_le a5) (k'.trans_le a5)))))
    rw [show π * _ = 1 by linear_combination -z, norm_one] at this
    exact this.false
  obtain rfl : e = e' := sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination residue_values_quadratic_relation E pl a2 e2 - residue_values_quadratic_relation E sz.1 u e4)).resolve_left (w0 e e' e1 e3))
  obtain ⟨r, r1, r2⟩ := sz.2 z m
  exact ⟨r, valuation_lt_one_on_adjoin_of_same_residues E (V := V) (V₀ := U) (by rintro _ (rfl | rfl); exacts [⟨pl, a2, e2⟩, ⟨sz.1, u, e4⟩]) x0 (t0 a) (w0 e e e1 e1) _ (eL ▸ sub_mem ((dk.2.2.1 z).1 m).1 (L.algebraMap_mem r)) r1, r2⟩
theorem exists_common_factor_of_norm_lt_one {b c : Qb p} (h : ‖b‖ < 1) (k : ‖c‖ < 1) : ∃ π β γ : Qb p, ‖π‖ < 1 ∧ ‖β‖ ≤ 1 ∧ ‖γ‖ ≤ 1 ∧ b = π * β ∧ c = π * (π * γ) := by
  have dv : ∀ a b : Qb p, ‖a‖ ≤ ‖b‖ → ∃ c, ‖c‖ ≤ 1 ∧ a = b * c := fun a b l => by
    by_cases z : b = 0
    · exact ⟨0, by simp, by simpa [z] using l⟩
    · exact ⟨a / b, by rw [norm_div]; exact div_le_one_of_le₀ l (norm_nonneg _), (mul_div_cancel₀ _ z).symm⟩
  obtain ⟨δ, rfl⟩ := IsAlgClosed.exists_eq_mul_self c
  rw [norm_mul, ← sq, sq_lt_one_iff₀ (norm_nonneg _)] at k
  obtain l | l := le_total ‖b‖ ‖δ‖
  · obtain ⟨β, m, e⟩ := dv _ _ l
    exact ⟨δ, β, 1, k, m, norm_one.le, e, by ring⟩
  · obtain ⟨β, m, rfl⟩ := dv _ _ l
    exact ⟨b, 1, β ^ 2, h, norm_one.le, norm_pow_le_one_qb m 2, by ring, by ring⟩
theorem dq_of_h0_db (h0 : T.B.H0') (db : EllipticAuxiliaryLemma) : CircleDiscsLemma := by
  intro p _ F _ _ v D L p2 na vc f x y X ϖ ρ on eL al dx dp ω o
  have d : D X ≠ 0 := fun z => by simpa [z] using (db p F v D L p2 na vc f x y X ϖ ρ on eL al dx dp).2.1
  obtain ⟨e1, gs, vx, r1, hb, hc, d0⟩ := dp
  have w0 : ϖ ≠ 0 := by rintro rfl; simp at vx
  have x0 : x ≠ 0 := by rintro rfl; simp at vx
  have X0 : X ≠ 0 := by rintro rfl; simp at d
  have y0 : y ≠ 0 := by rintro rfl; simp [w0, X0] at e1
  have w1 := (_root_.map_ne_zero (algebraMap _ F)).2 w0
  have r0 : 0 ≤ ρ := le_trans (by positivity) hb.le
  rw [← norm_pow, ← norm_mul] at hb hc
  obtain ⟨π, β, γ, w, b, c, e2, e3⟩ := exists_common_factor_of_norm_lt_one (hb.trans_le r1) (hc.trans_le (pow_le_one₀ r0 r1))
  have e4 : y ^ 2 = x ^ 3 + algebraMap _ F f.b * x ^ 2 + algebraMap _ F f.c * x := by
    have a : algebraMap _ F f.a = 1 := on.1
    simpa [Cubic.toPoly, Cubic.map, a, d0] using on.2.2
  obtain ⟨Y, eY⟩ : ∃ Y, x⁻¹ = algebraMap _ F (ϖ ^ 2) * Y := ⟨_, (mul_inv_cancel_left₀ (by simpa using w0) _).symm⟩
  have e5 : algebraMap _ F ϖ * X * y = -x := by rw [← Algebra.smul_def, e1, div_mul_cancel₀ _ y0]
  have e6 : x * (algebraMap _ F ϖ ^ 2 * Y) = 1 := by rw [← map_pow, ← eY, mul_inv_cancel₀ x0]
  obtain ⟨W, dk, h⟩ := discExpansion_core h0 p2 na vc (Y := Y) gs (by
      have := congrArg v e6
      rw [← mul_assoc, map_mul, map_mul, map_pow, vc, vx, one_mul, map_one] at this
      exact this.le) w b c o (by
      rw [← e2, ← e3]
      simp only [Algebra.smul_def, map_mul, map_pow]
      generalize algebraMap _ F ϖ = P, algebraMap _ F f.b = B, algebraMap _ F f.c = G at *
      have a : Y = 1 / (x * P ^ 2) := by field_simp; linear_combination e6
      have b : X = -x / (P * y) := by field_simp; linear_combination e5
      rw [a, b]
      field_simp
      linear_combination e4) (eL ▸ eq_of_forall_ge_iff fun M => by
      simp only [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
      have m := M.algebraMap_mem ϖ
      refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ⟨?_, ?_⟩⟩
      · have k : x ∈ M := by rw [eq_inv_of_mul_eq_one_left e6]; exact inv_mem (mul_mem (pow_mem m 2) b)
        exact ⟨k, by rw [(eq_inv_mul_iff_mul_eq₀ (mul_ne_zero w1 X0)).2 e5]; exact mul_mem (inv_mem (mul_mem m a)) (neg_mem k)⟩
      · rw [mul_right_comm] at e5
        rw [(eq_inv_mul_iff_mul_eq₀ (mul_ne_zero w1 y0)).2 e5]; exact mul_mem (inv_mem (mul_mem m b)) (neg_mem a)
      · rw [← mul_assoc] at e6
        rw [eq_inv_of_mul_eq_one_right e6]; exact inv_mem (mul_mem a (pow_mem m 2))) al d
  refine ⟨W, dk, fun V => (h V).trans (and_congr_right fun pl => exists_congr fun c => ⟨fun ⟨e, a1, a2, a3, a4⟩ => ⟨ϖ ^ 2 * e, a1, by rw [norm_mul, norm_mul, a2, norm_pow, mul_pow], a3, ?_⟩,
    fun ⟨e, a1, a2, a3, a4⟩ => ⟨(ϖ ^ 2)⁻¹ * e, a1, by rw [norm_mul, a2, norm_mul, norm_inv, norm_pow, mul_pow, inv_mul_cancel_left₀ (by simpa using w0)], a3, ?_⟩⟩)⟩
  · exact eY ▸ place_valuation_mul_sub_lt_one pl (by simp) a4
  · have := place_valuation_mul_sub_lt_one pl (x := algebraMap _ F (ϖ ^ 2)⁻¹) (c := (ϖ ^ 2)⁻¹) (by simp) a4
    rwa [eY, map_inv₀, inv_mul_cancel_left₀ (by simpa using w0)] at this
theorem ellipticTowerStatement_of (h0 : T.B.H0') (db : EllipticAuxiliaryLemma) : EllipticTowerStatement := fun p _ F _ _ v D L p2 na vc f x y X ϖ ρ on eL al dx dp _ => dq_of_h0_db h0 db p F v D L p2 na vc f x y X ϖ ρ on eL al dx dp
end ProPGrothendieck.CurveTowers.U.M

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.M Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem abv_chord_slope_sub_le_cube {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {x y : F} {u w e₁ e₂ : Qb p} {B : ℝ} (B1 : 1 ≤ B)
    (hx : v x ≤ B) (hy : v y ≤ B) (h1 : ‖e₁‖ ≤ B) (h2 : ‖e₂‖ ≤ B) (n : x - algebraMap _ F u ≠ 0) (l : (v (x - algebraMap _ F u))⁻¹ ≤ B) (q : w ^ 2 = u * (u - e₁) * (u - e₂)) :
    v ((y + algebraMap _ F w) / (x - algebraMap _ F u) - algebraMap _ F (if ‖u‖ ≤ 1 then 0 else -w / u)) ≤ B ^ 3 := by
  have k : ∀ m M, ‖u‖ ≤ m ^ 2 → 0 ≤ m → B ≤ M → ‖u‖ ≤ M → ‖w‖ ≤ m * M := fun m M a b c d => (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg b (by linarith)) two_ne_zero).1 (by
    rw [← norm_pow, q, norm_mul, norm_mul, mul_pow, sq M, ← mul_assoc]
    exact mul_le_mul (mul_le_mul a (norm_sub_le_of_both_le d (h1.trans c)) (norm_nonneg _) (by positivity)) (norm_sub_le_of_both_le d (h2.trans c)) (norm_nonneg _) (mul_nonneg (by positivity) (by linarith)))
  have b3 : B * B ≤ B ^ 3 := by nlinarith
  have i0 := inv_nonneg.2 (v.nonneg (x - algebraMap _ F u))
  split_ifs with o
  · rw [map_zero, sub_zero, map_div₀, div_eq_mul_inv]
    exact (mul_le_mul ((na _ _).trans (max_le hy (by rw [vc]; simpa using k 1 B (by simpa) zero_le_one le_rfl (o.trans B1)))) l i0 (by linarith)).trans b3
  rw [not_le] at o
  have u0 := one_pos.trans o
  have := (map_ne_zero (algebraMap _ F)).2 (norm_pos_iff.1 u0)
  rw [show _ - _ = y / (x - algebraMap _ F u) + algebraMap _ F w / algebraMap _ F u / (x - algebraMap _ F u) * x by rw [map_div₀, map_neg]; field_simp; ring]
  refine (na _ _).trans (max_le ?_ ?_)
  · rw [map_div₀, div_eq_mul_inv]
    exact (mul_le_mul hy l i0 (by linarith)).trans b3
  rw [map_mul, map_div₀, map_div₀, vc, vc, pow_succ]
  refine mul_le_mul ?_ hx (v.nonneg _) (by positivity)
  have u2 : ‖u‖ ≤ ‖u‖ ^ 2 := by nlinarith
  rcases le_or_gt ‖u‖ B with c | c
  · rw [div_eq_mul_inv, sq]
    exact mul_le_mul ((div_le_iff₀' u0).2 (k _ _ u2 u0.le le_rfl c)) l i0 (by linarith)
  · rw [sub_eq_add_neg, (CompatibilityTheory.IsNonarchimedean.add_eq_right_of_lt na) (by rw [v.map_neg, vc]; exact hx.trans_lt c), v.map_neg, vc, div_div]
    exact (div_le_one_of_le₀ (k _ _ u2 u0.le c.le le_rfl) (by positivity)).trans (one_le_pow₀ B1)
section
variable {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
omit [Algebra (Qb p) Ω] in
theorem exists_limit_or_inv_limit_zero (a : ℕ → Ω) : (∃ k, L.HasLimitInField a k) ∨ L.HasLimitInField a⁻¹ 0 := by
  rcases L.F.em (fun n => v (a n) ^ p ^ n ≤ 1) with h | h
  · exact .inl ((LimitField₂.exists_hasLimitInField_norm_le h).imp fun _ o => o.1)
  obtain ⟨k, o, -⟩ := LimitField₂.exists_hasLimitInField_norm_le (L := L) (a := a⁻¹) (C := 1) (h.mono fun n o => by rw [Pi.inv_apply, map_inv₀, inv_pow]; exact inv_le_one_of_one_le₀ (not_le.1 o).le)
  by_cases k0 : k = 0
  exacts [.inr (k0 ▸ o), .inl ⟨_, inv_inv a ▸ o.inv k0⟩]
theorem l2_ne (vc : ∀ c : Qb p, v (algebraMap _ Ω c) = ‖c‖) {c : ℕ → Qb p} {k} (h : L.Lc c k) {δ : ℝ} (d0 : 0 < δ) (l : ∀ᶠ a in atTop, δ ≤ ‖c a‖ ^ p ^ a) : k ≠ 0 :=
  norm_pos_iff.1 (d0.trans_le (ge_of_tendsto (LimitField₂.HasLimitInField.nrm h) ((l.filter_mono L.le).mono fun a o => by rwa [vc])))
end
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {σ : Y.Q} (a k : ℕ)
theorem pow_mem_level_iff_dvd (h : t σ = 1) (h' : t' σ = ofAdd 1) (i : ℕ) : σ ^ i ∈ TowerLevelSubgroup t t' a k ↔ p ^ k ∣ i := by
  rw [l1_mem, map_pow t, map_pow t', h, h', one_pow, toAdd_pow, toAdd_ofAdd, nsmul_one, toAdd_one, and_iff_right (dvd_zero _), ← Int.cast_natCast i, PadicInt.pow_p_dvd_int_iff]
  exact_mod_cast Iff.rfl
theorem l2_sup (h : t σ = 1) (h' : t' σ = ofAdd 1) : TowerLevelSubgroup t t' a 0 = TowerLevelSubgroup t t' a k ⊔ Subgroup.zpowers σ := by
  refine le_antisymm (fun g m => ?_) (sup_le (level_antitone₂ a k.zero_le) (Subgroup.zpowers_le.2 (mem_level_zero_of_eq_one h a)))
  rw [← inv_mul_cancel_right g (σ ^ (t' g).toAdd.appr k)]
  refine Subgroup.mul_mem_sup (l1_mem.2 ?_) (Subgroup.npow_mem_zpowers ..)
  simpa [h, h', ← sub_eq_add_neg] using And.intro (l1_mem.1 m).1 (Ideal.mem_span_singleton.1 (PadicInt.appr_spec k (t' g).toAdd))
variable (ab : IsUnramifiedClassBasis T t t') (ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker)) (a0 : α a ≠ 0) {X Z : T.KK} {u w : ValuationSubring T.KK → Qb p} (hX : xs t t' e α k a = X) (hZ : ys t t' e α k a = Z)
  (hu : ∀ V, us t t' e α k V a = u V) (hw : ∀ V, ws t t' e α k V a = w V)
include ab ok a0 hX hZ
theorem l2_sz (sw : BestShiftCoordinate) {v : AbsoluteValue T.KK ℝ} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {s} (S : IsSmoothWithCoordinate v e.D (fx _ T.af (TowerLevelSubgroup t t' a k)) s) :
    ∃ b : Qb p, (∀ c : Qb p, v (X - algebraMap _ _ b) ≤ v (X - algebraMap _ _ c)) ∧ v Z = v (e.D s) / ‖α a‖ * v (X - algebraMap _ _ b) ∧ v X ≤ (v (e.D s) / ‖α a‖) ^ 2 ∧ ‖b‖ ≤ v X := by
  obtain ⟨ad, on, -⟩ := ok.2.2 (lvO ab a k) (ker_inf_ker_le_level a k)
  obtain ⟨b, h⟩ := absoluteValue_bounds_le_derivation_sq Y.odd na vc sw rfl S on rfl ad
  obtain ⟨-, h1, h2, h3, h4, -⟩ := h _ rfl
  have n0 := norm_pos_iff.2 a0
  have A0 := (map_ne_zero (algebraMap _ T.KK)).2 a0
  have q : ∀ c : Qb p, v (X - algebraMap _ _ c) = max (v (e.x (TowerLevelSubgroup t t' a k) - algebraMap _ _ b)) ‖c * α a ^ 2 - b‖ / ‖α a‖ ^ 2 := fun c => by
    refine Eq.trans ?_ (congrArg (· / _) (h1 _))
    rw [← vc, ← map_pow, ← map_div₀, ← hX, xs]
    congr 1
    simp only [Algebra.smul_def, map_inv₀, map_pow, map_sub, map_mul, lvO]
    field_simp
    ring
  have q0 : v X = _ := (congrArg v (by simp)).trans (q 0)
  have qb := q (b / α a ^ 2)
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 a0), sub_self, norm_zero, max_eq_left (v.nonneg _)] at qb
  rw [zero_mul, zero_sub, norm_neg] at q0
  refine ⟨b / α a ^ 2, fun c => by rw [qb, q]; gcongr; exact le_max_left .., ?_, by rw [q0, div_pow]; gcongr; exact max_le h3 h4, by rw [q0, norm_div, norm_pow]; gcongr; exact le_max_right ..⟩
  rw [qb, ← hZ, ys, Algebra.smul_def, map_mul, vc, norm_inv, norm_pow]
  refine (congrArg (_ * ·) h2).trans ?_
  simp only [lvO]
  field_simp
include hu hw
theorem coordinate_translation_identity (w2 : W2) : u (e.E 0) = 0 ∧ Z ^ 2 = X * (X - algebraMap _ _ (u (e.E 1))) * (X - algebraMap _ _ (u (e.E 2))) ∧ (∀ c : Qb p, X - algebraMap _ _ c ≠ 0) ∧
    (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) e.O V → w V ^ 2 = u V * (u V - u (e.E 1)) * (u V - u (e.E 2)) ∧ fs t t' e α k V a = (Z + algebraMap _ _ (w V)) / (X - algebraMap _ _ (u V))) ∧
    (∀ i j, PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) (e.E i) (e.E j) → i = j) ∧ ∀ d ∉ TowerLevelSubgroup t t' a k, ∀ V, V = mv T d e.O → u (mv T d⁻¹ e.O) = u V ∧ w (mv T d⁻¹ e.O) = -w V ∧
      (T.af d X - T.af d⁻¹ X) * (X - algebraMap _ _ (u V)) ^ 2 = 4 * Z * algebraMap _ _ (w V) ∧
      T.af d X * T.af d⁻¹ X = ((X * algebraMap _ _ (u V) - algebraMap _ _ (u (e.E 1)) * algebraMap _ _ (u (e.E 2))) / (X - algebraMap _ _ (u V))) ^ 2 := by
  obtain ⟨-, on, -, e0, pE, -⟩ := ok.2.2 (lvO ab a k) (ker_inf_ker_le_level a k)
  obtain ⟨p1, p2, p3⟩ := w2 p Y T t t' e ab ok (lvO ab a k) (ker_inf_ker_le_level a k)
  have ne := w2_ne ok (U := lvO ab a k) (ker_inf_ker_le_level a k)
  have ds := cubic_discr_ne_zero ok (U := lvO ab a k) (ker_inf_ker_le_level a k)
  replace on := sq_eq_cubic_of_onCubic on
  simp only [lvO, xs, ys, us, ws, fs] at *
  generalize TowerLevelSubgroup t t' a k = U at *
  have A0 := (map_ne_zero (algebraMap _ T.KK)).2 a0
  simp only [Algebra.smul_def, map_inv₀, map_pow, El.f, Cubic.map, map_sub, map_neg, map_mul, map_zero] at hX hZ on ⊢
  have q1 : Z ^ 2 = X * (X - algebraMap _ _ (u (e.E 1))) * (X - algebraMap _ _ (u (e.E 2))) := by
    simp only [← hX, ← hZ, ← hu, map_div₀, map_pow, mul_pow, on]
    field_simp
    ring
  have n1 : ∀ c : Qb p, X - algebraMap _ _ c ≠ 0 := fun c o => ne (c * α a ^ 2) (by
    rw [map_mul, map_pow, ← sub_eq_zero.1 o, ← hX]
    field_simp
    ring)
  have q2 : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T U e.O V → w V ^ 2 = u V * (u V - u (e.E 1)) * (u V - u (e.E 2)) ∧ (algebraMap _ _ (α a))⁻¹ * e.φ U V = (Z + algebraMap _ _ (w V)) / (X - algebraMap _ _ (u V)) := fun V b c => by
    constructor
    · simp only [← hu, ← hw, div_pow, sq_eq_cubic_of_onCubic ((p1 _ _).2 ⟨V, b, c, rfl, rfl⟩), El.f]
      field_simp
      ring
    have := ne (e.u U V)
    rw [eq_div_iff (n1 _), El.φ, if_neg c, ph]
    simp only [← hX, ← hZ, ← hu, ← hw, map_div₀, map_pow]
    field_simp
  have q3 : ∀ d ∉ U, T.af d X = spX (algebraMap _ _ (-u (e.E 1) - u (e.E 2))) X Z (algebraMap _ _ (u (mv T d e.O))) (algebraMap _ _ (w (mv T d e.O))) := fun d n => by
    rw [spX, ph, ← (q2 _ (translate_isPlace ok.1 d) (mt ((p3 d).1 _ ok.1).1.1 n)).2]
    simp only [← hX, ← hu, map_mul, map_inv₀, map_pow, tower_action_algebraMap, ((p3 d).2 n _ rfl).2.2.1, El.f, map_add, map_sub, map_neg, map_div₀]
    field_simp
  refine ⟨by rw [← hu, e0, zero_div], q1, n1, q2, fun i j c => ?_, fun d n V o => ?_⟩
  · have := ((p2 _ _ (pE i).1 (pE j).1 (pE i).2 (pE j).2).1 c).1
    have z : e.u U (e.E 1) ≠ 0 ∧ e.u U (e.E 2) ≠ 0 ∧ e.u U (e.E 1) ≠ e.u U (e.E 2) := by
      refine ⟨fun o => ds ?_, fun o => ds ?_, fun o => ds ?_⟩ <;> simp only [El.f, Cubic.discr, o] <;> ring
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (e0.symm.trans this).symm z.1 | exact absurd (e0.symm.trans this).symm z.2.1 | exact absurd (this.trans e0) z.1 | exact absurd (this.trans e0) z.2.1 | exact absurd this z.2.2 | exact absurd this.symm z.2.2
  obtain ⟨b1, b2, -⟩ := (p3 d).2 n V o
  replace b1 : u (mv T d⁻¹ e.O) = u V := by rw [← hu, ← hu, b1]
  replace b2 : w (mv T d⁻¹ e.O) = -w V := by rw [← hw, ← hw, b2, neg_div]
  have r := congrArg (algebraMap (Qb p) T.KK) (q2 V (o ▸ translate_isPlace ok.1 d) (o ▸ mt ((p3 d).1 _ ok.1).1.1 n)).1
  rw [q3 d n, q3 d⁻¹ (mt inv_mem_iff.1 n), b1, b2, ← o, map_neg]
  refine ⟨rfl, rfl, ?_, addX_mul_addX_neg (sub_ne_zero.1 (n1 _)) (by rw [q1, map_sub, map_neg]; ring) (by simp only [map_sub, map_neg, map_mul, map_pow] at r ⊢; rw [r]; ring)⟩
  have := n1 (u V)
  simp only [spX, ph]
  field_simp
  ring
theorem l2_id (w2 : W2) (w3 : W3) (h : t σ = 1) (h' : t' σ = ofAdd 1) : X ^ 2 * ∏ i ∈ Ico 1 (p ^ k), ((X * algebraMap _ _ (u (mv T (σ ^ i) e.O)) - algebraMap _ _ (u (e.E 1)) * algebraMap _ _ (u (e.E 2))) / (X - algebraMap _ _ (u (mv T (σ ^ i) e.O)))) ^ 2 =
    ((∏ i ∈ Ico 1 (p ^ k), algebraMap _ _ (u (mv T (σ ^ i) e.O))) * xs t t' e α 0 a) ^ 2 := by
  have n0 := pow_pos hp.out.pos k
  obtain ⟨-, -, -, e0, pE, -⟩ := ok.2.2 (lvO ab a 0) (ker_inf_ker_le_level a 0)
  have q := ((w3 p Y T t t' e ab ok (lvO ab a k) (ker_inf_ker_le_level a k) σ (p ^ k) _ n0.ne' (pow_mem_level_iff_dvd a k h h') (l2_sup a k h h')).2.2 _ (pE 0).1).2 (pE 0).2
  have e1 := (ok.2.2 (lvO ab a k) (ker_inf_ker_le_level a k)).2.2.2.1
  simp only [lvO] at q e0 e1
  simp only [e0, e1, map_zero, sub_zero, Algebra.smul_def, map_prod] at q
  rw [range_eq_Ico, prod_eq_prod_Ico_succ_bot n0, pow_zero, map_one, RingAut.one_apply, zero_add] at q
  replace q : X * ∏ i ∈ Ico 1 (p ^ k), T.af (σ ^ i) X = (∏ i ∈ Ico 1 (p ^ k), algebraMap _ _ (u (mv T (σ ^ i) e.O))) * xs t t' e α 0 a := by
    simp only [← hX, ← hu, xs, us, Algebra.smul_def, map_mul, tower_action_algebraMap, div_eq_inv_mul, prod_mul_distrib]
    linear_combination (algebraMap (Qb p) T.KK (α a ^ 2)⁻¹ * ∏ i ∈ Ico 1 (p ^ k), algebraMap (Qb p) T.KK (α a ^ 2)⁻¹) * q
  have r := prod_Ico_reflect (fun i => T.af (σ ^ i) X) 1 (p ^ k).le_succ
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at r
  rw [← q, mul_pow, sq (∏ i ∈ _, _)]
  nth_rewrite 2 [← r]
  rw [← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun i m => ?_)
  rw [← ((coordinate_translation_identity a k ab ok a0 hX hZ hu hw w2).2.2.2.2.2 _ (fun o => (mem_Ico.1 m).2.not_ge (Nat.le_of_dvd (mem_Ico.1 m).1 ((pow_mem_level_iff_dvd a k h h' i).1 o))) _ rfl).2.2.2,
    show σ ^ (p ^ k - i) = (σ ^ i)⁻¹ * σ ^ p ^ k by rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.add_sub_cancel' (mem_Ico.1 m).2.le], map_mul T.af, RingAut.mul_apply,
    tower_mem_fixedField_iff₂.1 (hX ▸ (coordinates_mem_fixedField_level ab ok a k).1) _ ((pow_mem_level_iff_dvd a k h h' _).2 dvd_rfl)]
end ProPGrothendieck.CurveTowers.U

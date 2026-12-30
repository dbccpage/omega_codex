import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part18

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.SurfaceActionLimitTower.A Polynomial
open ProPGrothendieck.SurfaceActionWeightCriterion (valuation_map_lt_one_iff_of_mem_iff₂)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (mxE regularAtPlacesSubring)
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {s y : F} {V : ValuationSubring F} {c : k} {P : k[X][X]}
theorem exists_polynomial_relation_no_common_root (x : F) [Algebra.IsAlgebraic k⟮x⟯ F] (ht : Transcendental k s) (y : F) : ∃ P : k[X][X], (∀ c, ∃ i, ¬ (P.coeff i).IsRoot c) ∧ ∑ i ∈ P.support, aeval s (P.coeff i) * y ^ i = 0 := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set F)) F := IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have h1 : Algebra.trdeg k F ≤ Cardinal.mk Unit := by simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set F)
  have h2 : AlgebraicIndependent k (fun _ : Unit => s) := algebraicIndependent_unique_type_iff.2 ht
  have al := (h2.isTranscendenceBasis_of_trdeg_le_of_finite h1).isAlgebraic
  rw [Set.range_const] at al
  obtain ⟨Q, q0, q⟩ := al.1 y
  obtain ⟨P, rfl⟩ := map_surjective (algEquivOfTranscendental k s ht).toRingHom (algEquivOfTranscendental k s ht).surjective Q
  have p0 : P ≠ 0 := fun o => q0 (by rw [o, Polynomial.map_zero])
  rw [aeval_def, eval₂_map, show (algebraMap _ F).comp (algEquivOfTranscendental k s ht).toRingHom = (aeval s : k[X] →ₐ[k] F).toRingHom from RingHom.ext fun f => by simp] at q
  refine ⟨P.primPart, fun c => by_contra fun n => not_isUnit_X_sub_C c (P.isPrimitive_primPart _ ((C_dvd_iff_dvd_coeff _ _).2 fun i => dvd_iff_isRoot.2 (not_not.1 fun o => n ⟨i, o⟩))), ?_⟩
  exact (eval₂_eq_sum.trans (sum_def _ _)).symm.trans (eval₂_primPart_eq_zero (transcendental_iff_injective.1 ht) p0 q)
theorem valuation_terms_eq_of_polynomial_relation (h : IsPlaceTrivialOnConstants k V) (e : mxE V s c) (s0 : s - algebraMap _ _ c ≠ 0) (y0 : y ≠ 0) (n : P.support.Nonempty) (q : ∑ i ∈ P.support, aeval s (P.coeff i) * y ^ i = 0) : ∃ i ∈ P.support, ∃ j ∈ P.support, i < j ∧
    V.valuation (s - algebraMap _ _ c) ^ (P.coeff i).rootMultiplicity c * V.valuation y ^ i = V.valuation (s - algebraMap _ _ c) ^ (P.coeff j).rootMultiplicity c * V.valuation y ^ j := by
  classical
  have f : ∀ i ∈ P.support, V.valuation (aeval s (P.coeff i) * y ^ i) = V.valuation (s - algebraMap _ _ c) ^ (P.coeff i).rootMultiplicity c * V.valuation y ^ i := fun i m => by
    rw [map_mul, map_pow, FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ V s c (place_algebraMap_mem h) e _ (mem_support_iff.1 m)]
  obtain ⟨i, m, l⟩ := P.support.exists_max_image (fun i => V.valuation (aeval s (P.coeff i) * y ^ i)) n
  have i0 : V.valuation (aeval s (P.coeff i) * y ^ i) ≠ 0 := by rw [f i m]; simp [s0, y0]
  by_contra! o
  refine i0 ((V.valuation.map_sum_eq_of_lt m fun j w => (l j (Finset.mem_sdiff.1 w).1).lt_of_ne ?_).symm.trans (by rw [q, map_zero]))
  obtain ⟨w, x⟩ := Finset.mem_sdiff.1 w
  rw [f i m, f j w]
  exact (Ne.lt_or_gt (Finset.notMem_singleton.1 x)).elim (o j w i m) fun g => (o i m j w g).symm
theorem exists_valuation_eq_one_mul_mem_places (h : IsPlaceTrivialOnConstants k V) (e : mxE V s c) (m : y ∈ V) (n : ∃ i, ¬ (P.coeff i).IsRoot c) (q : ∑ i ∈ P.support, aeval s (P.coeff i) * y ^ i = 0) :
    ∃ u, V.valuation u = 1 ∧ ∀ U, IsPlaceTrivialOnConstants k U → s ∈ U → u ∈ U ∧ u * y ∈ U := by
  classical
  obtain rfl | y0 := eq_or_ne y 0
  · exact ⟨1, map_one _, fun U _ _ => ⟨one_mem _, by simp⟩⟩
  obtain ⟨j, w, l⟩ := (P.support.filter fun i => ¬ (P.coeff i).IsRoot c).exists_max_image id (n.imp fun i o => Finset.mem_filter.2 ⟨mem_support_iff.2 fun z => o (by simp [z]), o⟩)
  obtain ⟨w, r⟩ := Finset.mem_filter.1 w
  have f := fun i m => FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ V s c (place_algebraMap_mem h) e (P.coeff i) (mem_support_iff.1 m)
  have f1 : V.valuation (aeval s (P.coeff j) * y ^ (j - j)) = 1 := by simp [f j w, rootMultiplicity_eq_zero r]
  refine ⟨∑ i ∈ P.support.filter (j ≤ ·), aeval s (P.coeff i) * y ^ (i - j), (V.valuation.map_sum_eq_of_lt (Finset.mem_filter.2 ⟨w, le_rfl⟩) fun i o => ?_).trans f1, fun U g t => ?_⟩
  · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton] at o
    rw [f1, map_mul, f i o.1.1]
    exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (pow_mem m _))).trans_lt (pow_lt_one₀ zero_le e ((rootMultiplicity_pos (mem_support_iff.1 o.1.1)).2
      (not_not.1 fun x => o.2 (le_antisymm (l i (Finset.mem_filter.2 ⟨o.1.1, x⟩)) o.1.2))).ne')
  obtain o | o := U.mem_or_inv_mem y
  · have := U.toSubring.sum_mem (t := P.support.filter (j ≤ ·)) fun i _ => mul_mem (place_aeval_mem g t (P.coeff i)) (pow_mem o (i - j))
    exact ⟨this, mul_mem this o⟩
  have k : (∑ i ∈ P.support.filter (j ≤ ·), aeval s (P.coeff i) * y ^ (i - j)) * y = -∑ i ∈ P.support.filter (¬ j ≤ ·), aeval s (P.coeff i) * y⁻¹ ^ (j - i - 1) := by
    refine mul_right_cancel₀ (pow_ne_zero j y0) (eq_neg_of_add_eq_zero_left (?_ : _ + (∑ i ∈ P.support.filter (¬ j ≤ ·), aeval s (P.coeff i) * y⁻¹ ^ (j - i - 1)) * y ^ j = 0) |>.trans (neg_mul _ _).symm)
    rw [← zero_mul y, ← q, ← Finset.sum_filter_add_sum_filter_not P.support (j ≤ ·), add_mul, mul_right_comm]
    simp only [Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun i x => ?_
    · rw [mul_assoc (aeval s _), pow_sub_mul_pow y (Finset.mem_filter.1 x).2]
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 (Finset.mem_filter.1 x).2)
      rw [show i + a + 1 - i - 1 = a by omega, inv_pow]
      field
  have := neg_mem (U.toSubring.sum_mem (t := P.support.filter (¬ j ≤ ·)) fun i _ => mul_mem (place_aeval_mem g t (P.coeff i)) (pow_mem o (j - i - 1)))
  rw [← k] at this
  exact ⟨by simpa [y0] using mul_mem this o, this⟩
theorem derivation_pow_mul_pow_mul (D : Derivation k F F) (t w : F) (a b : ℕ) : D (t ^ a * w ^ b) * (t * w) = t ^ a * w ^ b * (a * D t * w + b * t * D w) := by
  rw [D.leibniz, D.leibniz_pow, D.leibniz_pow]
  cases a <;> cases b <;> simp [pow_succ] <;> ring
theorem valuation_le_of_derivation_stable_place [CharZero k] (h : IsPlaceTrivialOnConstants k V) {D : Derivation k F F} {t w : F} (d0 : D t ≠ 0) (d : ∀ a ∈ V, D a / D t ∈ V) (e : V.valuation t < 1) (l : V.valuation w < 1) (w0 : w ≠ 0) {a b i j : ℕ} (n : i < j)
    (q : V.valuation t ^ a * V.valuation w ^ i = V.valuation t ^ b * V.valuation w ^ j) : V.valuation w ≤ V.valuation t := by
  have t0 : t ≠ 0 := by rintro rfl; simp at d0
  have le := fun {a} (m : a ∈ V) => (V.valuation_le_one_iff a).2 m
  have ab : (a : k) - b ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne fun o => (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 (by simpa)) l n).ne' (mul_left_cancel₀ (by simp [t0]) (o ▸ q)))
  obtain ⟨ε, hε⟩ : ∃ ε, t ^ a * w ^ i = ε * (t ^ b * w ^ j) := ⟨_, (div_mul_cancel₀ _ (by simp [t0, w0])).symm⟩
  have e1 : V.valuation ε = 1 := by
    have := congrArg V.valuation hε
    simp only [map_mul, map_pow, q] at this
    exact (mul_eq_right₀ (by simp [t0, w0])).1 this.symm
  have e0 : ε ≠ 0 := by rintro rfl; simp at e1
  have k1 := derivation_pow_mul_pow_mul D t w a i
  rw [hε, D.leibniz, smul_eq_mul, smul_eq_mul, add_mul, mul_assoc ε, derivation_pow_mul_pow_mul] at k1
  have B0 : t ^ b * w ^ j ≠ 0 := by simp [t0, w0]
  generalize t ^ b * w ^ j = B at k1 B0
  have k2 : w * (algebraMap k F (a - b) + -(t * (D ε / D t / ε))) = t * ((j - i) * (D w / D t)) := by
    rw [map_sub, map_natCast, map_natCast]
    refine mul_left_cancel₀ B0 ?_
    field_simp
    refine mul_left_cancel₀ B0 ?_
    linear_combination -k1
  have o := FinitelyGeneratedFields.valuation_eq_one_of_mem_of_inv_mem₉ V ((_root_.map_ne_zero (algebraMap k F)).2 ab) (place_algebraMap_mem h _) (by rw [← map_inv₀]; exact place_algebraMap_mem h _)
  have := congrArg V.valuation k2
  rw [map_mul, V.valuation.map_add_eq_of_lt_left (by
    rw [o, Valuation.map_neg, map_mul, map_div₀, e1, div_one]
    exact (mul_le_of_le_one_right' (le (d ε ((V.valuation_le_one_iff _).1 e1.le)))).trans_lt e), o, mul_one, map_mul] at this
  exact this.trans_le (mul_le_of_le_one_right' (le (mul_mem (sub_mem (_root_.natCast_mem V j) (_root_.natCast_mem V i)) (d w ((V.valuation_le_one_iff _).1 l.le)))))
theorem exists_valuation_eq_zpow_of_pow_mul_pow_eq {t : F} (t0 : t ≠ 0) (y0 : y ≠ 0) (e : V.valuation t < 1) (u : ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation t) {a b i j : ℕ} (n : i < j)
    (q : V.valuation t ^ a * V.valuation y ^ i = V.valuation t ^ b * V.valuation y ^ j) : ∃ n : ℤ, V.valuation y = V.valuation t ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt n
  have T0 := (_root_.map_ne_zero V.valuation).2 t0
  have Y0 := (_root_.map_ne_zero V.valuation).2 y0
  have m0 : (0 : ℤ) < (m + 1 : ℕ) := by omega
  have k : V.valuation (y / t ^ ((a - b : ℤ) / (m + 1 : ℕ))) ^ (m + 1) = V.valuation t ^ ((a - b : ℤ) % (m + 1 : ℕ)) := by
    rw [map_div₀, map_zpow₀, div_pow, ← zpow_natCast (_ ^ _), ← zpow_mul, Int.emod_def, zpow_sub₀ T0, zpow_sub₀ T0, mul_comm ((m + 1 : ℕ) : ℤ), zpow_natCast, zpow_natCast]
    congr 1
    rw [eq_div_iff (pow_ne_zero _ T0)]
    exact mul_right_cancel₀ (pow_ne_zero i Y0) (by rw [q, add_assoc, pow_add _ i, mul_comm (_ ^ (m + 1)), mul_right_comm, mul_assoc])
  have k1 := (pow_le_one_iff m.succ_ne_zero).1 (k.trans_le ((zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.2 T0) e).2 (Int.emod_nonneg _ m0.ne')))
  refine ⟨_, (div_eq_one_iff_eq (zpow_ne_zero _ T0)).1 (by
    rw [← map_zpow₀, ← map_div₀]
    exact k1.eq_of_not_lt fun l => (zpow_lt_zpow_right_of_lt_one₀ (zero_lt_iff.2 T0) e (Int.emod_lt_of_pos (a - b) m0)).not_ge (by rw [← k, zpow_natCast]; exact pow_le_pow_left' (u _ l) _))⟩
end
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ)
theorem padicTower_mem_fixedField_iff (V : Subgroup Y.Q) (z : T.KK) : z ∈ fx (Qb p) T.af V ↔ ∀ d ∈ V, T.af d z = z := by
  let L : IntermediateField (Qb p) T.KK :=
    { carrier := {z | ∀ d ∈ V, T.af d z = z}
      mul_mem' := fun ha hb d hd => by rw [map_mul, ha d hd, hb d hd]
      add_mem' := fun ha hb d hd => by rw [map_add, ha d hd, hb d hd]
      algebraMap_mem' := fun c d _ => T.lin.1 d c
      inv_mem' := fun a ha d hd => by rw [map_inv₀, ha d hd] }
  rw [show fx (Qb p) T.af V = L from adjoin_self _ L]
  rfl
theorem mem_fixedField_top_iff (z : T.KK) : z ∈ fx (Qb p) T.af ⊤ ↔ ∀ d, T.af d z = z := (padicTower_mem_fixedField_iff T ⊤ z).trans ⟨fun h d => h d trivial, fun h d _ => h d⟩
theorem padicTower_action_smul (d) (c : Qb p) (z : T.KK) : T.af d (c • z) = c • T.af d z := by rw [Algebra.smul_def, map_mul, T.lin.1, Algebra.smul_def]
theorem exists_action_conj_of_agree_on_fixedField (R R' : ValuationSubring T.KK) (h : ∀ z ∈ fx (Qb p) T.af ⊤, z ∈ R ↔ z ∈ R') : ∃ d, ∀ z, T.af d z ∈ R' ↔ z ∈ R := by
  have : IsGalois (fx (Qb p) T.af ⊤) T.KK := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser T.lin.2 fun z hz => ⟨⟨z, (mem_fixedField_top_iff T z).2 hz⟩, rfl⟩
  obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := fx (Qb p) T.af ⊤) R R' (SetLike.ext fun z : fx (Qb p) T.af ⊤ => h z z.2)
  obtain ⟨d, -, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ γ.toRingEquiv fun z hz => γ.commutes ⟨z, (padicTower_mem_fixedField_iff T _ z).2 hz⟩
  exact ⟨d, fun z => by rw [e]; exact hγ z⟩
structure d8H (P : ValuationSubring T.KK → Prop) (t : T.KK) : Prop where
  na : IsNonarchimedean v
  vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  pl : ∀ {V}, P V → IsPlaceTrivialOnConstants (Qb p) V
  res : ∀ {V a}, P V → a ∈ V → ∃ c : Qb p, mxE V a c
  tM : ∀ d, T.af d t = t
  t1 : ∀ c : Qb p, ‖c‖ < 1 → v (t - algebraMap _ _ c) = 1
  t2 : ∀ {V}, P V → ∃ c : Qb p, ‖c‖ < 1 ∧ mxE V t c
  cj : ∀ {V V'} {c : Qb p}, P V → P V' → mxE V t c → mxE V' t c → ∃ d, ∀ z, T.af d z ∈ V ↔ z ∈ V'
  mv : ∀ {V}, P V → ∀ d, ∃ V', P V' ∧ ∀ z, T.af d z ∈ V ↔ z ∈ V'
  ur : ∀ {V} {c : Qb p}, P V → mxE V t c → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation (t - algebraMap _ _ c)
  dv : ∀ {V y} {c : Qb p}, P V → mxE V t c → y ≠ 0 → ∃ n : ℤ, V.valuation y = V.valuation (t - algebraMap _ _ c) ^ n
  fn : ∀ {y}, y ≠ 0 → {c : Qb p | ∃ V, P V ∧ mxE V t c ∧ V.valuation y ≠ 1}.Finite
  bd : ∀ {V a} {c : Qb p}, P V → a ∈ regularAtPlacesSubring P → mxE V a c → ‖c‖ ≤ v a
  ne : ∃ V, P V
theorem d8_set (pt : LocalDiscPointsLemma) : AW fun p _ _ T v D _ _ => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → D s ≠ 0 → d8H T v (PlaceLiesInLocalDisc p W) s := by
  intro p _ Y T v D x₀ ζ O na vc sm dx vi iv z W s co s0
  obtain ⟨p1, -, p3, p4⟩ := pt p Y T v D x₀ ζ O na vc sm dx vi iv z W s co
  obtain ⟨-, un, hA, -, fr, ms, φ, φs, h1, h2, h3⟩ := co.1
  obtain ⟨x, -, al⟩ := T.alg
  have ht : Transcendental (Qb p) s := fun h => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ s (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    simp at s0
  choose P P1 P2 using exists_polynomial_relation_no_common_root x ht
  have P3 : ∀ y, (P y).support.Nonempty := fun y => (P1 y 0).imp fun i o => mem_support_iff.2 fun z => o (by simp [z])
  have aV : ∀ {V a}, PlaceLiesInLocalDisc p W V → a ∈ W.A → a ∈ V := fun sz m => (sz.2 _ m).elim fun _ e => mem_place_of_valuation_sub_lt_one₃ sz.1 e.1
  have vt : v s = 1 := le_antisymm ((hA s).1 ms).2.1 (by simpa [φs] using (h1 ⟨s, ms⟩).2.1.2 ⟨1, rfl⟩)
  have t1 : ∀ c : Qb p, ‖c‖ < 1 → v (s - algebraMap _ _ c) = 1 := fun c l => (abv_eq_of_abv_sub_lt₂ na (by simpa [vt, vc] using l)).trans vt
  have t2 : ∀ {V}, PlaceLiesInLocalDisc p W V → ∃ c : Qb p, ‖c‖ < 1 ∧ mxE V s c := fun sz => (sz.2 _ ms).imp fun _ e => ⟨e.2 un.2.1, e.1⟩
  have t0 : ∀ {V} {c : Qb p}, PlaceLiesInLocalDisc p W V → mxE V s c → s - algebraMap _ _ c ≠ 0 := fun _ _ o => ht (sub_eq_zero.1 o ▸ isAlgebraic_algebraMap _)
  have ur : ∀ {V} {c : Qb p}, PlaceLiesInLocalDisc p W V → mxE V s c → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation (s - algebraMap _ _ c) := fun {V c} sz e w l => by
    obtain rfl | w0 := eq_or_ne w 0
    · simp
    obtain ⟨i, -, j, -, n, q⟩ := valuation_terms_eq_of_polynomial_relation sz.1 e (t0 sz e) w0 (P3 w) (P2 w)
    refine valuation_le_of_derivation_stable_place (D := D) sz.1 (by simpa using s0) (fun a m => ?_) e l w0 n q
    obtain ⟨u, u1, u2⟩ := exists_valuation_eq_one_mul_mem_places sz.1 e m (P1 a c) (P2 a)
    have u0 : u ≠ 0 := by rintro rfl; simp at u1
    have := mul_mem (sub_mem ((p3 _).1 (p1 _ ((p3 _).2 fun U g => (u2 U g.1 (aV g ms)).2)) V sz) (mul_mem m ((p3 _).1 (p1 _ ((p3 _).2 fun U g => (u2 U g.1 (aV g ms)).1)) V sz)))
      ((V.valuation_le_one_iff u⁻¹).1 (by simp [u1]))
    convert this using 1
    simp only [map_sub, D.map_algebraMap, sub_zero, D.leibniz, smul_eq_mul]
    field
  have dv : ∀ {V y} {c : Qb p}, PlaceLiesInLocalDisc p W V → mxE V s c → y ≠ 0 → ∃ n : ℤ, V.valuation y = V.valuation (s - algebraMap _ _ c) ^ n := fun {V y c} sz e y0 =>
    let ⟨_, _, _, _, n, q⟩ := valuation_terms_eq_of_polynomial_relation sz.1 e (t0 sz e) y0 (P3 y) (P2 y); exists_valuation_eq_zpow_of_pow_mul_pow_eq (t0 sz e) y0 e (ur sz e) n q
  have pn : ∀ {V}, PlaceLiesInLocalDisc p W V → IsLocalDiscPoint T W fun a => SurfaceActionLimitTower.A.vl (algebraMap _ ℂ_[p]) a V := fun {V} sz => ⟨fun c => placeValue_algebraMap₄ _ sz.1 c,
    fun a m b n => ⟨placeValue_add₃ _ x sz.1 ((p3 a).1 m V sz) ((p3 b).1 n V sz), placeValue_mul₅ _ x sz.1 ((p3 a).1 m V sz) ((p3 b).1 n V sz)⟩, fun a m l => by
      obtain ⟨c, e, k⟩ := sz.2 a m
      exact ((congrArg _ (placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e)).trans (PadicComplex.norm_extends p c)).trans_lt (k l)⟩
  have mv : ∀ {V}, PlaceLiesInLocalDisc p W V → ∀ d, ∃ V', PlaceLiesInLocalDisc p W V' ∧ ∀ z, T.af d z ∈ V ↔ z ∈ V' := fun {V} sz d => by
    refine ⟨V.comap (T.af d : T.KK →+* T.KK), ⟨place_of_ne_top_of_isAlgClosed (fun o => sz.1.1 (top_unique fun a _ => by simpa using o.ge (show (T.af d).symm a ∈ _ from trivial))) fun c => ?_, fun a m => (sz.2 a m).imp fun c e => ⟨?_, e.2⟩⟩, fun _ => .rfl⟩
    · exact show T.af d _ ∈ V from (T.lin.1 d c).symm ▸ place_algebraMap_mem sz.1 c
    · refine (valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d : T.KK →+* T.KK)) (V := V) (fun _ => .rfl) _).1 ?_
      rw [RingHom.coe_coe, (mem_fixedField_top_iff T _).1 (sub_mem ((hA _).1 m).1 (IntermediateField.algebraMap_mem _ c))]; exact e.1
  refine ⟨na, vc, fun h => h.1, fun h m => place_exists_residue x h.1 m, (mem_fixedField_top_iff T _).1 un.1, t1, t2, fun {V V' c} sz sz' e e' => ?_, mv, ur, dv, fun {y} y0 => ?_, fun {V a c} sz m e => ?_, (h2 0 (by simp)).imp fun _ h => h.1⟩
  · have u0 := t0 sz e
    have k : ∀ n : ℕ, ∀ b ∈ W.A, V.valuation b = V.valuation (s - algebraMap _ _ c) ^ n → V'.valuation b = V'.valuation (s - algebraMap _ _ c) ^ n := fun n => by
      induction n with
      | zero =>
        intro b m o
        obtain ⟨β, -, b1, b2⟩ := (h3 V c sz e).2 ⟨b, m⟩
        have b3 : mxE V' b β := by
          rw [mxE, ← div_mul_cancel₀ (b - _) u0, map_mul]
          exact (mul_le_of_le_one_left' ((V'.valuation_le_one_iff _).2 (aV sz' b2))).trans_lt e'
        refine ((V'.valuation_le_one_iff _).2 (aV sz' m)).eq_of_not_lt fun l => ?_
        obtain rfl := place_residue_unique sz'.1 (c := 0) (by simpa using l) b3
        simp [o] at b1
      | succ n i =>
        intro b m o
        obtain ⟨β, -, b1, b2⟩ := (h3 V c sz e).2 ⟨b, m⟩
        obtain rfl := place_residue_unique sz.1 (c := 0) (by simpa [o] using pow_lt_one₀ zero_le e n.succ_ne_zero) b1
        rw [map_zero, sub_zero] at b2
        rw [pow_succ, ← i _ b2 (by rw [map_div₀, o, pow_succ, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 u0)]), ← map_mul, div_mul_cancel₀ _ u0]
    have k' : ∀ b ∈ W.A, b ≠ 0 → ∃ n : ℕ, V.valuation b = V.valuation (s - algebraMap _ _ c) ^ n ∧ V'.valuation b = V'.valuation (s - algebraMap _ _ c) ^ n := fun b m b0 => by
      obtain ⟨n, h⟩ := dv sz e b0
      lift n to ℕ using (zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 u0)) e).1 (h ▸ (V.valuation_le_one_iff _).2 (aV sz m))
      rw [zpow_natCast] at h
      exact ⟨n, h, k n b m h⟩
    refine exists_action_conj_of_agree_on_fixedField T V' V fun a m => ?_
    obtain rfl | a0 := eq_or_ne a 0
    · simp
    obtain ⟨b, b1, b0, b2⟩ := (fr a m).1
    obtain ⟨i, i1, i2⟩ := k' _ b1 b0
    obtain ⟨j, j1, j2⟩ := k' _ (mul_comm a b ▸ b2) (mul_ne_zero b0 a0)
    have q : ∀ U : ValuationSubring T.KK, 0 < U.valuation (s - algebraMap _ _ c) := fun U => zero_lt_iff.2 ((_root_.map_ne_zero _).2 u0)
    rw [← mul_div_cancel_left₀ a b0, ← V.valuation_le_one_iff, ← V'.valuation_le_one_iff, map_div₀, map_div₀, i1, i2, j1, j2, div_le_one₀ (pow_pos (q _) _), div_le_one₀ (pow_pos (q _) _),
      pow_le_pow_iff_right_of_lt_one₀ (q _) e, pow_le_pow_iff_right_of_lt_one₀ (q _) e']
  · refine ((P y).support.finite_toSet.biUnion fun i m => finite_setOfPred_isRoot (mem_support_iff.1 m)).subset fun c ⟨V, sz, e, n⟩ => by_contra fun o => n ?_
    obtain ⟨i, a, j, b, l, q⟩ := valuation_terms_eq_of_polynomial_relation sz.1 e (t0 sz e) y0 (P3 y) (P2 y)
    rw [rootMultiplicity_eq_zero fun r => o (Set.mem_biUnion a r), rootMultiplicity_eq_zero fun r => o (Set.mem_biUnion b r), pow_zero, one_mul, one_mul] at q
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l
    rw [add_assoc, pow_add, eq_comm, mul_eq_left₀ (by simp [y0])] at q
    exact (pow_eq_one_iff_left m.succ_ne_zero).1 q
  · have := (p4 _ (pn sz)).1 a ((p3 a).2 m)
    rwa [placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e, ← PadicComplex.coe_eq, PadicComplex.norm_extends] at this
end ProPGrothendieck.CurveTowers.T.L

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

theorem rr0_int {E : Type} [Field E] (A : Subring E) {q : E[X]} (hq : q.Monic) (h : ∀ i, q.coeff i ∈ A) {y : E} (hy : q.eval y = 0) : IsIntegral A y := by
  have l : q ∈ lifts (algebraMap A E) := (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, h i⟩, rfl⟩
  obtain ⟨u, e, -, m⟩ := lifts_and_natDegree_eq_and_monic l hq
  exact ⟨u, m, by rw [← eval_map, e, hy]⟩

theorem rr0_val {E : Type} [Field E] (A : Subring E) (V : ValuationSubring E) (h : A ≤ V.toSubring) {y : E} (hy : IsIntegral A y) : y ∈ V := by
  obtain ⟨q, m, e⟩ := hy
  have i : IsIntegral V y := rr0_int V.toSubring (m.map (algebraMap A E)) (fun i => by rw [coeff_map]; exact h (q.coeff i).2) (by rw [eval_map, e])
  obtain ⟨z, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := E)).1 i
  exact z.2

theorem rr0_unit {E : Type} [Field E] {V : ValuationSubring E} {x : E} (h : x ≠ 0) (a : x ∈ V) (b : x⁻¹ ∈ V) : V.valuation x = 1 := by
  rw [← V.valuation_le_one_iff] at a b
  rw [map_inv₀, inv_le_one₀ (by simpa [pos_iff_ne_zero] using h)] at b
  exact le_antisymm a b

theorem rr0_coeff {E : Type} [Field E] [IsAlgClosed E] (A : Subring E) {q : E[X]} (hq : q.Monic) (h : ∀ z ∈ q.roots, z ∈ A) (i : ℕ) : q.coeff i ∈ A := by
  have l : q ∈ lifts (algebraMap A E) := by
    rw [(IsAlgClosed.splits q).eq_prod_roots_of_monic hq]
    refine Subsemiring.multiset_prod_mem _ _ fun u hu => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hu
    exact (mem_lifts _).2 ⟨Polynomial.X - C ⟨z, h z hz⟩, by rw [Polynomial.map_sub, map_X, map_C]; rfl⟩
  obtain ⟨z, e⟩ := (lifts_iff_coeff_lifts _).1 l i
  rw [← e]; exact z.2

variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}

def rr0_B (c : AnnulusChart X) : Subring X.Ω where
  carrier := {f | c.Bd f 1}
  mul_mem' a b := by simpa using chart_Bd_mul a b
  one_mem' := chart_Bd_one
  add_mem' a b := chart_Bd_add a b
  zero_mem' := chart_Bd_zero zero_le_one
  neg_mem' a := chart_Bd_neg a

def rr0_V {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) : X.ValuationRings where
  carrier := {f | f ∈ V ∧ ‖X.ev V f‖ ≤ 1}
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [place_ev_mul v a.1 b.1, norm_mul]; exact mul_le_one₀ a.2 (norm_nonneg _) b.2⟩
  one_mem' := ⟨one_mem _, by rw [placeValue_one v, norm_one]⟩
  add_mem' a b := ⟨add_mem a.1 b.1, by rw [place_ev_add v a.1 b.1]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2 b.2)⟩
  zero_mem' := ⟨zero_mem _, by rw [place_ev_zero v, norm_zero]; exact zero_le_one⟩
  neg_mem' a := ⟨neg_mem a.1, by rw [place_ev_neg v a.1, norm_neg]; exact a.2⟩
  mem_or_inv_mem' f := by
    by_cases h : f ∈ V
    · rcases le_or_gt ‖X.ev V f‖ 1 with k | k
      · exact Or.inl ⟨h, k⟩
      · have := inv_mem_and_ev_inv v h (by intro e; rw [e, norm_zero] at k; linarith)
        exact Or.inr ⟨this.1, by rw [this.2, norm_inv]; exact inv_le_one_of_one_le₀ k.le⟩
    · have := inv_mem_and_ev_inv_eq_zero_of_notMem v h
      exact Or.inr ⟨this.1, by rw [this.2, norm_zero]; exact zero_le_one⟩

theorem rr0_bd {c : AnnulusChart X} {A : Subring X.Ω} (h : A ≤ rr0_B c) {y : X.Ω} (hy : IsIntegral A y) : c.Bd y 1 :=
  fun V hV => rr0_val A (rr0_V hV.1) (fun _ a => h a V hV) hy

theorem rr0_min (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) {S : Set X.Ω} (hS : t ∈ S) (y : X.Ω) :
    ∃ q : X.Ω[X], q.Monic ∧ y ∈ q.roots ∧ (∀ i, q.coeff i ∈ adjoin ℚ_[p] S) ∧ ∀ z ∈ q.roots, ∃ s ∈ X.PointwiseFixingSubgroup S, s y = z := by
  have m : t ∈ adjoin ℚ_[p] S := subset_adjoin _ _ hS
  have := isAlgebraic_intermediateField_of_mem ev hp ht m
  have i : IsIntegral (adjoin ℚ_[p] S) y := Algebra.IsIntegral.isIntegral y
  have k := (minpoly.monic i).map (algebraMap _ X.Ω)
  refine ⟨_, k, ?_, fun i => ?_, fun z hz => ?_⟩
  · rw [mem_roots k.ne_zero, IsRoot, eval_map_algebraMap]; exact minpoly.aeval _ _
  · rw [coeff_map]; exact Subtype.property _
  · rw [mem_roots k.ne_zero, IsRoot, eval_map_algebraMap] at hz
    rw [← Fx_adjoin_eq]; exact exists_mem_Fx_apply_eq_of_aeval_minpoly ev hp ht m hz

theorem rr0_max (a b : Qb p) : ∃ d : Qb p, ‖d‖₊ = max ‖a‖₊ ‖b‖₊ := by
  rcases le_total ‖a‖₊ ‖b‖₊ with h | h
  · exact ⟨b, (max_eq_right h).symm⟩
  · exact ⟨a, (max_eq_left h).symm⟩

def rr0_E (t : X.Ω) (w : Valuation X.Ω NNReal) : Prop := (∀ a, w (X.c a) = ‖a‖₊) ∧ ∀ a, w (t - X.c a) = max 1 ‖a‖₊

theorem rr0_gauss {c : AnnulusChart X} {t : X.Ω} (ht : c.Bd t 1) (P : (Qb p)[X]) : ∃ b : Qb p, c.Bd (aeval t P) ‖b‖ ∧ ∀ w, rr0_E t w → w (aeval t P) = ‖b‖₊ := by
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  generalize P.roots = s
  induction s using Multiset.induction_on with
  | empty => exact ⟨P.leadingCoeff, by simpa [← c_eq_algebraMap₂] using chart_Bd_c_norm (c := c) P.leadingCoeff, fun w h => by simpa [← c_eq_algebraMap₂] using h.1 P.leadingCoeff⟩
  | cons a s ih =>
    obtain ⟨b, h1, h2⟩ := ih
    obtain ⟨d, hd⟩ := rr0_max 1 a
    rw [nnnorm_one] at hd
    have hd' : ‖d‖ = max 1 ‖a‖ := by simpa using congrArg NNReal.toReal hd
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, map_mul, map_sub, aeval_X, aeval_C, ← c_eq_algebraMap₂]
    refine ⟨d * b, ?_, fun w h => by rw [map_mul, h.2, h2 w h, nnnorm_mul, hd]⟩
    rw [norm_mul]
    exact chart_Bd_mul (chart_Bd_sub (chart_Bd_mono ht (hd' ▸ le_max_left _ _)) (chart_Bd_mono (chart_Bd_c_norm a) (hd' ▸ le_max_right _ _))) h1

theorem rr0_sc {c : AnnulusChart X} {f : X.Ω} {a b : Qb p} (h : c.Bd f ‖a‖) (k : ‖a‖ ≤ ‖b‖) : c.Bd (X.c b⁻¹ * f) 1 :=
  chart_Bd_mono (chart_Bd_mul (chart_Bd_c_norm _) h) (by rw [norm_inv, ← div_eq_inv_mul]; exact div_le_one_of_le₀ k (norm_nonneg _))

theorem rr0_end {c : AnnulusChart X} {t f : X.Ω} (ht : c.Bd t 1) {w : Valuation X.Ω NNReal} (hw : rr0_E t w) (hf : f ∈ (Qb p)⟮t⟯) (k : w f ≤ 1) :
    ∃ r, c.Bd r 1 ∧ c.Bd (r * f) 1 ∧ ∀ s : X.Au, s t = t → w (s r) = 1 := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hf
  by_cases z : aeval t Q = 0
  · exact ⟨1, chart_Bd_one, by rw [z, div_zero, mul_zero]; exact chart_Bd_zero zero_le_one, fun s _ => by simp⟩
  obtain ⟨a, a1, a2⟩ := rr0_gauss ht P
  obtain ⟨b, b1, b2⟩ := rr0_gauss ht Q
  have b0 : ‖b‖₊ ≠ 0 := by rw [← b2 w hw]; simpa using z
  rw [map_div₀, a2 w hw, b2 w hw, div_le_one₀ (pos_iff_ne_zero.2 b0)] at k
  refine ⟨X.c b⁻¹ * aeval t Q, rr0_sc b1 le_rfl, ?_, fun s hs => ?_⟩
  · rw [mul_assoc, mul_div_cancel₀ _ z]; exact rr0_sc a1 k
  · have n : ∀ a : Qb p, ‖X.res s a‖₊ = ‖a‖₊ := fun a => NNReal.eq (norm_padicAbsGaloisGroup_apply _ a)
    have e : rr0_E t (w.comap (s : X.Ω →+* X.Ω)) := ⟨fun a => by
        change w (s _) = _
        rw [← c_res_eq_apply_c, hw.1, n], fun a => by
        change w (s _) = _
        rw [map_sub, hs, ← c_res_eq_apply_c, hw.2, n]⟩
    change (w.comap (s : X.Ω →+* X.Ω)) _ = 1
    rw [map_mul, e.1, b2 _ e, nnnorm_inv, inv_mul_cancel₀ b0]

theorem rr0_fin {c : AnnulusChart X} {f : X.Ω} (hf : f ∈ (Qb p)⟮c.τ 0⟯) : ∃ r, c.Bd r 1 ∧ c.Bd (r * f) 1 ∧ r ≠ 0 ∧ ∀ V ∈ c.Y, f ∈ V → r⁻¹ ∈ V := by
  obtain ⟨P, Q, m, k, rfl⟩ := exists_monic_coprime_aeval_div c.tr hf
  have z := aeval_ne_zero_of_transcendental c.tr m.ne_zero
  obtain ⟨a, a1, -⟩ := rr0_gauss (c := c) chart_Bd_tau_zero_one P
  obtain ⟨b, b1, -⟩ := rr0_gauss (c := c) chart_Bd_tau_zero_one Q
  obtain ⟨d, hd⟩ := rr0_max a b
  obtain ⟨e, he⟩ := rr0_max 1 d
  have e0 : e ≠ 0 := by
    rintro rfl
    have := le_max_left ‖(1 : Qb p)‖₊ ‖d‖₊
    rw [← he] at this; simp at this
  have l : ‖d‖₊ ≤ ‖e‖₊ := he ▸ le_max_right _ _
  have la : ‖a‖₊ ≤ ‖e‖₊ := le_trans (hd ▸ le_max_left _ _) l
  have lb : ‖b‖₊ ≤ ‖e‖₊ := le_trans (hd ▸ le_max_right _ _) l
  refine ⟨X.c e⁻¹ * aeval (c.τ 0) Q, rr0_sc b1 lb, ?_, mul_ne_zero (by simpa using e0) z, fun V hV h => ?_⟩
  · rw [mul_assoc, mul_div_cancel₀ _ z]; exact rr0_sc a1 la
  · have u := aeval_mem_and_ev_aeval hV.1 hV.2.1 Q
    rw [mul_inv, ← map_inv₀]
    exact mul_mem (c_mem_valuationSubring hV.1 _) (inv_mem_and_ev_inv hV.1 u.1 (u.2 ▸ denom_eval_ne_zero_of_mem_place c.tr hV.1 hV.2.1 m.ne_zero k h)).1

theorem rr0_sub {c : AnnulusChart X} {t f : X.Ω} (ht : c.τ 0 ∈ (Qb p)⟮t⟯) (hf : f ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯) : f ∈ (Qb p)⟮t⟯ := by
  have : ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ ≤ (Qb p)⟮t⟯.restrictScalars ℚ_[p] := by
    rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact IntermediateField.algebraMap_mem (Qb p)⟮t⟯ _
    · exact ht
  exact this hf

theorem rr0_par {c : AnnulusChart X} {w : Valuation X.Ω NNReal} (hw : c.LiesOverEnd w) : ∃ t, c.Bd t 1 ∧ rr0_E t w ∧ c.τ 0 ∈ (Qb p)⟮t⟯ ∧ ∀ s ∈ X.PointwiseFixingSubgroup {X.c (X.ζ c.a), c.τ 0}, s t = t := by
  obtain ⟨h, b, b0, rfl | rfl, k⟩ := hw
  · exact ⟨c.τ 0, chart_Bd_tau_zero_one, ⟨h, fun a => by rw [k, nnnorm_one]⟩, mem_adjoin_simple_self _ _, fun s hs => mem_Fx_iff_forall_apply_eq.1 hs _ (by simp)⟩
  have n : 0 < ‖c.ϖ‖ := norm_pos_iff.2 b0
  have n' : ‖c.ϖ‖₊ ≠ 0 := by simpa using b0
  have T0 := tower_tau_ne_zero c 0
  have c0 : X.c c.ϖ ≠ 0 := by simpa using b0
  have wT : w (c.τ 0) = ‖c.ϖ‖₊ := by simpa using k 0
  refine ⟨X.c c.ϖ / c.τ 0, fun V hV => ?_, ⟨h, fun a => ?_⟩, ?_, fun s hs => ?_⟩
  · have l : ‖c.ϖ‖ ≤ ‖X.ev V (c.τ 0)‖ := hV.2.2.1
    have := div_mem_and_ev_div hV.1 (c_mem_valuationSubring hV.1 c.ϖ) hV.2.1 (norm_pos_iff.1 (n.trans_le l))
    exact ⟨this.1, by rw [this.2, placeValue_const hV.1, norm_div]; exact div_le_one_of_le₀ l (norm_nonneg _)⟩
  · by_cases a0 : a = 0
    · simp [a0, h, wT, n']
    have a1 : X.c a ≠ 0 := by simpa using a0
    have a2 : ‖a‖₊ ≠ 0 := by simpa using a0
    have e : X.c c.ϖ / c.τ 0 - X.c a = -(X.c a / c.τ 0 * (c.τ 0 - X.c (c.ϖ / a))) := by
      rw [map_div₀]; field_simp; ring
    rw [e, Valuation.map_neg, map_mul, map_div₀, k, h, wT, nnnorm_div, mul_max_of_nonneg _ _ zero_le, max_comm]
    congr 1 <;> field_simp
  · have e : c.τ 0 = X.c c.ϖ / (X.c c.ϖ / c.τ 0) := by field_simp
    have m : X.c c.ϖ / (X.c c.ϖ / c.τ 0) ∈ (Qb p)⟮X.c c.ϖ / c.τ 0⟯ := div_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _)
    rwa [← e] at m
  · rw [map_div₀, mem_Fx_iff_forall_apply_eq.1 hs (c.τ 0) (by simp), c.rad.resolve_left b0, map_sub, map_one, map_sub, map_one, mem_Fx_iff_forall_apply_eq.1 hs (X.c (X.ζ c.a)) (by simp)]

theorem rr0_den {c : AnnulusChart X} {W : X.ValuationRings} (hW : W = ⊤ ∨ W ∈ c.Y ∨ ∃ w, c.LiesOverEnd w ∧ W = w.valuationSubring) {f : X.Ω} (hf : f ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯) (m : f ∈ W) :
    ∃ r, c.Bd r 1 ∧ c.Bd (r * f) 1 ∧ ∀ s ∈ X.PointwiseFixingSubgroup {X.c (X.ζ c.a), c.τ 0}, W.valuation (s r) = 1 := by
  obtain ⟨r, r1, r2, r0, r3⟩ := rr0_fin (rr0_sub (mem_adjoin_simple_self _ _) hf)
  rcases hW with rfl | hW | ⟨w, hw, rfl⟩
  · exact ⟨r, r1, r2, fun s _ => rr0_unit (by simpa using r0) trivial trivial⟩
  · refine ⟨r, r1, r2, fun s hs => ?_⟩
    have g : s ∈ c.G := Fx_le_Fx_of_subset (by simp) hs
    refine rr0_unit (by simpa using r0) (Bd_apply_of_mem_G g r1 W hW).1 ?_
    have := r3 _ (smul_mem_Y_of_mem_G (inv_mem g) hW) (by rw [mem_smul_valuationSubring_iff_inv_apply_mem, inv_inv, apply_eq_self_of_mem_Fx_of_mem_adjoin hs hf]; exact m)
    rwa [mem_smul_valuationSubring_iff_inv_apply_mem, inv_inv, map_inv₀] at this
  · obtain ⟨t, t1, t2, t3, t4⟩ := rr0_par hw
    obtain ⟨u, u1, u2, u3⟩ := rr0_end t1 t2 (rr0_sub t3 hf) m
    exact ⟨u, u1, u2, fun s hs => (w.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one).1 (u3 s (t4 s hs))⟩

theorem rr_of_ev_cy_ku_lp_gm_rra : PlaceValuesAndConjugacy → CyclotomicTowerNorms → KummerTowerGroup → LaurentPolynomialChartBound → MaximumPrinciple₂ → RRa → ChartRingProperties := by
  intro ev _ _ _ _ ra p _ X hp c
  have hR : ∀ f, f ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯.toSubalgebra.toSubring ⊓ rr0_B c ↔ f ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ ∧ c.Bd f 1 := fun f => Iff.rfl
  have mi := rr0_min ev hp c.tr (S := {X.c (X.ζ c.a), c.τ 0}) (by simp)
  have hG : X.PointwiseFixingSubgroup {X.c (X.ζ c.a), c.τ 0} ≤ c.G := Fx_le_Fx_of_subset (by simp)
  refine ⟨_, hR, (ra p X hp c _ hR).1, fun y => ⟨rr0_bd inf_le_right, fun h => ?_⟩, (ra p X hp c _ hR).2, fun W hW y hy => ?_⟩
  · obtain ⟨q, m, q1, q2, q3⟩ := mi y
    refine rr0_int _ m (fun i => (hR _).2 ⟨q2 i, rr0_coeff (rr0_B c) m (fun z hz => ?_) i⟩) (isRoot_of_mem_roots q1)
    obtain ⟨s, hs, rfl⟩ := q3 z hz
    exact Bd_apply_of_mem_G (hG hs) h
  obtain ⟨q, m, q1, q2, q3⟩ := mi y
  have qW : ∀ i, q.coeff i ∈ W := rr0_coeff W.toSubring m fun z hz => by
    obtain ⟨s, hs, rfl⟩ := q3 z hz
    exact hy s hs
  choose r r1 r2 r3 using fun i => rr0_den hW (q2 i) (qW i)
  obtain ⟨u, hu⟩ : ∃ u, u = ∏ i ∈ Finset.range q.natDegree, r i := ⟨_, rfl⟩
  have u1 : u ∈ rr0_B c := hu ▸ prod_mem fun i _ => r1 i
  have u2 : u * y ∈ rr0_B c := by
    refine rr0_bd le_rfl (rr0_int _ ((monic_scaleRoots_iff u).2 m) (fun i => ?_) (by rw [scaleRoots_eval_mul, (isRoot_of_mem_roots q1).eq_zero, mul_zero]))
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i q.natDegree with l | rfl | l
    · obtain ⟨n, e⟩ : ∃ n, q.natDegree - i = n + 1 := ⟨q.natDegree - i - 1, by omega⟩
      have : q.coeff i * u ∈ rr0_B c := by
        rw [hu, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 l), ← mul_assoc, mul_comm _ (r i)]
        exact mul_mem (r2 i) (prod_mem fun i _ => r1 i)
      rw [e, pow_succ', ← mul_assoc]
      exact mul_mem this (pow_mem u1 n)
    · rw [m.coeff_natDegree, one_mul]; exact pow_mem u1 _
    · rw [coeff_eq_zero_of_natDegree_lt l, zero_mul]; exact zero_mem _
  have u3 : ∀ s ∈ X.PointwiseFixingSubgroup {X.c (X.ζ c.a), c.τ 0}, W.valuation (s u) = 1 := fun s hs => by
    rw [hu, map_prod, map_prod]; exact Finset.prod_eq_one fun i _ => r3 i s hs
  obtain ⟨g, n, g1, g2, g3⟩ := mi u
  have gB : ∀ z ∈ g.roots, z ∈ rr0_B c := fun z hz => by
    obtain ⟨s, hs, rfl⟩ := g3 z hz
    exact Bd_apply_of_mem_G (hG hs) u1
  have e := (IsAlgClosed.splits g).coeff_zero_eq_prod_roots_of_monic n
  refine ⟨g.coeff 0, ⟨g2 0, rr0_coeff _ n gB 0⟩, ?_, ?_⟩
  · rw [e, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_multiset_prod]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨s, hs, rfl⟩ := g3 z hz
    exact u3 s hs
  · obtain ⟨o, ho⟩ := Multiset.exists_cons_of_mem g1
    change _ ∈ rr0_B c
    rw [e, ho, Multiset.prod_cons, mul_comm u, mul_assoc, mul_assoc]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (mul_mem (multiset_prod_mem _ fun z hz => gB z (ho ▸ Multiset.mem_cons_of_mem hz)) u2)
end ProPGrothendieck.SenTheoryCharts

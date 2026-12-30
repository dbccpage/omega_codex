import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TameInertia

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField Polynomial ProPGrothendieck.MarkedLine ProPGrothendieck.FinitelyGeneratedFields
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint)
section
variable {F Ω : Type} [Field F] [Field Ω] {V : ValuationSubring Ω}
theorem valuation_map_lt_one_iff₅ {O : ValuationSubring F} (f : F →+* Ω) (h : ∀ c, f c ∈ V ↔ c ∈ O) (c : F) : V.valuation (f c) < 1 ↔ O.valuation c < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, _root_.map_eq_zero, ← map_inv₀, h]
theorem mem_valuationSubring_of_isIntegral₈ {A : Type} [CommRing A] [Algebra A Ω] (h : ∀ c, algebraMap A Ω c ∈ V) {w : Ω} (i : IsIntegral A w) : w ∈ V := by
  obtain ⟨y, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := Ω)).1 (i.map_of_comp_eq ((algebraMap A Ω).codRestrict V h) (.id Ω) rfl)
  exact (congrArg (· ∈ V) e).mp y.2
theorem eq_one_of_pow_eq_one_of_valuation_sub_one_lt₂ {n : ℕ} {c : Ω} (h : V.valuation n = 1) (e : c ^ n = 1) (l : V.valuation (c - 1) < 1) : c = 1 := by
  have a : V.valuation c = 1 := by simpa using V.valuation.map_one_add_of_lt l
  have k : ∀ i, V.valuation (c ^ i - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [show c ^ (i + 1) - 1 = c * (c ^ i - 1) + (c - 1) by ring]; exact V.valuation.map_add_lt (by rwa [map_mul, a, one_mul]) l
  by_contra o
  have := V.valuation.map_sum_lt (s := Finset.range n) one_ne_zero fun i _ => k i
  simp [geom_sum_eq o, e, h] at this
theorem unit_mul_mem_valuationSubring_iff {u w : Ω} (h : V.valuation u = 1) : u * w ∈ V ↔ w ∈ V := by rw [← V.valuation_le_one_iff, map_mul, h, one_mul, V.valuation_le_one_iff]
variable [Algebra F Ω]
theorem aeval_mem_valuationSubring {x : Ω} (m : x ∈ V) {f : F[X]} (h : ∀ i, algebraMap F Ω (f.coeff i) ∈ V) : aeval x f ∈ V := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => Algebra.smul_def (f.coeff i) (x ^ i) ▸ mul_mem (h i) (pow_mem m i)
theorem mem_valuationSubring_of_conjugates_mem [Normal F Ω] (S : Subring Ω) (h : ∀ u, algebraMap F Ω u ∈ S → algebraMap F Ω u ∈ V) {w : Ω} (c : ∀ g : Ω ≃ₐ[F] Ω, g w ∈ S) : w ∈ V := by
  have i : IsIntegral F w := Algebra.IsIntegral.isIntegral w
  have m := (minpoly.monic i).map (algebraMap F Ω)
  have l : (minpoly F w).map (algebraMap F Ω) ∈ lifts S.subtype := by
    rw [(Normal.splits ‹_› w).eq_prod_roots, m.leadingCoeff, C_1, one_mul]
    refine multiset_prod_mem _ fun q o => ?_
    obtain ⟨r, o', rfl⟩ := Multiset.mem_map.1 o
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' i.isAlgebraic (x := r) (by simpa using (mem_roots'.1 o').2)
    exact ⟨X - C ⟨_, c g⟩, by simp⟩
  obtain ⟨q, e, -, o⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap V Ω) ((lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨s, e⟩ := (lifts_iff_coeff_lifts _).1 l n
    rw [coeff_map] at e ⊢
    exact ⟨⟨_, h _ (e ▸ s.2)⟩, rfl⟩) m
  exact mem_valuationSubring_of_isIntegral₈ (A := V) (·.2) ⟨q, o, by rw [← eval_map, e, eval_map_algebraMap, minpoly.aeval]⟩
theorem exists_unit_multiplier_conjugates_mem [IsGalois F Ω] {P : ValuationSubring Ω} (ar : ∀ u w, P.valuation u < 1 → ∃ n, u ^ n * w ∈ P) {B : Subring Ω} (b : ∀ s ∈ B, s ∈ V ∧ ∀ g : Ω ≃ₐ[F] Ω, g s ∈ P) {w : Ω}
    (h : ∀ g : Ω ≃ₐ[F] Ω, (∀ s ∈ B, P.valuation (g s) < 1 → V.valuation s < 1) → g w ∈ P) : ∃ s ∈ B, V.valuation s = 1 ∧ ∀ g : Ω ≃ₐ[F] Ω, g (s * w) ∈ P := by
  classical
  have : ∀ g : Ω ≃ₐ[F] Ω, ∃ s ∈ B, V.valuation s = 1 ∧ g (s * w) ∈ P := fun g => by
    by_cases o : g w ∈ P
    · exact ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩
    obtain ⟨s, m, l, n⟩ : ∃ s ∈ B, P.valuation (g s) < 1 ∧ ¬ V.valuation s < 1 := by by_contra! k; exact o (h g k)
    obtain ⟨i, e⟩ := ar _ (g w) l
    exact ⟨s ^ i, pow_mem m i, by rw [map_pow, ((V.valuation_le_one_iff _).2 (b s m).1).eq_of_not_lt n, one_pow], by rwa [map_mul, map_pow]⟩
  choose s s1 s2 s3 using this
  obtain ⟨T, t⟩ := finite_cover_nhds (U := fun g => {g' : Ω ≃ₐ[F] Ω | g' (s g * w) ∈ P}) fun g => (isLocallyConstant_algEquiv_apply₃ (s g * w) (P : Set Ω)).mem_nhds (s3 g)
  refine ⟨∏ g ∈ T, s g, prod_mem fun g _ => s1 g, by simp [s2], fun g => ?_⟩
  obtain ⟨j, m, e⟩ := Set.mem_iUnion₂.1 (t.ge (Set.mem_univ g))
  rw [← Finset.prod_erase_mul _ _ m, mul_assoc, map_mul]
  exact mul_mem ((b _ (prod_mem fun g _ => s1 g)).2 g) e
end
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {x : Ω} {P R V : ValuationSubring Ω} {O : ValuationSubring k} {a : k}
variable (x P a) in
def isPlaceOver₂ : Prop := IsPlaceTrivialOnConstants k P ∧ P.valuation (x - algebraMap k Ω a) < 1
theorem adjoin_algEquiv_algebraMap (g : Ω ≃ₐ[k⟮x⟯] Ω) (c : k) : g (algebraMap k Ω c) = algebraMap k Ω c := g.commutes (algebraMap k _ c)
theorem adjoin_algEquiv_generator (g : Ω ≃ₐ[k⟮x⟯] Ω) : g x = x := g.commutes (AdjoinSimple.gen k x)
theorem isPlaceOver₂.c (h : isPlaceOver₂ x P a) (c : k) : algebraMap k Ω c ∈ P := h.1.2 _ (isAlgebraic_algebraMap c)
theorem isPlaceOver₂.m (h : isPlaceOver₂ x P a) : x ∈ P := by simpa using add_mem ((P.valuation_le_one_iff _).1 h.2.le) (h.c a)
theorem isPlaceOver₂.u (h : isPlaceOver₂ x P a) {c : k} (n : c ≠ 0) : P.valuation (algebraMap k Ω c) = 1 := (NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ ..).2 ⟨by simpa, h.c c, map_inv₀ (algebraMap k Ω) c ▸ h.c _⟩
theorem isPlaceOver₂.cm (h : isPlaceOver₂ x P a) (g : Ω ≃ₐ[k⟮x⟯] Ω) : isPlaceOver₂ x (P.comap (g : Ω →+* Ω)) a :=
  ⟨⟨fun o => h.1.1 (eq_top_iff.2 fun w _ => by simpa using o.ge (ValuationSubring.mem_top (g.symm w))), fun w i => h.1.2 _ (i.algHom (g.restrictScalars k).toAlgHom)⟩,
    (valuation_map_lt_one_iff₅ (g : Ω →+* Ω) (fun _ => .rfl) _).1 (by simpa [adjoin_algEquiv_algebraMap, adjoin_algEquiv_generator] using h.2)⟩
theorem isPlaceOver₂.f (h : isPlaceOver₂ x P a) {f : k[X]} (n : ¬ f.IsRoot a) : P.valuation (aeval x f) = 1 := by
  rw [valuation_aeval_eq_pow_rootMultiplicity₃ P x a h.c h.2 f (by rintro rfl; simp at n), rootMultiplicity_eq_zero n, pow_zero]
theorem exists_finset_mem_places_of_isAlgebraic {y : Ω} (i : IsAlgebraic k⟮x⟯ y) : ∃ T : Finset k, ∀ P a, isPlaceOver₂ x P a → a ∉ T → y ∈ P := by
  classical
  obtain ⟨⟨u, m⟩, n, j⟩ := (isAlgebraic_adjoin_iff.1 i).exists_integral_multiple
  obtain ⟨f, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval k x).le m
  have f0 : f ≠ 0 := by rintro rfl; exact n (Subtype.ext (map_zero _))
  refine ⟨f.roots.toFinset, fun P a h o => (unit_mul_mem_valuationSubring_iff (h.f (f := f) (by simpa [f0] using o))).1 (mem_valuationSubring_of_isIntegral₈ (fun ⟨u, m⟩ => ?_) j)⟩
  obtain ⟨f, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval k x).le m
  exact aeval_mem_valuationSubring h.m fun _ => h.c _
theorem transcendental_of_pow_eq_sub (t : Transcendental k x) {n : ℕ} {r : Ω} (e : r ^ n = x - algebraMap k Ω a) : Transcendental k r := fun c => t (by simpa [e] using (c.pow n).add (isAlgebraic_algebraMap a))
theorem valuation_inv_mul_add_eq_one (h : ∀ c, algebraMap k Ω c ∈ V ↔ c ∈ O) (m : x ∈ V) {b : k} (n : b ∉ O) : V.valuation (algebraMap k Ω b⁻¹ * (x + algebraMap k Ω b)) = 1 := by
  rw [mul_add, ← map_mul, inv_mul_cancel₀ fun e : b = 0 => n (e ▸ O.zero_mem), map_one, add_comm]
  refine V.valuation.map_one_add_of_lt ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 m)).trans_lt ((valuation_map_lt_one_iff₅ _ h _).2 ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (by simpa using n))))
variable [IsAlgClosed k]
theorem exists_algebraMap_eq_of_isAlgebraic₆ {c : Ω} (h : IsAlgebraic k c) : ∃ b, algebraMap k Ω b = c := minpoly.mem_range_of_degree_eq_one k c (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
variable (t : Transcendental k x)
include t
theorem mem_valuationSubring_of_regular_on_disc (G : LiesOverGaussPoint O x R) (v : ∀ c, algebraMap k Ω c ∈ V ↔ c ∈ O) (m : a ∈ O) (l : V.valuation (x - algebraMap k Ω a) < 1) {P : k → ValuationSubring Ω} (hP : ∀ b, isPlaceOver₂ x (P b) b)
    {u : Ω} (i : u ∈ k⟮x⟯) (r : u ∈ R) (s : ∀ b, O.valuation (b - a) < 1 → u ∈ P b) : u ∈ V := by
  have xV : x ∈ V := by simpa using add_mem ((V.valuation_le_one_iff _).1 l.le) ((v a).2 m)
  have xR : x ∈ R := (R.valuation_le_one_iff _).1 (by simpa using (G.2 0 O.zero_mem).le)
  obtain ⟨f, h, rfl⟩ := (mem_adjoin_simple_iff k u).1 i
  clear i
  induction (IsAlgClosed.splits h) using Submonoid.closure_induction_left generalizing f with
  | one => simpa using aeval_mem_valuationSubring xV fun i => (v _).2 (((((MarkedExtensions₂.M.gaussPoints_holds k Ω x t O).2 R G).1 f).1.1 (by simpa using r)) i)
  | mul_left q hq h _ ih =>
    obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := hq
    · rw [show aeval x f / aeval x (C b * h) = aeval x (C b⁻¹ * f) / aeval x h by simp only [map_mul, aeval_C, map_inv₀]; ring] at r s ⊢
      exact ih _ r s
    have n : x + algebraMap k Ω b ≠ 0 := fun o => t (eq_neg_of_add_eq_zero_left o ▸ (isAlgebraic_algebraMap b).neg)
    by_cases o : O.valuation (-b - a) < 1
    · by_cases z : f.IsRoot (-b)
      · obtain ⟨f, rfl⟩ := dvd_iff_isRoot.2 z
        rw [show aeval x ((X - C (-b)) * f) / aeval x ((X + C b) * h) = aeval x f / aeval x h by simp [mul_div_mul_left _ _ n]] at r s ⊢
        exact ih _ r s
      have := (unit_mul_mem_valuationSubring_iff ((hP _).f z)).1 (div_eq_mul_inv (aeval x f) _ ▸ s _ o)
      rw [((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (show (P (-b)).valuation (aeval x ((X + C b) * h)) < 1 by
        rw [map_mul, map_mul]
        exact (mul_le_of_le_one_right' (((P _).valuation_le_one_iff _).2 (aeval_mem_valuationSubring (hP _).m fun _ => (hP _).c _))).trans_lt (by simpa using (hP (-b)).2))).resolve_right (· this), div_zero]
      exact zero_mem _
    obtain ⟨c, c1, c2⟩ : ∃ c, R.valuation (algebraMap k Ω c * (x + algebraMap k Ω b)) = 1 ∧ V.valuation (algebraMap k Ω c * (x + algebraMap k Ω b)) = 1 := by
      by_cases j : b ∈ O
      · have e := (NodalCurveReduction.valuation_map_eq_one_iff₃ _ v _).2 (((O.valuation_le_one_iff _).2 (sub_mem (neg_mem j) m)).eq_of_not_lt o)
        exact ⟨1, by simpa using G.2 _ (neg_mem j), by simpa using (V.valuation.map_sub_eq_of_lt_right (l.trans_eq e.symm)).trans e⟩
      · exact ⟨_, valuation_inv_mul_add_eq_one G.1 xR j, valuation_inv_mul_add_eq_one v xV j⟩
    have e : algebraMap k Ω c * (x + algebraMap k Ω b) * (aeval x f / aeval x ((X + C b) * h)) = aeval x (C c * f) / aeval x h := by
      simp only [map_mul, map_add, aeval_X, aeval_C]
      rw [← mul_div_mul_left (_ * aeval x f) _ n]; ring
    exact (unit_mul_mem_valuationSubring_iff c2).1 (e ▸ ih _ (e ▸ (unit_mul_mem_valuationSubring_iff c1).2 r) fun b' o => e ▸ mul_mem (mul_mem ((hP _).c c) (add_mem (hP _).m ((hP _).c b))) (s b' o))
variable [Algebra.IsAlgebraic k⟮x⟯ Ω]
omit [IsAlgClosed k] in
theorem trdeg_eq_one₂ : Algebra.trdeg k Ω = 1 := (hs_tr _).symm.trans (Cv_adjoin_of_transcendental _ t).2.1
omit [IsAlgClosed k] in
theorem isPlaceOver₂.ar (h : isPlaceOver₂ x P a) (u w : Ω) (l : P.valuation u < 1) : ∃ n, u ^ n * w ∈ P := by
  by_cases m : w ∈ P
  · exact ⟨0, by simpa⟩
  obtain rfl | u0 := eq_or_ne u 0
  · exact ⟨1, by simp⟩
  have tr := transcendental_of_pow_eq_sub (a := a) t (pow_one _)
  obtain ⟨e, e0, i, j, f⟩ := exists_valuation_pow_eq_pow_div_pow (trdeg_eq_one₂ t) tr h.c h.2 u0
  obtain ⟨e', e1, i', j', f'⟩ := exists_valuation_pow_eq_pow_div_pow (r := w) (trdeg_eq_one₂ t) tr h.c h.2 fun o => m (o ▸ zero_mem _)
  have q : 0 < P.valuation (x - algebraMap k Ω a) := (Valuation.pos_iff _).2 fun o => tr (o ▸ isAlgebraic_zero)
  have h := h.2
  generalize P.valuation (x - algebraMap k Ω a) = s at *
  have b : j < i := not_le.1 fun o => (pow_lt_one₀ zero_le l e0).not_ge (by rw [f, one_le_div₀ (pow_pos q _)]; exact pow_le_pow_of_le_one zero_le h.le o)
  have c : P.valuation u ^ e ≤ s := by rw [f, div_le_iff₀ (pow_pos q _), ← pow_succ']; exact pow_le_pow_of_le_one zero_le h.le b
  refine ⟨e * j', (P.valuation_le_one_iff _).1 ?_⟩
  rw [map_mul, map_pow, pow_mul]
  refine (mul_le_mul' (pow_le_pow_left' c _) (le_self_pow₀ (not_le.1 (mt (P.valuation_le_one_iff _).1 m)).le e1)).trans ?_
  rw [f', mul_div_cancel₀ _ (pow_pos q _).ne']
  exact pow_le_one₀ zero_le h.le
variable [IsAlgClosed Ω]
theorem isPlaceOver₂.res (h : isPlaceOver₂ x P a) {y : Ω} (m : y ∈ P) : ∃ c, P.valuation (y - algebraMap k Ω c) < 1 := by
  obtain ⟨c, l⟩ := exists_algebraicClosure_valuation_sub_lt_one (trdeg_eq_one₂ t) h.1 m
  obtain ⟨b, e⟩ := exists_algebraMap_eq_of_isAlgebraic₆ (mem_algebraicClosure_iff.1 c.2)
  exact ⟨b, e.symm ▸ l⟩
theorem isPlaceOver₂.ur [CharZero k] (h : isPlaceOver₂ x P a) {y : Ω} (y0 : y ≠ 0) (fx : ∀ s : Ω ≃ₐ[k⟮x⟯] Ω, IsInertiaMap P s → s y = y) : ∃ n : ℤ, P.valuation (y / (x - algebraMap k Ω a) ^ n) = 1 := by
  obtain ⟨e, e0, i, j, f⟩ := exists_valuation_pow_eq_pow_div_pow (trdeg_eq_one₂ t) (transcendental_of_pow_eq_sub (a := a) t (pow_one _)) h.c h.2 y0
  obtain ⟨r, b⟩ := IsAlgClosed.exists_pow_nat_eq (x - algebraMap k Ω a) (Nat.pos_of_ne_zero e0)
  have := NeZero.mk e0
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k e
  have c : (algebraMap k Ω ζ * r) ^ e = x - algebraMap k Ω a := by rw [mul_pow, ← map_pow, z.1, map_one, one_mul, b]
  have l : ∀ {r}, r ^ e = x - algebraMap k Ω a → P.valuation r < 1 := fun b => lt_of_pow_lt_pow_left' e (by rw [← map_pow, b, one_pow]; exact h.2)
  obtain ⟨g, g1, g2, g3⟩ := exists_ringEquiv_conj_valuationSubring (trdeg_eq_one₂ t) (transcendental_of_pow_eq_sub t b) h.c (l b) (transcendental_of_pow_eq_sub t c) h.c (l c)
  have w : ∀ u ∈ k⟮x⟯, g u = u := fun u o => adjoin_induction k (p := fun u _ => g u = u) (by rintro _ rfl; rw [← sub_left_inj (a := algebraMap k Ω a), ← c, ← g2, ← map_pow, b, map_sub, g1])
    g1 (by simp +contextual) (by simp +contextual) (by simp +contextual) o
  let s : Ge k⟮x⟯ := ⟨.ofRingEquiv (f := g) fun u => w u u.2, (hs_mem _).2 fun u o => let ⟨b, e⟩ := exists_algebraMap_eq_of_isAlgebraic₆ o; e ▸ g1 b⟩
  have i' := (stabilizes_iff_inertia (trdeg_eq_one₂ t) h.1 s).1 g3
  have r0 : r ≠ 0 := fun o => transcendental_of_pow_eq_sub t b (o ▸ isAlgebraic_zero)
  have q : P.valuation (y / r ^ ((i : ℤ) - j)) = 1 := (pow_eq_one_iff_left e0).1 (by
    rw [zpow_sub₀ r0, zpow_natCast, zpow_natCast, ← map_pow, div_pow, div_pow, pow_right_comm r i, pow_right_comm r j, map_div₀, map_pow, f, ← b, map_div₀, map_pow _ _ i, map_pow _ _ j, div_self (by simp [r0])])
  have := eq_one_of_inertia_apply_eq_mul h.1 i' q (isAlgebraic_algebraMap (ζ ^ ((i : ℤ) - j))⁻¹) (by
    rw [map_div₀, map_zpow₀, fx _ i', show s.1 r = _ from g2, mul_zpow, map_inv₀, map_zpow₀]; ring)
  obtain ⟨n, o⟩ := (z.zpow_eq_one_iff_dvd _).1 (inv_eq_one.1 ((algebraMap k Ω).injective (this.trans (map_one _).symm)))
  exact ⟨n, by rwa [o, zpow_mul, zpow_natCast, b] at q⟩
end ProPGrothendieck.IR.SingleIrreducibleLayer

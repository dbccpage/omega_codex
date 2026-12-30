import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part26

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter Finset ProPGrothendieck.CurveTowers.U.V
theorem l7_all {B : Type} [Nonempty B] {l : Filter ℕ} {P : ℕ → B → Prop} (h : ∀ f : ℕ → B, ∀ᶠ a in l, P a (f a)) : ∀ᶠ a in l, ∀ b, P a b :=
  (h fun a => Classical.epsilon fun b => ¬ P a b).mono fun a o b => by_contra fun n => Classical.epsilon_spec (p := fun b => ¬ P a b) ⟨b, n⟩ o
theorem eventually_lt_pow_prime_pow {p : ℕ} (hp : 1 < p) {β : ℝ} (b : 1 < β) (C : ℝ) : ∀ᶠ a in atTop, C < β ^ p ^ a :=
  ((tendsto_pow_atTop_atTop_of_one_lt b).comp (tendsto_pow_atTop_atTop_of_one_lt hp)).eventually_gt_atTop C
section
open Polynomial IntermediateField
variable {K : Type} [Field K] {C : Subfield K} {x y : K} (tx : Transcendental C x) {I : Type} [Fintype I]
include tx
theorem sub_const_ne_zero (u : C) : x - u ≠ 0 := fun o => tx (sub_eq_zero.1 o ▸ isAlgebraic_algebraMap u)
open Classical in
theorem sum_residue_eq_zero_of_partialFraction_const (u n : I → C) (c : C) (h : ∑ i, (n i : K) / (x - u i) = c) (z : C) : ∑ i with u i = z, n i = 0 := by
  obtain ⟨P, Q, q, e⟩ := sum_induction (s := univ.filter fun i => ¬ u i = z) (fun i => (n i : K) / (x - u i)) (fun a => ∃ P Q : C[X], Q.eval z ≠ 0 ∧ a * aeval x Q = aeval x P)
    (fun a b ⟨P, Q, q, e⟩ ⟨P', Q', q', e'⟩ => ⟨P * Q' + P' * Q, Q * Q', by simp [q, q'], by simp only [map_add, map_mul, ← e, ← e']; ring⟩) ⟨0, 1, by simp, by simp⟩
    fun i hi => ⟨Polynomial.C (n i), X - Polynomial.C (u i), by simpa [sub_eq_zero, eq_comm] using (mem_filter.1 hi).2, by
      simp only [map_sub, aeval_X, aeval_C]; exact div_mul_cancel₀ _ (sub_const_ne_zero tx _)⟩
  rw [← sum_filter_add_sum_filter_not univ (fun i => u i = z), sum_congr rfl (g := fun i => (n i : K) / (x - z)) fun i hi => by rw [(mem_filter.1 hi).2], ← sum_div] at h
  have o : Polynomial.C (∑ i with u i = z, n i) * Q = (Polynomial.C c * Q - P) * (X - Polynomial.C z) := transcendental_iff_injective.1 tx (by
    have := sub_const_ne_zero tx z
    simp only [map_mul, map_sub, aeval_X, aeval_C, ← e]
    change ((∑ i with u i = z, n i : C) : K) * _ = ((c : K) * _ - _) * (x - z)
    rw [← h]; push_cast; field_simp; ring)
  have := congrArg (eval z) o
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_right q
theorem coeff_eq_zero_of_sum_slopes_eq_const (two : (2 : K) ≠ 0) (b c k : C) (u w m : I → C) (e : y ^ 2 = x ^ 3 + b * x ^ 2 + c * x + 0) (e' : ∀ i, (w i : K) ^ 2 = u i ^ 3 + b * u i ^ 2 + c * u i + 0)
    (n : ∀ i j, u i = u j → w i = w j → i = j) (h : ∑ i, m i * ph x y (u i) (w i) = k) (i : I) : m i = 0 := by
  classical
  have s : y * ∑ i, (m i : K) / (x - u i) + ∑ i, ((m i * w i : C) : K) / (x - u i) = k := by
    rw [← h, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [ph]; push_cast; ring
  have A : ∑ i, (m i : K) / (x - u i) = (0 : C) := by
    by_contra A
    have mm : ∀ n : I → C, ∑ i, (n i : K) / (x - u i) ∈ C⟮x⟯ := fun n => sum_mem fun i _ => div_mem (IntermediateField.algebraMap_mem _ (n i)) (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ (u i)))
    obtain ⟨r, q, o⟩ := (mem_adjoin_simple_iff _ y).1 ((eq_div_of_mul_eq A (eq_sub_of_add_eq s)).symm ▸ div_mem (sub_mem (IntermediateField.algebraMap_mem _ k) (mm _)) (mm _))
    have f3 : (X ^ 3 + Polynomial.C b * X ^ 2 + Polynomial.C c * X : C[X]).natDegree = 3 := by compute_degree!
    have f0 : (X ^ 3 + Polynomial.C b * X ^ 2 + Polynomial.C c * X : C[X]) ≠ 0 := fun z => by simp [z] at f3
    have fe : aeval x (X ^ 3 + Polynomial.C b * X ^ 2 + Polynomial.C c * X : C[X]) = y ^ 2 := by simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, e, add_zero]; rfl
    have q0 : aeval x q ≠ 0 := fun z => f0 (transcendental_iff_injective.1 tx (by rw [fe, o, z]; simp))
    have := congrArg natDegree (transcendental_iff_injective.1 tx (show aeval x ((X ^ 3 + Polynomial.C b * X ^ 2 + Polynomial.C c * X) * q ^ 2) = aeval x (r ^ 2) by
      rw [map_mul, fe, o, map_pow, map_pow]; field_simp))
    rw [natDegree_mul f0 (pow_ne_zero _ fun z => q0 (by simp [z])), f3, natDegree_pow, natDegree_pow] at this
    omega
  rw [A, ZeroMemClass.coe_zero, mul_zero, zero_add] at s
  have a1 := sum_residue_eq_zero_of_partialFraction_const tx u m _ A (u i)
  have a2 := sum_residue_eq_zero_of_partialFraction_const tx u _ _ s (u i)
  have o : ∀ j ∈ univ.filter fun j => u j = u i, j ≠ i → w j = -w i := fun j hj ji => Subtype.ext ((sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [e', e', (mem_filter.1 hj).2])).resolve_left
    fun q => ji (n _ _ (mem_filter.1 hj).2 (Subtype.ext q)))
  by_cases w0 : w i = 0
  · rwa [sum_eq_single_of_mem i (by simp) fun j hj ji => (ji (n _ _ (mem_filter.1 hj).2 (by rw [o j hj ji, w0, neg_zero]))).elim] at a1
  have : ∑ j with u j = u i, m j * (w j + w i) = 0 := by simp only [mul_add, sum_add_distrib, ← sum_mul, a1, a2, zero_mul, add_zero]
  rw [sum_eq_single_of_mem i (by simp) fun j hj ji => by rw [o j hj ji]; ring, ← two_mul] at this
  exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero (fun z => two (congrArg Subtype.val z)) w0)
end
section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {a b c d x y : K} {r : ℝ}
theorem ultrametric_norm_add_lt₆ (h : ‖a‖ < r) (h' : ‖b‖ < r) : ‖a + b‖ < r := (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt h h')
theorem ultrametric_norm_sub_lt₅ (h : ‖a‖ < r) (h' : ‖b‖ < r) : ‖a - b‖ < r := sub_eq_add_neg a b ▸ ultrametric_norm_add_lt₆ h (by rwa [norm_neg])
theorem ultrametric_norm_sum_lt₄ {I : Type} {s : Finset I} {f : I → K} (r0 : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := sum_induction f (‖·‖ < r) (fun _ _ => ultrametric_norm_add_lt₆) (by rwa [norm_zero]) h
def hasSameLeadingTerm (a b : K) : Prop := ‖a - b‖ < ‖b‖
namespace hasSameLeadingTerm
theorem nrm (h : hasSameLeadingTerm a b) : ‖a‖ = ‖b‖ := by
  rw [← sub_add_cancel a b, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h), max_eq_right (le_of_lt h)]
omit [IsUltrametricDist K] in
theorem pos (h : hasSameLeadingTerm a b) : 0 < ‖b‖ := (norm_nonneg _).trans_lt h
omit [IsUltrametricDist K] in
theorem of (h : ‖c‖ < ‖b‖) (e : a = b + c := by ring) : hasSameLeadingTerm a b := by rwa [hasSameLeadingTerm, e, add_sub_cancel_left]
theorem trans (h : hasSameLeadingTerm a b) (h' : hasSameLeadingTerm b c) : hasSameLeadingTerm a c := .of (ultrametric_norm_add_lt₆ (h'.nrm ▸ h : ‖a - b‖ < ‖c‖) h')
theorem mul (h : hasSameLeadingTerm a b) (h' : hasSameLeadingTerm c d) : hasSameLeadingTerm (a * c) (b * d) := .of (c := (a - b) * c + b * (c - d)) (ultrametric_norm_add_lt₆
  (by rw [norm_mul, norm_mul, h'.nrm]; exact mul_lt_mul_of_pos_right h h'.pos) (by rw [norm_mul, norm_mul]; exact mul_lt_mul_of_pos_left h' h.pos))
theorem div (h : hasSameLeadingTerm a b) (h' : hasSameLeadingTerm c d) : hasSameLeadingTerm (a / c) (b / d) := by
  have d0 := h'.pos
  have c0 := h'.nrm ▸ d0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine h.mul ?_
  rw [hasSameLeadingTerm, inv_sub_inv (norm_pos_iff.1 c0) (norm_pos_iff.1 d0), norm_div, norm_sub_rev, norm_mul, h'.nrm, norm_inv, div_lt_iff₀ (mul_pos d0 d0), inv_mul_cancel_left₀ d0.ne']
  exact h'
end hasSameLeadingTerm
theorem slope_hasSameLeadingTerm_of_norm_lt (hb : ‖b‖ < ‖x‖) (hc : ‖c‖ < ‖x‖ ^ 2) (e : y ^ 2 = x ^ 3 + b * x ^ 2 + c * x + 0) {u w : K} (e' : w ^ 2 = u ^ 3 + b * u ^ 2 + c * u + 0) (hu : ‖u‖ < ‖x‖) :
    ‖w‖ < ‖y‖ ∧ hasSameLeadingTerm (ph x y u w) (y / x) ∧ ‖ph x y u w ^ 2 - x - (u + b)‖ < ‖x‖ := by
  have x0 := (norm_nonneg _).trans_lt hu
  have q : ∀ u : K, ‖u‖ ≤ ‖x‖ → ‖b * u ^ 2 + c * u‖ < ‖x ^ 3‖ := fun u h => ultrametric_norm_add_lt₆
    (by rw [norm_mul, norm_pow, norm_pow, pow_succ' _ 2]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hb (by gcongr) (norm_nonneg _) (by positivity))
    (by rw [norm_mul, norm_pow, pow_succ _ 2]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hc h (norm_nonneg _) x0)
  have n : hasSameLeadingTerm (y * y) (x ^ 3) := .of (q x le_rfl) (by rw [← sq, e]; ring)
  have hw : ‖w‖ < ‖y‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
    rw [← norm_pow, ← norm_pow, sq y, n.nrm, e', add_zero, add_assoc]
    exact ultrametric_norm_add_lt₆ (by rw [norm_pow, norm_pow]; gcongr) (q u hu.le))
  have f : hasSameLeadingTerm (ph x y u w) (y / x) := (hasSameLeadingTerm.of hw rfl).div (.of (c := -u) (by rwa [norm_neg]))
  have x1 := norm_pos_iff.1 x0
  have g : hasSameLeadingTerm (y * y / x ^ 2) (x ^ 3 / x ^ 2) := n.div (.of (c := 0) (by rw [norm_zero, norm_pow]; positivity))
  rw [show y * y / x ^ 2 = y / x * (y / x) by ring, show x ^ 3 / x ^ 2 = x by field_simp] at g
  exact ⟨hw, f, ultrametric_norm_sub_lt₅ (sq (ph x y u w) ▸ (f.mul f).trans g) (ultrametric_norm_add_lt₆ hu hb)⟩
end
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {k a : ℕ} {d σ : Y.Q} {C : Subfield L.K} {y : T.KK}
theorem l7_ge (F : Fa t t' e α L C) (h : IsGenericPointOfLimitCurve t t' e α L ι 0) {d : ℕ → Y.Q} (hd : ∀ a, t (d a) = 1) : IsGenericPointOfLimitCurve t t' e α L (fun a => tl ι (d a) a) 0 :=
  ⟨h.1.imp fun _ o => ⟨LimitField₂.HasLimitInField.cg o.1 (.of_forall fun a => congrArg (ι a) (tower_mem_fixedField_iff₂.1 (coordinates_mem_fixedField_level F.ab F.ok a 0).1 _ (mem_level_zero_of_eq_one (hd a) a)).symm), o.2⟩, h.2.mono fun a => .imp fun _ => sm_fx_of_absoluteValue_comp_af (mem_level_zero_of_eq_one (hd a) a) fun _ => rfl⟩
variable (s1 : t σ = 1) (s2 : t' σ = ofAdd 1)
include s1 s2
theorem exists_mul_pow_inv_mem_level (h : d ∈ TowerLevelSubgroup t t' a 0) (k : ℕ) : ∃ i < p ^ k, d * (σ ^ i)⁻¹ ∈ TowerLevelSubgroup t t' a k :=
  ⟨_, (t' d).toAdd.appr_lt k, mem_lv_iff_pow_dvd.2 ⟨by simpa [s1] using (mem_lv_iff_pow_dvd.1 h).1, by simpa [s2, ← sub_eq_add_neg] using Ideal.mem_span_singleton.1 (PadicInt.appr_spec k (t' d).toAdd)⟩⟩
theorem mem_fixedField_level_of_fixed (ab : IsUnramifiedClassBasis T t t') (y0 : y ≠ 0) (h : y ^ p ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k)) (o : T.af (σ ^ p ^ k) y = y) (q : ∀ d ∈ TowerLevelSubgroup t t' a k, t' d = 1 → T.af d y = y) : y ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k) := by
  rw [lv_eq_lv_add_sup_zpowers s1 s2 1]
  refine mem_fixedField_sup_zpowers (tower_mem_fixedField_iff₂.2 fun d hd => ?_) o
  obtain ⟨c, hc⟩ := (mem_lv_iff_pow_dvd.1 hd).2
  obtain ⟨g, hg⟩ := ab.2.2.2.1 (1, ofAdd (p ^ k * c))
  have g1 : t g = 1 := congrArg Prod.fst hg
  have g2 : t' g = ofAdd (p ^ k * c) := congrArg Prod.snd hg
  have gm : g ∈ TowerLevelSubgroup t t' a k := mem_lv_iff_pow_dvd.2 (by simp [g1, g2])
  have r : (T.af g y / y) ^ p = 1 := by rw [div_pow, ← map_pow, tower_mem_fixedField_iff₂.1 h g gm, div_self (pow_ne_zero _ y0)]
  obtain ⟨z, hz⟩ := cs_of_pow_eq_one hp.1.ne_zero r
  have w : ∀ n : ℕ, T.af (g ^ n) y = algebraMap _ _ z ^ n * y := fun n => by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ', tower_action_mul₂, i, map_mul, map_pow, tower_action_algebraMap, (div_eq_iff y0).1 hz]; ring
  rw [← inv_mul_cancel_right d (g ^ p), tower_action_mul₂, w, ← hz, r, one_mul]
  exact q _ (mul_mem (level_antitone₂ a k.le_succ hd) (inv_mem (pow_mem gm _))) (toAdd.injective (by simp [g2, hc]; ring))
theorem exists_apart_places_roots (F : Fa t t' e α L C) {R : Set (ValuationSubring T.KK)} (fi : R.Finite) (hR : ∀ V ∈ insert e.O R, ∀ V' ∈ insert e.O R, V ≠ V' → AreApartOnHighLevels t t' 0 V V') (k : ℕ) :
    ∃ (n : ℕ) (V : Fin n → ValuationSubring T.KK), (∀ i, AreApartOnHighLevels t t' k e.O (V i) ∧ ∀ j ≠ i, AreApartOnHighLevels t t' k (V i) (V j)) ∧
      ∀ a y, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a k) (TowerLevelSubgroup t t' a 0) R y → HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a k) (TowerLevelSubgroup t t' a k) (insert e.O (Set.range V)) y := by
  set S := Set.image2 (fun i W => mv T (σ ^ i) W) (Set.Iio (p ^ k)) (insert e.O R)
  have pl : ∀ V ∈ insert e.O R, IsPlaceTrivialOnConstants (Qb p) V := fun V h => by
    by_cases o : V = e.O
    · exact o ▸ F.ok.1
    · exact (hR V h _ (.inl rfl) o).1
  have cw : ∀ a (i : ℕ) W, PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) W (mv T (σ ^ i) W) := fun a i W => ⟨_, pow_mem (mem_level_zero_of_eq_one s1 a) i, rfl⟩
  have ap : ∀ V ∈ S, ∀ V' ∈ S, V ≠ V' → AreApartOnHighLevels t t' k V V' := by
    rintro _ ⟨i, hi, A, hA, rfl⟩ _ ⟨j, hj, B, hB, rfl⟩ n
    refine ⟨translate_isPlace (pl A hA) _, translate_isPlace (pl B hB) _, ?_⟩
    by_cases o : A = B
    · subst o
      refine .of_forall fun a c => n ?_
      beta_reduce at c
      rw [show σ ^ j = σ ^ ((j : ℤ) - i) * σ ^ i by group, translate_mul_eq_translate_translate, w2_st F.ab (ker_inf_ker_le_level a k) (translate_isPlace (pl A hA) _), zpow_mem_level_iff_dvd s1 s2] at c
      have h1 : (i : ℤ) < p ^ k := by exact_mod_cast hi
      have h2 : (j : ℤ) < p ^ k := by exact_mod_cast hj
      rw [show i = j by have := Int.eq_zero_of_abs_lt_dvd c (abs_lt.2 (by omega)); omega]
    · exact (hR A hA B hB o).2.2.mono fun a q c => q (conjugatePlaces_trans (cw a i A) (conjugatePlaces_trans (conjugatePlaces_mono (level_antitone₂ a k.zero_le) c) (conjugatePlaces_symm (cw a j B))))
  have oS : e.O ∈ S := ⟨0, pow_pos hp.1.pos k, _, .inl rfl, by simp [w2_m1]⟩
  obtain ⟨n, V, vi, vr⟩ := (((Set.finite_Iio (p ^ k)).image2 _ (fi.insert e.O) : S.Finite).sdiff (t := {e.O})).fin_param
  have m : ∀ i, V i ∈ S \ {e.O} := fun i => vr ▸ Set.mem_range_self i
  refine ⟨n, V, fun i => ⟨ap _ oS _ (m i).1 (Ne.symm (m i).2), fun j ji => ap _ (m i).1 _ (m j).1 (vi.ne ji.symm)⟩, fun a y h => ⟨h.1, h.2.1, fun W w => (h.2.2 W w).imp_right fun ⟨A, hA, d, hd, o⟩ => ?_⟩⟩
  obtain ⟨i, hi, q⟩ := exists_mul_pow_inv_mem_level s1 s2 hd k
  exact ⟨mv T (σ ^ i) A, by rw [vr, Set.insert_sdiff_singleton]; exact .inr ⟨i, hi, A, .inr hA, rfl⟩, _, q, by rw [← translate_mul_eq_translate_translate, inv_mul_cancel_right, o]⟩
end ProPGrothendieck.CurveTowers.U.M

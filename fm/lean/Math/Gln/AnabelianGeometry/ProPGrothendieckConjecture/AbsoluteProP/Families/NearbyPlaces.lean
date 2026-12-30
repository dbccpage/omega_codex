import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.KernelField

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField Filter Topology ProPGrothendieck.SurfaceActionLimitTower.A
theorem nr_coef {Ω : Type} [Field Ω] (V : ValuationSubring Ω) (s : Multiset Ω) (h : ∀ r ∈ s, V.valuation r < 1) (i : ℕ) :
    V.valuation (((s.map fun r => X - C r).prod - X ^ s.card).coeff i) < 1 := by
  induction s using Multiset.induction_on generalizing i with
  | empty => simp
  | cons r s ih =>
    have a := h r (Multiset.mem_cons_self _ _)
    replace ih := ih fun u m => h u (Multiset.mem_cons_of_mem m)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    generalize (s.map fun r => X - C r).prod = P at ih ⊢
    rw [show (X - C r) * P - X ^ (s.card + 1) = X * (P - X ^ s.card) - C r * (P - X ^ s.card) - C r * X ^ s.card by ring, coeff_sub, coeff_sub]
    refine V.valuation.map_sub_lt (V.valuation.map_sub_lt ?_ ?_) ?_
    · cases i with
      | zero => rw [coeff_X_mul_zero, map_zero]; exact zero_lt_one
      | succ i => rw [coeff_X_mul]; exact ih i
    · rw [coeff_C_mul, map_mul]
      exact (mul_le_of_le_one_left' a.le).trans_lt (ih i)
    · rw [coeff_C_mul_X_pow]
      split_ifs
      · exact a
      · rw [map_zero]; exact zero_lt_one
theorem nr_lt {Ω F : Type} [Field Ω] [Field F] [Algebra F Ω] {V W : ValuationSubring Ω} (b : Ω ≃ₐ[F] Ω) (h : ∀ y, b y ∈ W ↔ y ∈ V) (y : Ω) : W.valuation (b y) < 1 ↔ V.valuation y < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ← map_inv₀, h, map_eq_zero]
variable {K Ω : Type} [NormedField K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] {t : Ω} [Algebra.IsAlgebraic K⟮t⟯ Ω] {V : ValuationSubring Ω} {x : K}
theorem nr_rat (ht : Transcendental K t) (h : IsPlaceTrivialOnConstants K V) (l : V.valuation (t - algebraMap K Ω x) < 1) {u : Ω} (m : u ∈ K⟮t⟯) (s : V.valuation u < 1) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ x' in 𝓝 x, ∀ W : ValuationSubring Ω, IsPlaceTrivialOnConstants K W → W.valuation (t - algebraMap K Ω x') < 1 → u ∈ W ∧ ‖vl (RingHom.id K) u W‖ < ε := by
  obtain rfl | u0 := eq_or_ne u 0
  · exact .of_forall fun _ W w _ => ⟨W.zero_mem, by rwa [placeValue_zero₂ _ w, norm_zero]⟩
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff _ _).1 m
  have p0 : p ≠ 0 := fun o => u0 (by simp [o])
  have q0 : q ≠ 0 := fun o => u0 (by simp [o])
  have t0 : t - algebraMap K Ω x ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap x)
  have o : 0 < V.valuation (t - algebraMap K Ω x) := by simpa [pos_iff_ne_zero] using t0
  have a := s.le
  rw [map_div₀, FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ V t x (place_algebraMap_mem h) l p p0, FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ V t x (place_algebraMap_mem h) l q q0, div_le_one₀ (pow_pos o _), pow_le_pow_iff_right_of_lt_one₀ o l, le_rootMultiplicity_iff p0] at a
  obtain ⟨q', b, c⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q q0 x
  obtain ⟨p', a⟩ := a
  generalize rootMultiplicity x q = n at a b
  rw [dvd_iff_isRoot] at c
  have d : aeval t p / aeval t q = aeval t p' * (aeval t q')⁻¹ := by
    rw [a, b, map_mul, map_mul, mul_div_mul_left _ _ (by simpa using fun z => (t0 z).elim), div_eq_mul_inv]
  rw [d] at s ⊢
  have key : ∀ x' (W : ValuationSubring Ω), q'.eval x' ≠ 0 → IsPlaceTrivialOnConstants K W → W.valuation (t - algebraMap K Ω x') < 1 →
      aeval t p' * (aeval t q')⁻¹ ∈ W ∧ vl (RingHom.id K) (aeval t p' * (aeval t q')⁻¹) W = p'.eval x' / q'.eval x' := fun x' W n w l => by
    have tw := mem_place_of_valuation_sub_lt_one₃ w l
    have f : ∀ r : K[X], vl (RingHom.id K) (aeval t r) W = r.eval x' := fun r => by rw [placeValue_aeval₂ _ t w tw, placeValue_eq_of_valuation_sub_lt_one₃ _ w l, Polynomial.map_id]; rfl
    obtain ⟨i1, i2⟩ := placeValue_inv₃ (RingHom.id K) t w (place_aeval_mem w tw q') (by rwa [f])
    exact ⟨mul_mem (place_aeval_mem w tw p') i1, by rw [placeValue_mul₅ _ t w (place_aeval_mem w tw p') i1, i2, f, f, div_eq_mul_inv]⟩
  have z := key x V c h l
  have cn : ContinuousAt (fun y => ‖p'.eval y / q'.eval y‖) x := (p'.continuousAt.div q'.continuousAt c).norm
  filter_upwards [q'.continuousAt.eventually_ne c, cn.eventually_lt continuousAt_const (by rwa [← z.2, (placeValue_eq_zero_iff _ t h z.1).2 s, norm_zero])] with x' n1 n2 W w l
  exact ⟨(key x' W n1 w l).1, (key x' W n1 w l).2 ▸ n2⟩
theorem nr_small [CharZero K] [IsAlgClosed Ω] [IsUltrametricDist K] (ht : Transcendental K t) (h : IsPlaceTrivialOnConstants K V) (l : V.valuation (t - algebraMap K Ω x) < 1) {y : Ω}
    (s : ∀ g : Ω ≃ₐ[K⟮t⟯] Ω, V.valuation (g y) < 1) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ x' in 𝓝 x, ∀ W : ValuationSubring Ω, IsPlaceTrivialOnConstants K W → W.valuation (t - algebraMap K Ω x') < 1 → y ∈ W ∧ ‖vl (RingHom.id K) y W‖ < ε := by
  have := isGalois_adjoin_simple_of_isAlgClosed (k := K) t
  have al := Algebra.IsAlgebraic.isAlgebraic (R := K⟮t⟯) y
  have mo := minpoly.monic al.isIntegral
  have n0 := minpoly.natDegree_pos al.isIntegral
  have r0 := minpoly.aeval K⟮t⟯ y
  have r : ∀ r, aeval r (minpoly K⟮t⟯ y) = 0 → V.valuation r < 1 := fun r a => by
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' al a
    exact s g
  generalize minpoly K⟮t⟯ y = P at mo n0 r0 r
  have sp := IsAlgClosed.splits (P.map (algebraMap K⟮t⟯ Ω))
  have c : ∀ i ∈ Finset.range P.natDegree, V.valuation (P.coeff i : Ω) < 1 := fun i m => by
    have := nr_coef V (P.map (algebraMap K⟮t⟯ Ω)).roots (fun u o => r u (by rw [aeval_def, eval₂_eq_eval_map]; exact isRoot_of_mem_roots o)) i
    rwa [← sp.eq_prod_roots_of_monic (mo.map _), ← sp.natDegree_eq_card_roots, natDegree_map, coeff_sub, coeff_X_pow, if_neg (Finset.mem_range.1 m).ne, sub_zero, coeff_map] at this
  rw [aeval_eq_sum_range, Finset.sum_range_succ, mo.coeff_natDegree, one_smul, add_eq_zero_iff_eq_neg] at r0
  replace r0 : ∑ i ∈ Finset.range P.natDegree, (P.coeff i : Ω) * y ^ i = -y ^ P.natDegree := r0
  filter_upwards [(Finset.eventually_all _).2 fun i m => nr_rat ht h l (P.coeff i).2 (c i m) (pow_pos e (P.natDegree - i))] with x' a W w l
  have m : y ∈ W := by_contra fun n => by
    rw [← W.valuation_le_one_iff, not_le] at n
    have := W.valuation.map_sum_lt (s := Finset.range P.natDegree) (f := fun i => (P.coeff i : Ω) * y ^ i) (pow_ne_zero P.natDegree (zero_lt_one.trans n).ne') fun i m => by
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (a i m W w l).1)).trans_lt (pow_lt_pow_right₀ n (Finset.mem_range.1 m))
    rw [r0, Valuation.map_neg, map_pow] at this
    exact this.false
  refine ⟨m, by_contra fun n => ?_⟩
  rw [not_lt] at n
  obtain ⟨i, o, b⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty (Finset.nonempty_range_iff.2 n0.ne') fun i => vl (RingHom.id K) ((P.coeff i : Ω) * y ^ i) W
  rw [← placeValue_sum₂ _ t w _ fun i o => mul_mem (a i o W w l).1 (pow_mem m i), r0, placeValue_neg _ t w (pow_mem m _), placeValue_mul₅ _ t w (a i o W w l).1 (pow_mem m i), placeValue_pow₃ _ t w m, placeValue_pow₃ _ t w m,
    norm_neg, norm_mul, norm_pow, norm_pow, ← pow_sub_mul_pow _ (Finset.mem_range.1 o).le] at b
  exact (mul_lt_mul_of_pos_right ((a i o W w l).2.trans_le (pow_le_pow_left₀ e.le n _)) (pow_pos (e.trans_le n) i)).not_ge b
end ProPGrothendieck.ForallProSigmaSurfaceQuotients

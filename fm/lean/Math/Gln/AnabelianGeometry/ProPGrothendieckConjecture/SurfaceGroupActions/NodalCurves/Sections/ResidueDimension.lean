import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem gen_res_zero (V : Place k F) {f : F} (h : -1 ≤ formOrder₂ V f) : placeResidue V f = 0 ↔ 0 ≤ formOrder₂ V f := by
  refine ⟨fun h0 => ?_, resF_eq_zero_of_ordw_nonneg V⟩
  by_cases hf : f = 0
  · rw [hf, ordw_zero_eq_zero]
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have hd := dx_ne_zero_of_uniformiser V ht
  have ht0 := ht.1
  have ho : ord V (t * (f / dx k F t)) = 1 + formOrder₂ V f := by
    rw [ord_mul V ht0 (div_ne_zero hf hd), ord_unif V ht, ordw_eq_ord_div_dx_uniformizer V ht]
  obtain ⟨c, hc⟩ := exists_value_thm V (g := t * (f / dx k F t)) (by rw [mem_iff_ord]; omega)
  have h1 := resF_mul_dlog_uniformiser V ht hc
  have e : t * (f / dx k F t) * dx k F t / t = f := by field_simp
  rw [e, h0] at h1
  rw [← h1, map_zero, sub_zero, val_lt_one_iff] at hc
  rcases hc with hc | hc
  · exact absurd hc (mul_ne_zero ht0 (div_ne_zero hf hd))
  · omega

def negSumPlacesDivisor (S : Finset (Place k F)) : Dv k F := -∑ P ∈ S, Finsupp.single P 1

omit [CharZero k] [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F] in
theorem negSumPlacesDivisor_apply (S : Finset (Place k F)) (P : Place k F) : negSumPlacesDivisor S P = if P ∈ S then -1 else 0 := by
  unfold negSumPlacesDivisor
  rw [Finsupp.neg_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs <;> simp

theorem gen_mem (S : Finset (Place k F)) (f : F) :
    f ∈ FormSubspaceOfDivisor (negSumPlacesDivisor S) ↔ ∀ P, (if P ∈ S then -1 else 0) ≤ formOrder₂ P f := by
  rw [mem_formSubspaceOfDivisor_iff]
  simp only [negSumPlacesDivisor_apply]
  refine ⟨fun h P => h.elim (fun h => ?_) (fun h => h P), Or.inr⟩
  rw [h, ordw_zero_eq_zero]
  split_ifs <;> simp

theorem mem_zero_divisor_iff_ordw_nonneg (f : F) : f ∈ FormSubspaceOfDivisor (0 : Dv k F) ↔ ∀ P : Place k F, 0 ≤ formOrder₂ P f := by
  rw [mem_formSubspaceOfDivisor_iff]
  refine ⟨fun h P => h.elim (fun h => ?_) (fun h => h P), Or.inr⟩
  rw [h, ordw_zero_eq_zero]

theorem gen_sum_res (S : Finset (Place k F)) {f : F} (hf : f ∈ FormSubspaceOfDivisor (negSumPlacesDivisor S)) : ∑ P ∈ S, placeResidue P f = 0 := by
  rw [← finsum_placeResidue_eq_zero (k := k) f]
  refine (finsum_eq_sum_of_support_subset _ fun P hP => ?_).symm
  by_contra h
  have := (gen_mem S f).mp hf P
  rw [if_neg (show P ∉ S from h)] at this
  exact hP (resF_eq_zero_of_ordw_nonneg P this)

theorem gen_third (P Q : Place k F) : ∃ f ∈ FormSubspaceOfDivisor (negSumPlacesDivisor {P, Q}),
    ∀ R, placeResidue R f = (if P = R then 1 else 0) - (if Q = R then 1 else 0) := by
  by_cases hPQ : P = Q
  · exact ⟨0, Submodule.zero_mem _, fun R => by rw [hPQ, sub_self, resF_zero]⟩
  have hd : deg (negSumPlacesDivisor ({P, Q} : Finset (Place k F))) = -2 := by
    unfold negSumPlacesDivisor
    rw [deg_neg, Finset.sum_pair hPQ, deg_add, deg_single, deg_single]
    rfl
  have h1 := riemann_roch₂ (negSumPlacesDivisor ({P, Q} : Finset (Place k F)))
  rw [dim_riemannRoch_eq_zero_of_deg_neg (by omega), hd, dm_WW_eq_finrank_WS] at h1
  have h2 : ¬ FormSubspaceOfDivisor (negSumPlacesDivisor ({P, Q} : Finset (Place k F))) ≤ FormSubspaceOfDivisor 0 := fun h => by
    have := finiteDimensional_WS (0 : Dv k F)
    have h3 := Submodule.finrank_mono h
    rw [← dm_WW_eq_finrank_WS (0 : Dv k F)] at h3
    unfold gen at h1
    omega
  obtain ⟨f, hf, hf0⟩ := SetLike.not_le_iff_exists.mp h2
  have hs := gen_sum_res _ hf
  rw [Finset.sum_pair hPQ] at hs
  have hf' := (gen_mem _ f).mp hf
  have hz : ∀ R, P ≠ R → Q ≠ R → 0 ≤ formOrder₂ R f := fun R h h' => by
    have := hf' R
    rwa [if_neg (by simp [h.symm, h'.symm])] at this
  have hm : ∀ R : Place k F, -1 ≤ formOrder₂ R f := fun R => by
    have := hf' R
    split_ifs at this <;> omega
  have hP : placeResidue P f ≠ 0 := fun h => hf0 ((mem_zero_divisor_iff_ordw_nonneg f).mpr fun R => by
    by_cases a : P = R
    · exact (gen_res_zero R (hm R)).mp (a ▸ h)
    by_cases b : Q = R
    · rw [h, zero_add] at hs
      exact (gen_res_zero R (hm R)).mp (b ▸ hs)
    exact hz R a b)
  refine ⟨(placeResidue P f)⁻¹ • f, Submodule.smul_mem _ _ hf, fun R => ?_⟩
  rw [resF_smul_eq]
  by_cases a : P = R
  · subst a
    rw [if_pos rfl, if_neg (Ne.symm hPQ), inv_mul_cancel₀ hP, sub_zero]
  by_cases b : Q = R
  · subst b
    rw [if_pos rfl, if_neg a, eq_neg_of_add_eq_zero_right hs, mul_neg, inv_mul_cancel₀ hP, zero_sub]
  rw [if_neg a, if_neg b, resF_eq_zero_of_ordw_nonneg R (hz R a b)]
  simp

def genRes (V : Place k F) : F →ₗ[k] k where
  toFun := placeResidue V
  map_add' := resF_add_eq V
  map_smul' := resF_smul_eq V

theorem gen_exists (S : Finset (Place k F)) (a : Place k F → k) (ha : ∑ P ∈ S, a P = 0) :
    ∃ f ∈ FormSubspaceOfDivisor (negSumPlacesDivisor S), ∀ R ∈ S, placeResidue R f = a R := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨Q, hQ⟩
  · exact ⟨0, Submodule.zero_mem _, by simp⟩
  choose f hf hr using fun P => gen_third P Q
  refine ⟨∑ P ∈ S, a P • f P, Submodule.sum_mem _ fun P hP => Submodule.smul_mem _ _ ?_, fun R hR => ?_⟩
  · refine (gen_mem _ _).mpr fun R => le_trans ?_ ((gen_mem _ _).mp (hf P) R)
    by_cases h : R ∈ S
    · rw [if_pos h]
      split_ifs <;> simp
    · rw [if_neg h, if_neg]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> contradiction
  · change genRes R _ = _
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    change ∑ P ∈ S, a P * placeResidue R (f P) = _
    simp only [hr, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha, zero_mul, sub_zero]
    simp [hR]
end

theorem gen_pi {k ι : Type} [Field k] [Fintype ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    (p : ∀ i, Submodule k (M i)) [∀ i, FiniteDimensional k (p i)] :
    FiniteDimensional k (Submodule.pi Set.univ p) ∧
      Module.finrank k (Submodule.pi Set.univ p) = ∑ i, Module.finrank k (p i) := by
  let e : (∀ i, p i) ≃ₗ[k] Submodule.pi Set.univ p :=
    { toFun := fun x => ⟨fun i => x i, fun i _ => (x i).2⟩
      invFun := fun y i => ⟨y.1 i, y.2 i trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e.finiteDimensional, by rw [← e.finrank_eq, Module.finrank_pi_fintype]⟩
end ProPGrothendieck.NodalCurveReduction

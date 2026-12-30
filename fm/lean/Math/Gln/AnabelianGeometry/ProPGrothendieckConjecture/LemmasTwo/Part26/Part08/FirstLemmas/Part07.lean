import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IsLocalRing Polynomial Algebra
set_option backward.isDefEq.respectTransparency.types false in
theorem exists_valuationSubring_dominates_not_mem {F : Type} [Field F] (R : LocalSubring F) {x : F} (hx : ¬ IsIntegral R.toSubring x) :
    ∃ V : ValuationSubring F, R ≤ V.toLocalSubring ∧ x ∉ V := by
  obtain rfl | hx0 := eq_or_ne x 0
  · exact (hx isIntegral_zero).elim
  let := invertibleOfNonzero hx0
  let B := Algebra.adjoin R.toSubring {x⁻¹}
  let xinv : B.toSubring := ⟨x⁻¹, Algebra.subset_adjoin rfl⟩
  have : (maximalIdeal R.toSubring).map (algebraMap _ B) + .span {xinv} ≠ ⊤ := fun eq ↦ hx <|
    have ⟨p, hp, hpx⟩ := exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top _ _
      (maximalIdeal.isMaximal R.toSubring).ne_top eq
    have H : IsUnit p.leadingCoeff := of_not_not fun h ↦ by simpa using sub_mem h hp
    ⟨.C H.unit⁻¹.1 * p, by simp [Polynomial.Monic], by simpa using .inr hpx⟩
  have ⟨V, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B.toSubring) _ this
  refine ⟨V, ⟨fun r hr ↦ hV.1 (B.algebraMap_mem ⟨r, hr⟩),
    ((local_hom_TFAE _).out 4 1).mp fun r hr ↦ ?_⟩, (V.inv_mem_nonunits_iff.mp <|
      hV.2 ⟨_, le_add_self (α := Ideal B) (Ideal.subset_span rfl), rfl⟩).resolve_left hx0⟩
  rw [← V.image_maximalIdeal] at hV
  obtain ⟨⟨r, _⟩, hr, rfl⟩ := hV.2 ⟨_, le_self_add (α := Ideal B) (Ideal.mem_map_of_mem _ hr), rfl⟩
  exact hr
theorem minpoly_coeff_mem_valuationSubring₂ {k F : Type} [Field k] [Field F] [Algebra k F] (K : IntermediateField k F) (V0 : ValuationSubring F) (x : F)
    (h : ∀ V' : ValuationSubring F, (∀ a ∈ K, a ∈ V' ↔ a ∈ V0) → x ∈ V') (i : ℕ) :
    ((minpoly K x).coeff i : F) ∈ V0 := by
  let O : ValuationSubring K := V0.comap (algebraMap K F)
  let R : LocalSubring F := LocalSubring.map (algebraMap K F) O.toLocalSubring
  have hR : ∀ a : F, a ∈ R.toSubring ↔ a ∈ K ∧ a ∈ V0 := by
    intro a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.2, hb⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨a, h1⟩, h2, rfl⟩
  have hint : IsIntegral R.toSubring x := by
    by_contra hx
    obtain ⟨V', ⟨hle, hloc⟩, hxV⟩ := exists_valuationSubring_dominates_not_mem R hx
    refine hxV (h V' fun a ha => ⟨fun haV => ?_, fun ha0 => hle ((hR a).2 ⟨ha, ha0⟩)⟩)
    by_contra ha0
    have hinv : a⁻¹ ∈ V0 := (V0.mem_or_inv_mem a).resolve_left ha0
    have hinvR : a⁻¹ ∈ R.toSubring := (hR _).2 ⟨K.inv_mem ha, hinv⟩
    have ha00 : a ≠ 0 := fun e => ha0 (e ▸ V0.zero_mem)
    have hu : IsUnit (Subring.inclusion hle ⟨a⁻¹, hinvR⟩) :=
      isUnit_iff_exists_inv.mpr ⟨⟨a, haV⟩, Subtype.ext (inv_mul_cancel₀ ha00)⟩
    obtain ⟨⟨b, hb⟩, hb'⟩ := isUnit_iff_exists_inv.mp (hloc.1 _ hu)
    have hba : b = a := by
      have h3 : a⁻¹ * b = 1 := congrArg Subtype.val hb'
      field_simp at h3
      exact h3
    exact ha0 ((hR a).1 (hba ▸ hb)).2
  have hintS : IsIntegral O.toSubring x := by
    obtain ⟨q, hq, hq0⟩ := hint
    let g : O.toSubring →+* R.toSubring := (algebraMap K F).restrict O.toSubring R.toSubring (fun b hb => ⟨b, hb, rfl⟩)
    have hg : Function.Surjective g := by
      rintro ⟨_, b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
    obtain ⟨q', hq'⟩ := Polynomial.map_surjective g hg q
    obtain ⟨q'', h1, -, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := g) (p := q) ⟨q', hq'⟩ hq
    refine ⟨q'', h2, ?_⟩
    rw [← h1, Polynomial.eval₂_map] at hq0
    exact hq0
  have : IsFractionRing O.toSubring K := inferInstanceAs (IsFractionRing O K)
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' K hintS
  rw [e, Polynomial.coeff_map]
  exact ((minpoly O.toSubring x).coeff i).2
theorem abs_coeff_prod_X_sub_C_le_pow {C : Type} [Field C] (N : AbsoluteValue C ℝ) (hN : IsNonarchimedean N) (ρ : ℝ) (s : Multiset C)
    (h : ∀ β ∈ s, N β ≤ ρ) (i : ℕ) : N ((s.map fun a => X - Polynomial.C a).prod.coeff i) ≤ ρ ^ (s.card - i) := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.zero_sub, pow_zero, coeff_one]
    split_ifs
    · simp
    · simp
  | cons β s ih =>
    have hβ := h β (Multiset.mem_cons_self β s)
    have hρ : 0 ≤ ρ := (N.nonneg β).trans hβ
    have ih' := fun i => ih (fun γ hγ => h γ (Multiset.mem_cons_of_mem hγ)) i
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    obtain ⟨q, hq⟩ : ∃ q, q = (s.map fun a => X - Polynomial.C a).prod := ⟨_, rfl⟩
    rw [← hq] at ih' ⊢
    cases i with
    | zero =>
      rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_mul, N.map_neg, N.map_mul, Nat.sub_zero,
        pow_succ']
      exact mul_le_mul hβ (by simpa using ih' 0) (N.nonneg _) hρ
    | succ i =>
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, Nat.add_sub_add_right]
      have h1 := hN (q.coeff i) (-(β * q.coeff (i + 1)))
      rw [← sub_eq_add_neg, N.map_neg, N.map_mul] at h1
      refine h1.trans (max_le (ih' i) ?_)
      by_cases hi : i + 1 ≤ s.card
      · calc N β * N (q.coeff (i + 1)) ≤ ρ * ρ ^ (s.card - (i + 1)) := mul_le_mul hβ (ih' (i + 1)) (N.nonneg _) hρ
          _ = ρ ^ (s.card - i) := by
            rw [← pow_succ']
            congr 1
            omega
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [hq, natDegree_multiset_prod_X_sub_C_eq_card]; omega), N.map_zero, mul_zero]
        exact pow_nonneg hρ _
theorem abs_minpoly_coeff_le_of_conjugate_values {k F : Type} [Field k] [Field F] [Algebra k F] (K : IntermediateField k F) [Algebra.IsAlgebraic K F]
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (hnt : ∃ a ∈ K, a ≠ 0 ∧ w a ≠ 1) (x : F) :
    ∃ W : Multiset (AbsoluteValue F ℝ), W.card = (minpoly K x).natDegree ∧
      (∀ w' ∈ W, IsNonarchimedean w' ∧ ∀ a ∈ K, w' a = w a) ∧
      w ((minpoly K x).coeff 0) = (W.map fun w' => w' x).prod ∧
      ∀ ρ : ℝ, (∀ w' ∈ W, w' x ≤ ρ) → ∀ i, w ((minpoly K x).coeff i) ≤ ρ ^ ((minpoly K x).natDegree - i) := by
  classical
  let v : AbsoluteValue K ℝ := w.comp (algebraMap K F).injective
  have hu0 : IsUltrametricDist (WithAbs v) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (fun a b => hw _ _)
  have hu : IsUltrametricDist v.Completion := ⟨fun a b c => UniformSpace.Completion.induction_on₃ a b c
    (isClosed_le (by fun_prop) (by fun_prop)) (fun a b c => by
      simp only [UniformSpace.Completion.dist_eq]
      exact dist_triangle_max a b c)⟩
  obtain ⟨a0, ha0K, ha0, ha1⟩ := hnt
  have hnorm : ∀ a : K, ‖((WithAbs.toAbs v a : WithAbs v) : v.Completion)‖ = w a := fun a =>
    UniformSpace.Completion.norm_coe _
  have hne : ∃ z : v.Completion, z ≠ 0 ∧ ‖z‖ ≠ 1 :=
    ⟨((WithAbs.toAbs v ⟨a0, ha0K⟩ : WithAbs v) : v.Completion),
      norm_ne_zero_iff.1 (by rw [hnorm]; exact (w.ne_zero_iff).2 ha0), by rw [hnorm]; exact ha1⟩
  let _ : NontriviallyNormedField v.Completion := NontriviallyNormedField.ofNormNeOne hne
  let j : K →+* AlgebraicClosure v.Completion := (algebraMap v.Completion (AlgebraicClosure v.Completion)).comp
    ((UniformSpace.Completion.coeRingHom).comp (WithAbs.equiv v).symm.toRingHom)
  let _ : Algebra K (AlgebraicClosure v.Completion) := j.toAlgebra
  let N0 := spectralMulAlgNorm v.Completion (AlgebraicClosure v.Completion)
  let N : AbsoluteValue (AlgebraicClosure v.Completion) ℝ :=
    { toFun := N0, map_mul' := map_mul N0, nonneg' := apply_nonneg N0, eq_zero' := fun y => map_eq_zero_iff_eq_zero N0,
      add_le' := map_add_le_add N0 }
  have hN : IsNonarchimedean N := isNonarchimedean_spectralNorm (K := v.Completion) (L := AlgebraicClosure v.Completion)
  have hNj : ∀ a : K, N (j a) = w a := fun a => by
    show spectralNorm v.Completion (AlgebraicClosure v.Completion) (algebraMap v.Completion _ _) = _
    rw [spectralNorm_extends]
    exact hnorm a
  have hspl : ∀ s : F, IsIntegral K s ∧ ((minpoly K s).map (algebraMap K (AlgebraicClosure v.Completion))).Splits :=
    fun s => ⟨(Algebra.IsAlgebraic.isAlgebraic s).isIntegral, IsAlgClosed.splits _⟩
  let fW : AlgebraicClosure v.Completion → AbsoluteValue F ℝ := fun β =>
    if h : ∃ σ : F →ₐ[K] AlgebraicClosure v.Completion, σ x = β then
      N.comp (f := (Classical.choose h).toRingHom) (Classical.choose h).toRingHom.injective else w
  have hfW1 : ∀ β, IsNonarchimedean (fW β) ∧ ∀ a ∈ K, fW β a = w a := by
    intro β
    by_cases h : ∃ σ : F →ₐ[K] AlgebraicClosure v.Completion, σ x = β
    · simp only [fW, dif_pos h]
      refine ⟨fun a b => ?_, fun a ha => ?_⟩
      · show N (Classical.choose h (a + b)) ≤ max (N (Classical.choose h a)) (N (Classical.choose h b))
        rw [map_add]
        exact hN _ _
      · show N (Classical.choose h a) = w a
        exact (congrArg N ((Classical.choose h).commutes ⟨a, ha⟩)).trans (hNj ⟨a, ha⟩)
    · have e : fW β = w := dif_neg h
      rw [e]
      exact ⟨hw, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (minpoly K x).map (algebraMap K (AlgebraicClosure v.Completion)) := ⟨_, rfl⟩
  have hPs : P.Splits := IsAlgClosed.splits _
  have hPm : P.Monic := hP ▸ (minpoly.monic (hspl x).1).map _
  have hfW2 : ∀ β ∈ P.roots, fW β x = N β := by
    intro β hβ
    have h0 : aeval β (minpoly K x) = 0 := by
      have h1 := (mem_roots hPm.ne_zero).1 hβ
      rwa [IsRoot.def, hP, eval_map_algebraMap] at h1
    have h : ∃ σ : F →ₐ[K] AlgebraicClosure v.Completion, σ x = β :=
      IntermediateField.exists_algHom_of_splits_of_aeval hspl h0
    simp only [fW, dif_pos h]
    show N (Classical.choose h x) = N β
    rw [Classical.choose_spec h]
  have hcoef : ∀ i, w ((minpoly K x).coeff i) = N (P.coeff i) := fun i => by
    rw [hP, coeff_map]
    exact (hNj _).symm
  have hprod : P = (P.roots.map fun a => X - Polynomial.C a).prod := hPs.eq_prod_roots_of_monic hPm
  have hcard : P.roots.card = (minpoly K x).natDegree := by
    rw [← hPs.natDegree_eq_card_roots, hP, natDegree_map]
  refine ⟨P.roots.map fW, by rw [Multiset.card_map, hcard], ?_, ?_, ?_⟩
  · intro w' hw'
    obtain ⟨β, -, rfl⟩ := Multiset.mem_map.1 hw'
    exact hfW1 β
  · rw [hcoef, hPs.coeff_zero_eq_prod_roots_of_monic hPm, Multiset.map_map, N.map_mul, map_pow, N.map_neg, N.map_one,
      one_pow, one_mul, map_multiset_prod]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun β hβ => (hfW2 β hβ).symm)
  · intro ρ hρ i
    rw [hcoef, ← hcard]
    conv_lhs => rw [hprod]
    exact abs_coeff_prod_X_sub_C_le_pow N hN ρ _ (fun β hβ => by
      rw [← hfW2 β hβ]
      exact hρ _ (Multiset.mem_map_of_mem fW hβ)) i
end ProPGrothendieck.MotivicMarkedExtensions.T1.H

import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SizeInTower

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
variable {N : ℕ}

theorem norm_root_le_one_add_of_monic {q : Polynomial ℂ} (hq : q.Monic) {z : ℂ} (hz : q.IsRoot z) {B : ℝ}
    (hB : ∀ i, ‖q.coeff i‖ ≤ B) : ‖z‖ ≤ 1 + B := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have h1 := hz.norm_lt_cauchyBound hq.ne_zero
  have hs : (Finset.range q.natDegree).sup (fun i => ‖q.coeff i‖₊) ≤ ⟨B, hB0⟩ :=
    Finset.sup_le fun i _ => NNReal.coe_le_coe.1 (by show (‖q.coeff i‖₊ : ℝ) ≤ B; rw [coe_nnnorm]; exact hB i)
  have h2 : Polynomial.cauchyBound q ≤ ⟨B, hB0⟩ + 1 := by
    unfold Polynomial.cauchyBound
    rw [hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add hs le_rfl
  have h3 := NNReal.coe_le_coe.2 (h1.le.trans h2)
  rw [coe_nnnorm] at h3
  have h4 : ‖z‖ ≤ B + 1 := h3.trans_eq rfl
  linarith

theorem norm_coeff_le_sum_norm_coeff (q : Polynomial ℂ) (i : ℕ) :
    ‖q.coeff i‖ ≤ ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖ := by
  by_cases hi : i ≤ q.natDegree
  · exact Finset.single_le_sum (f := fun j => ‖q.coeff j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi), norm_zero]
    exact Finset.sum_nonneg fun j _ => norm_nonneg _

theorem exists_norm_root_le_pow_of_monic {q : Polynomial ℂ} (hq : q.Monic) : ∃ e : ℕ, ∀ z, q.IsRoot z → ∀ X : ℝ, 2 ≤ X → ‖z‖ ≤ X ^ e := by
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (1 + ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖) one_lt_two
  refine ⟨e, fun z hz X hX => ?_⟩
  calc ‖z‖ ≤ 1 + ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖ := norm_root_le_one_add_of_monic hq hz (norm_coeff_le_sum_norm_coeff q)
    _ ≤ 2 ^ e := he.le
    _ ≤ X ^ e := pow_le_pow_left₀ (by norm_num) hX e

theorem polynomialSubring_uniform_polynomial_growth (h : Std Φ K l) {f : BaseFunction Φ} (hf : f ∈ Pol Φ K) : ∃ M : ℕ, ∀ (S : Subring (BaseFunction Φ)) (hS : Pol Φ K ≤ S)
    (hy : ∀ i, yy Φ i ∈ S) (φ : S →+* ℂ), ‖φ ⟨f, hS hf⟩‖ ≤ (2 + ‖fun i => φ ⟨_, hy i⟩‖) ^ M := by
  refine Subring.closure_induction (p := fun f hf => ∃ M : ℕ, ∀ (S : Subring (BaseFunction Φ)) (hS : Pol Φ K ≤ S)
    (hy : ∀ i, yy Φ i ∈ S) (φ : S →+* ℂ), ‖φ ⟨f, hS hf⟩‖ ≤ (2 + ‖fun i => φ ⟨_, hy i⟩‖) ^ M) ?_ ?_ ?_ ?_ ?_ ?_ hf
  · rintro x (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨p, pm, hp⟩ := ((mem_localizedIntegers_one_iff (K := K)).1 hc).2
      obtain ⟨e, he⟩ := exists_norm_root_le_pow_of_monic (pm.map (algebraMap ℤ ℂ))
      refine ⟨e, fun S hS hy φ => he _ ?_ _ (by linarith [norm_nonneg (fun i => φ ⟨_, hy i⟩)])⟩
      let j : IntegersAwayFrom₂ K 1 →+* ℂ := φ.comp (((cst Φ).comp (IntegersAwayFrom₂ K 1).subtype).codRestrict S fun x =>
        hS (Subring.subset_closure (.inl ⟨x.1, x.2, rfl⟩)))
      have h0 : Polynomial.aeval (⟨c, hc⟩ : IntegersAwayFrom₂ K 1) p = 0 := by
        apply Subtype.val_injective
        rw [ZeroMemClass.coe_zero, show ((Polynomial.aeval (⟨c, hc⟩ : IntegersAwayFrom₂ K 1) p : IntegersAwayFrom₂ K 1) : ℂ) =
          (IntegersAwayFrom₂ K 1).subtype.toIntAlgHom (Polynomial.aeval (⟨c, hc⟩ : IntegersAwayFrom₂ K 1) p) from rfl,
          ← Polynomial.aeval_algHom_apply, Polynomial.aeval_def]
        exact hp
      have h1 : Polynomial.aeval (j ⟨c, hc⟩) p = 0 := by
        rw [show j ⟨c, hc⟩ = j.toIntAlgHom ⟨c, hc⟩ from rfl, Polynomial.aeval_algHom_apply, h0, map_zero]
      rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact h1
    · refine ⟨1, fun S hS hy φ => ?_⟩
      rw [pow_one]
      have := norm_le_pi_norm (fun i => φ ⟨_, hy i⟩) i
      linarith
  · exact ⟨0, fun S hS hy φ => by
      rw [show (⟨0, hS (zero_mem _)⟩ : S) = 0 from rfl, map_zero, norm_zero]; positivity⟩
  · exact ⟨0, fun S hS hy φ => by
      rw [show (⟨1, hS (one_mem _)⟩ : S) = 1 from rfl, map_one, norm_one, pow_zero]⟩
  · rintro x y hx hy ⟨M, hM⟩ ⟨M', hM'⟩
    refine ⟨max M M' + 1, fun S hS hy' φ => ?_⟩
    set X := 2 + ‖fun i => φ ⟨_, hy' i⟩‖
    have hX : 2 ≤ X := by simp only [X]; linarith [norm_nonneg (fun i => φ ⟨_, hy' i⟩)]
    have e1 := (hM S hS hy' φ).trans (pow_le_pow_right₀ (by linarith) (le_max_left M M'))
    have e2 := (hM' S hS hy' φ).trans (pow_le_pow_right₀ (by linarith) (le_max_right M M'))
    have e3 : 0 ≤ X ^ max M M' := by positivity
    rw [show (⟨x + y, hS (add_mem hx hy)⟩ : S) = ⟨x, hS hx⟩ + ⟨y, hS hy⟩ from rfl, map_add, pow_succ]
    calc _ ≤ ‖φ ⟨x, hS hx⟩‖ + ‖φ ⟨y, hS hy⟩‖ := norm_add_le _ _
      _ ≤ X ^ max M M' * 2 := by linarith
      _ ≤ _ := by gcongr
  · rintro x hx ⟨M, hM⟩
    exact ⟨M, fun S hS hy φ => by
      rw [show (⟨-x, hS (neg_mem hx)⟩ : S) = -⟨x, hS hx⟩ from rfl, map_neg, norm_neg]; exact hM S hS hy φ⟩
  · rintro x y hx hy ⟨M, hM⟩ ⟨M', hM'⟩
    refine ⟨M + M', fun S hS hy' φ => ?_⟩
    rw [show (⟨x * y, hS (mul_mem hx hy)⟩ : S) = ⟨x, hS hx⟩ * ⟨y, hS hy⟩ from rfl, map_mul, norm_mul, pow_add]
    exact mul_le_mul (hM S hS hy' φ) (hM' S hS hy' φ) (norm_nonneg _) (by positivity)

theorem int_growth (h : Std Φ K l) {f : BaseFunction Φ} (hf : IsIntegral (Pol Φ K) f) : ∃ M : ℕ, ∀ (S : Subring (BaseFunction Φ)) (hS : Pol Φ K ≤ S)
    (hf : f ∈ S) (hy : ∀ i, yy Φ i ∈ S) (φ : S →+* ℂ), ‖φ ⟨f, hf⟩‖ ≤ (2 + ‖fun i => φ ⟨_, hy i⟩‖) ^ M := by
  obtain ⟨p, pm, hp⟩ := hf
  choose Mi hMi using fun i => polynomialSubring_uniform_polynomial_growth h (p.coeff i).2
  set M := ∑ i ∈ Finset.range (p.natDegree + 1), Mi i
  refine ⟨M + 1, fun S hS hfS hy φ => ?_⟩
  set X := 2 + ‖fun i => φ ⟨_, hy i⟩‖
  have hX : 2 ≤ X := by simp only [X]; linarith [norm_nonneg (fun i => φ ⟨_, hy i⟩)]
  have hroot : (p.map (φ.comp (Subring.inclusion hS))).IsRoot (φ ⟨f, hfS⟩) := by
    have e0 : p.eval₂ (Subring.inclusion hS) (⟨f, hfS⟩ : S) = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero, show ((p.eval₂ (Subring.inclusion hS) (⟨f, hfS⟩ : S) : S) : BaseFunction Φ) =
        S.subtype (p.eval₂ (Subring.inclusion hS) (⟨f, hfS⟩ : S)) from rfl, Polynomial.hom_eval₂]
      exact hp
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂, e0, map_zero]
  have hc : ∀ i, ‖(p.map (φ.comp (Subring.inclusion hS))).coeff i‖ ≤ X ^ M := by
    intro i
    rw [Polynomial.coeff_map]
    by_cases hi : i ≤ p.natDegree
    · refine (hMi i S hS hy φ).trans (pow_le_pow_right₀ (by linarith) ?_)
      exact Finset.single_le_sum (f := Mi) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi), map_zero, norm_zero]; positivity
  have := norm_root_le_one_add_of_monic (pm.map _) hroot hc
  have e4 : 1 ≤ X ^ M := one_le_pow₀ (by linarith)
  calc _ ≤ 1 + X ^ M := this
    _ ≤ X ^ M * 2 := by linarith
    _ ≤ X ^ (M + 1) := by rw [pow_succ]; gcongr

theorem denominator_mem_polynomialFunctions (h : Std Φ K l) : bd Φ ∈ Pol Φ K := by
  obtain ⟨D', hD', -⟩ := bd_pol h
  rw [← pol_range (Φ := Φ) (K := K)]
  exact ⟨_, hD'⟩

theorem exists_denominator_pow_mul_mem_integralClosure (h : Std Φ K l) {c : BaseFunction Φ} (hc : c ∈ RegK Φ K) :
    ∃ s, ∀ s' ≥ s, bd Φ ^ s' * c ∈ integralClosure (Pol Φ K) (BaseFunction Φ) := by
  obtain ⟨k, C, A, w, hA, hA0, -⟩ := a_root h
  obtain ⟨s, Q, hQ⟩ := reg_clear h k hc
  have hbd : bd Φ ∈ integralClosure (Pol Φ K) (BaseFunction Φ) :=
    isIntegral_algebraMap (x := (⟨bd Φ, denominator_mem_polynomialFunctions h⟩ : Pol Φ K))
  refine ⟨s, fun s' hs' => ?_⟩
  have e : bd Φ ^ s' * c = bd Φ ^ (s' - s) * (bd Φ ^ s * c) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hs']
  rw [e, hQ]
  refine mul_mem (pow_mem hbd _) (Algebra.adjoin_le ?_ (Polynomial.aeval_mem_adjoin_singleton _ _))
  exact Set.singleton_subset_iff.2 ((mem_integralClosure_iff _ _).2 ⟨A, hA, hA0⟩)

theorem int_clear (h : Std Φ K l) {f : BaseFunction Φ} (hf : IsIntegral (RegK Φ K) f) : ∃ s : ℕ, IsIntegral (Pol Φ K) (bd Φ ^ s * f) := by
  obtain ⟨p, pm, hp⟩ := hf
  choose si hsi using fun i => exists_denominator_pow_mul_mem_integralClosure h (p.coeff i).2
  set S0 := ∑ i ∈ Finset.range p.natDegree, si i
  have hbR : bd Φ ∈ RegK Φ K := pol_le (denominator_mem_polynomialFunctions h)
  set r : RegK Φ K := ⟨bd Φ, hbR⟩ ^ S0
  have hr : algebraMap (RegK Φ K) (BaseFunction Φ) r = bd Φ ^ S0 := by rw [map_pow]; rfl
  have h0 := Polynomial.scaleRoots_aeval_eq_zero (r := r) (a := f) (p := p) (by rw [Polynomial.aeval_def]; exact hp)
  rw [hr] at h0
  have hl : (p.scaleRoots r).map (algebraMap (RegK Φ K) (BaseFunction Φ)) ∈
      Polynomial.lifts (algebraMap (integralClosure (Pol Φ K) (BaseFunction Φ)) (BaseFunction Φ)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots]
    refine ⟨⟨algebraMap (RegK Φ K) (BaseFunction Φ) (p.coeff i * r ^ (p.natDegree - i)), ?_⟩, rfl⟩
    by_cases hi : i < p.natDegree
    · have e : algebraMap (RegK Φ K) (BaseFunction Φ) (p.coeff i * r ^ (p.natDegree - i)) =
          bd Φ ^ (S0 * (p.natDegree - i)) * (p.coeff i).1 := by
        rw [map_mul, map_pow, hr, ← pow_mul]; exact mul_comm _ _
      rw [e]
      apply hsi i
      calc si i ≤ S0 := Finset.single_le_sum (f := si) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
        _ ≤ S0 * (p.natDegree - i) := Nat.le_mul_of_pos_right _ (by omega)
    · rw [Nat.sub_eq_zero_of_le (not_lt.1 hi), pow_zero, mul_one]
      rcases (not_lt.1 hi).eq_or_lt with e | e
      · rw [← e, pm.coeff_natDegree, map_one]; exact one_mem _
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt e, map_zero]; exact zero_mem _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (((Polynomial.monic_scaleRoots_iff r).2 pm).map _)
  refine ⟨S0, isIntegral_trans (A := integralClosure (Pol Φ K) (BaseFunction Φ)) _ ⟨q, hqm, ?_⟩⟩
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact h0

theorem sz_int (h : Std Φ K l) {f : BaseFunction Φ} (hf : IsIntegral (RegK Φ K) f) :
    ∃ s, ∀ N (X : Tow Φ K N) (hf : f ∈ X.S), X.HasIntegralSize s ⟨f, hf⟩ := by
  obtain ⟨s0, hs0⟩ := int_clear h hf
  obtain ⟨M, hM⟩ := int_growth h hs0
  obtain ⟨D', hD', hDb⟩ := bd_pol h
  have hbP := denominator_mem_polynomialFunctions h
  have hbI : IsIntegral (Pol Φ K) (bd Φ) := isIntegral_algebraMap (x := (⟨bd Φ, hbP⟩ : Pol Φ K))
  refine ⟨s0 + M, fun N X hfX => ?_⟩
  have hPS : Pol Φ K ≤ X.S := pol_le.trans X.le
  have hbS : bd Φ ∈ X.S := hPS hbP
  have hgS : bd Φ ^ s0 * f ∈ X.S := mul_mem (pow_mem hbS _) hfX
  have hhS : bd Φ ^ (s0 + M) * f ∈ X.S := mul_mem (pow_mem hbS _) hfX
  refine ⟨⟨bd Φ ^ (s0 + M) * f, hhS⟩, rfl, ?_, fun φ => ?_⟩
  · show IsIntegral _ (bd Φ ^ (s0 + M) * f)
    rw [pow_add, mul_comm (bd Φ ^ s0), mul_assoc]; exact (hbI.pow M).mul hs0
  · set B := 2 + ‖fun i => φ (X.y i)‖
    have hB : 2 ≤ B := by simp only [B]; linarith [norm_nonneg (fun i => φ (X.y i))]
    let j : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1) →+* ℂ :=
      φ.comp ((pol Φ K).codRestrict X.S fun x => hPS (pol_range (Φ := Φ) (K := K) ▸ ⟨x, rfl⟩))
    have hjX : (fun i => j (MvPolynomial.X i)) = fun i => φ (X.y i) := by
      funext i; exact congrArg φ (Subtype.ext (MvPolynomial.eval₂Hom_X' _ _ i))
    have hjb : j (Φ.b * D') = φ ⟨bd Φ, hbS⟩ := congrArg φ (Subtype.ext hD')
    have hj := hDb j
    rw [hjb, hjX] at hj
    have e : (⟨bd Φ ^ (s0 + M) * f, hhS⟩ : X.S) = ⟨bd Φ, hbS⟩ ^ M * ⟨bd Φ ^ s0 * f, hgS⟩ := by
      apply Subtype.ext
      push_cast
      ring
    have hexp : (cc Φ ^ 2 - 1) * M + M ≤ (cc Φ ^ 2 + 1) * (s0 + M) := by
      have := Nat.sub_le (cc Φ ^ 2) 1
      nlinarith
    rw [e, map_mul, map_pow, norm_mul, norm_pow]
    calc _ ≤ (B ^ (cc Φ ^ 2 - 1)) ^ M * B ^ M :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hj M) (hM X.S hPS hgS (fun i => (X.y i).2) φ)
            (norm_nonneg _) (by positivity)
      _ = B ^ ((cc Φ ^ 2 - 1) * M + M) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hexp

theorem coe_foldr_tower_deriv (X : Tow Φ K N) (L : List (Fin n)) (f : X.S) :
    (L.foldr (fun ν => X.D (Finsupp.single ν 1)) f).1 = L.foldr (fun ν => dy Φ (Finsupp.single ν 1)) f.1 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldr_cons]
    show dy Φ _ _ = _
    rw [ih]

theorem nice_reg (h : Std Φ K l) {f : BaseFunction Φ} (hf : f ∈ RegK Φ K) : ∃ s, ∀ N (X : Tow Φ K N), X.Nice s s ⟨f, X.le hf⟩ := by
  obtain ⟨m, w, P, hw1, hwR, hwD⟩ := reg_sys h (J := Unit) (fun _ => f) (fun _ => hf)
  have hw1' : w (.inl ()) = f := hw1 ()
  obtain ⟨C, hC⟩ := poly_rec P
  choose sa hsa using fun a =>
    sz_int h (isIntegral_algebraMap (x := (⟨w a, hwR a⟩ : RegK Φ K)) : IsIntegral (RegK Φ K) (w a))
  refine ⟨(∑ a, sa a) + (∑ a, sa a) * C + C, fun N X β => ?_⟩
  obtain ⟨w', hw'⟩ : ∃ w' : Unit ⊕ Fin m → X.S, ∀ a, (w' a).1 = w a := ⟨fun a => ⟨w a, X.le (hwR a)⟩, fun _ => rfl⟩
  obtain ⟨Q, hQd, hQl, hQ⟩ := hC β.toMultiset.toList (.inl ())
  have hval : ∀ Q : MvPolynomial (Unit ⊕ Fin m) ℤ, (MvPolynomial.aeval w' Q).1 = MvPolynomial.aeval w Q := fun Q => by
    have := MvPolynomial.map_aeval w' X.S.subtype Q
    rw [RingHom.ext_int (X.S.subtype.comp (algebraMap ℤ X.S)) (algebraMap ℤ (BaseFunction Φ)),
      show (fun i => X.S.subtype (w' i)) = w from funext hw'] at this
    exact this
  have hfold : β.toMultiset.toList.foldr (fun ν => X.D (Finsupp.single ν 1)) (w' (.inl ())) = MvPolynomial.aeval w' Q := by
    refine hQ X.S ⊤ (fun ν => X.D (Finsupp.single ν 1)) w' (fun _ => Subring.mem_top _)
      (fun k f _ f' _ => ⟨Tow.D_add X h.fam _ f f', ?_⟩) (fun k a => ?_)
    · rw [Tow.D_mul X h.fam]
      simp [Finsupp.antidiagonal_single, Finset.Nat.sum_antidiagonal_succ, Tow.D_zero X h.fam]
      ring
    · apply Subtype.ext
      rw [hval]
      show dy Φ _ (w' a).1 = _
      rw [hw' a]
      exact hwD k a
  have hDβ : X.D β ⟨f, X.le hf⟩ = MvPolynomial.aeval w' Q := by
    rw [← hfold]
    apply Subtype.ext
    rw [coe_foldr_tower_deriv, hw' (.inl ()), hw1']
    exact coordDeriv_eq_foldr_single h.fam β (X.an' h.fam (X.le hf))
  have hw's : ∀ a, X.HasIntegralSize (∑ a, sa a) (w' a) := fun a => by
    have e : w' a = ⟨w a, X.le (hwR a)⟩ := Subtype.ext (hw' a)
    rw [e]
    exact (X.isSz h).mono (hsa a N X _) (Finset.single_le_sum (f := sa) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  have hsz := (X.isSz h).aeval w' hw's Q hQd hQl
  have hL : β.toMultiset.toList.length = β.degree := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]; rfl
  rw [hL] at hsz
  rw [hDβ]
  refine (X.isSz h).mono hsz ?_
  have hlg : 1 ≤ Nat.log 2 (β.degree + 2) := Nat.log_pos one_lt_two (by omega)
  set s0 := ∑ a, sa a
  set d := β.degree
  set lg := Nat.log 2 (d + 2)
  nlinarith [Nat.mul_le_mul_left (s0 * C * d) hlg, Nat.zero_le (s0 * d * lg), Nat.zero_le (s0 * C), Nat.zero_le (C * d * lg)]

end MumfordTateTateForms.LG

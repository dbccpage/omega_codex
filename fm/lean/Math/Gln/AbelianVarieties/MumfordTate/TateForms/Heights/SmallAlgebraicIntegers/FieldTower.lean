import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

open scoped Pointwise

theorem small_mul₂ {H H' : ℝ} {x y : ℂ} (hx : IsSmallAlgebraicInteger H x) (hy : IsSmallAlgebraicInteger H' y) : IsSmallAlgebraicInteger (H * H') (x * y) := by
  refine ⟨hx.1.mul hy.1, fun σ => ?_⟩
  rw [map_mul, norm_mul]
  exact mul_le_mul (hx.2 σ) (hy.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (hx.2 σ))

theorem small_pow₂ {H : ℝ} {x : ℂ} (hx : IsSmallAlgebraicInteger H x) (e : ℕ) : IsSmallAlgebraicInteger (H ^ e) (x ^ e) := by
  refine ⟨hx.1.pow e, fun σ => ?_⟩
  rw [map_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx.2 σ) e

theorem small_mono₂ {H H' : ℝ} {x : ℂ} (hx : IsSmallAlgebraicInteger H x) (h : H ≤ H') : IsSmallAlgebraicInteger H' x :=
  ⟨hx.1, fun σ => (hx.2 σ).trans h⟩

theorem lmB2_conj_bound {z : ℂ} (hz : IsIntegral ℤ z) :
    ∃ M : ℝ, ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ M := by
  obtain ⟨p, hpm, hp⟩ := hz
  have hp0 : p ≠ 0 := hpm.ne_zero
  obtain ⟨M, hM⟩ := ((p.rootSet_finite ℂ).image (fun y : ℂ => ‖y‖)).bddAbove
  refine ⟨M, fun σ => hM ⟨σ z, ?_, rfl⟩⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨hp0, ?_⟩
  have h1 : Polynomial.aeval z p = 0 := by rw [Polynomial.aeval_def]; exact hp
  have h2 := Polynomial.aeval_algHom_apply ((σ : ℂ →+* ℂ).toIntAlgHom) z p
  rw [h1, map_zero] at h2
  exact h2

theorem lmB2_basis [NumberField K] : ∃ (s : Set K) (C₀ : ℝ), 1 ≤ C₀ ∧
    Submodule.span ℚ s = ⊤ ∧ s.Finite ∧ ∀ b ∈ s, IsSmallAlgebraicInteger C₀ (b : ℂ) := by
  classical
  let B := NumberField.integralBasis K
  have hint : ∀ i, IsIntegral ℤ ((B i : K) : ℂ) := by
    intro i
    have h := NumberField.RingOfIntegers.isIntegral_coe (NumberField.RingOfIntegers.basis K i)
    rw [← NumberField.integralBasis_apply] at h
    exact h.map ((K.val : K →+* ℂ).toIntAlgHom)
  choose M hM using fun i => lmB2_conj_bound (hint i)
  refine ⟨Set.range B, 1 + ∑ i, |M i|, ?_, B.span_eq, Set.finite_range _, ?_⟩
  · have : 0 ≤ ∑ i, |M i| := Finset.sum_nonneg (fun i _ => abs_nonneg (M i))
    linarith
  · rintro _ ⟨i, rfl⟩
    refine ⟨hint i, fun σ => ?_⟩
    have h1 := hM i σ
    have h2 : |M i| ≤ ∑ j, |M j| :=
      Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i)
    have h3 := le_abs_self (M i)
    linarith

theorem lmB2_countable {T : Set ℂ} (hT : T.Finite) {A : Set ℂ}
    (h : A ⊆ Submodule.span ℚ T) : A.Countable := by
  haveI : Countable T := hT.countable.to_subtype
  have : Countable (Submodule.span ℚ (Set.range (Subtype.val : T → ℂ))) := inferInstance
  rw [Subtype.range_coe] at this
  exact (Set.countable_coe_iff.mp this).mono h

theorem lmB2_step (s : Set K) (hs : Submodule.span ℚ s = ⊤) (hsf : s.Finite)
    (m C : ℕ) (H : ℝ) (w : Fin m → ℂ) (hH : 1 ≤ H) (hw : ∀ j, IsSmallAlgebraicInteger H (w j))
    (horb : ∀ j, ∃ S : Finset ℂ, S.card ≤ C ∧
      ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ i < j, γ (w i) = w i) → γ (w j) ∈ S) :
    ∀ k ≤ m, ∃ P : Finset ℂ, P.card ≤ C ^ k ∧
      (∀ p ∈ P, p ∈ IntermediateField.adjoin K (w '' {i | (i : ℕ) < k}) ∧ IsSmallAlgebraicInteger (H ^ (C * k)) p) ∧
      ∀ x ∈ IntermediateField.adjoin K (w '' {i | (i : ℕ) < k}),
        x ∈ Submodule.span K (P : Set ℂ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨{1}, by simp, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      refine ⟨one_mem _, ?_⟩
      simp only [Nat.mul_zero, pow_zero]
      exact ⟨isIntegral_one, fun σ => by simp⟩
    · intro x hx
      have he : w '' {i : Fin m | (i : ℕ) < 0} = ∅ := by
        ext y; simp
      rw [he, IntermediateField.adjoin_empty, IntermediateField.mem_bot] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [Finset.coe_singleton, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  | succ k ih =>
    intro hk
    obtain ⟨P, hPc, hPm, hPs⟩ := ih (by omega)
    set A := IntermediateField.adjoin K (w '' {i | (i : ℕ) < k}) with hA
    let j : Fin m := ⟨k, by omega⟩
    have hAsp : (A : Set ℂ) ⊆ Submodule.span ℚ (s • (P : Set ℂ)) := by
      intro x hx
      rw [Submodule.span_smul_of_span_eq_top hs]
      exact hPs x hx
    haveI : Countable A := Set.countable_coe_iff.mpr
      (lmB2_countable (hsf.smul P.finite_toSet) hAsp)
    obtain ⟨S, hSc, hS⟩ := horb j
    have hint := orbit_deg (F := A) (x := w j) S (fun γ => by
      apply hS (γ.restrictScalars K)
      intro i hi
      have hmem : w i ∈ A := IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩
      change γ (w i) = w i
      exact γ.commutes ⟨w i, hmem⟩)
    obtain ⟨hwi, hdeg⟩ := hint
    have hqC : (minpoly A (w j)).natDegree ≤ C := hdeg.trans hSc
    let P' : Finset ℂ := (P ×ˢ Finset.range C).image (fun r => r.1 * w j ^ r.2)
    have hA' : ∀ x, x ∈ IntermediateField.adjoin K (w '' {i | (i : ℕ) < k + 1}) ↔
        x ∈ IntermediateField.adjoin A {w j} := by
      intro x
      have hset : w '' {i : Fin m | (i : ℕ) < k + 1} = w '' {i | (i : ℕ) < k} ∪ {w j} := by
        ext y
        simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          by_cases h : (i : ℕ) < k
          · exact Or.inl ⟨i, h, rfl⟩
          · right
            have : i = j := Fin.ext (by simp only [j]; omega)
            rw [this]
        · rintro (⟨i, hi, rfl⟩ | rfl)
          · exact ⟨i, by omega, rfl⟩
          · exact ⟨j, Nat.lt_succ_self k, rfl⟩
      rw [hset, ← IntermediateField.adjoin_adjoin_left, IntermediateField.mem_restrictScalars]
    refine ⟨P', ?_, ?_, ?_⟩
    · calc P'.card ≤ (P ×ˢ Finset.range C).card := Finset.card_image_le
        _ = P.card * C := by rw [Finset.card_product, Finset.card_range]
        _ ≤ C ^ k * C := Nat.mul_le_mul_right _ hPc
        _ = C ^ (k + 1) := (pow_succ C k).symm
    · intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨⟨a, e⟩, hae, rfl⟩ := hp
      rw [Finset.mem_product, Finset.mem_range] at hae
      obtain ⟨ha, he⟩ := hae
      obtain ⟨haA, haS⟩ := hPm a ha
      refine ⟨?_, ?_⟩
      · rw [hA']
        refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self A (w j)) _)
        exact IntermediateField.algebraMap_mem _ (⟨a, haA⟩ : A)
      · have h1 := small_mul₂ haS (small_pow₂ (hw j) e)
        refine small_mono₂ h1 ?_
        rw [← pow_add]
        refine pow_le_pow_right₀ hH ?_
        rw [Nat.mul_succ]
        exact Nat.add_le_add_left he.le _
    · intro x hx
      rw [hA'] at hx
      have halg : IsAlgebraic A (w j) := hwi.isAlgebraic
      rw [← IntermediateField.mem_toSubalgebra,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
        Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hx
      obtain ⟨f, rfl⟩ := hx
      have hmon : (minpoly A (w j)).Monic := minpoly.monic hwi
      have hq1 : minpoly A (w j) ≠ 1 := by
        intro h
        have := minpoly.natDegree_pos hwi
        rw [h, Polynomial.natDegree_one] at this
        exact lt_irrefl 0 this
      have hr : (f %ₘ minpoly A (w j)).natDegree < C :=
        (Polynomial.natDegree_modByMonic_lt f hmon hq1).trans_le hqC
      rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval A (w j)),
        Polynomial.aeval_eq_sum_range' hr]
      refine Submodule.sum_mem _ (fun e he => ?_)
      rw [Finset.mem_range] at he
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
      have hc := hPs _ ((f %ₘ minpoly A (w j)).coeff e).2
      have h2 := Submodule.mem_map_of_mem (f := LinearMap.mulRight K (w j ^ e)) hc
      rw [Submodule.map_span] at h2
      have h3 := Submodule.span_mono (R := K) (s := ⇑(LinearMap.mulRight K (w j ^ e)) '' (P : Set ℂ))
        (t := (P' : Set ℂ)) ?_ h2
      · rw [LinearMap.mulRight_apply] at h3
        exact h3
      · rintro _ ⟨a, ha, rfl⟩
        rw [LinearMap.mulRight_apply, Finset.coe_image]
        exact ⟨(a, e), by simp [ha, he], rfl⟩

theorem tower_small [NumberField K] : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (m C : ℕ) (H : ℝ) (w : Fin m → ℂ),
    1 ≤ H → (∀ j, IsSmallAlgebraicInteger H (w j)) →
    (∀ j, ∃ S : Finset ℂ, S.card ≤ C ∧
      ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ i < j, γ (w i) = w i) → γ (w j) ∈ S) →
    FiniteDimensional K (IntermediateField.adjoin K (Set.range w)) ∧
    Module.finrank K (IntermediateField.adjoin K (Set.range w)) ≤ C ^ m ∧
    ∀ x ∈ IntermediateField.adjoin K (Set.range w), x ∈ Submodule.span ℚ
      {t | t ∈ IntermediateField.adjoin K (Set.range w) ∧ IsSmallAlgebraicInteger (C₀ * H ^ (C * m)) t} := by
  obtain ⟨s, C₀, hC₀, hs, hsf, hsm⟩ := lmB2_basis (K := K)
  refine ⟨C₀, hC₀, ?_⟩
  intro m C H w hH hw horb
  obtain ⟨P, hPc, hPm, hPs⟩ := lmB2_step s hs hsf m C H w hH hw horb m le_rfl
  have hset : w '' {i : Fin m | (i : ℕ) < m} = Set.range w := by
    have : {i : Fin m | (i : ℕ) < m} = Set.univ := Set.eq_univ_of_forall (fun i => i.2)
    rw [this, Set.image_univ]
  rw [hset] at hPm hPs
  set A := IntermediateField.adjoin K (Set.range w) with hA
  have hsub : ∀ x : A, (A.val.toLinearMap x) ∈ Submodule.span K (P : Set ℂ) := fun x => hPs x x.2
  let f : A →ₗ[K] Submodule.span K (P : Set ℂ) :=
    LinearMap.codRestrict (Submodule.span K (P : Set ℂ)) A.val.toLinearMap hsub
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg Subtype.val hxy
    exact this
  haveI : FiniteDimensional K A := FiniteDimensional.of_injective f hf
  refine ⟨inferInstance, ?_, ?_⟩
  · calc Module.finrank K A ≤ Module.finrank K (Submodule.span K (P : Set ℂ)) :=
          LinearMap.finrank_le_finrank_of_injective hf
      _ ≤ P.card := finrank_span_finset_le_card P
      _ ≤ C ^ m := hPc
  · intro x hx
    have h1 : x ∈ (Submodule.span K (P : Set ℂ)).restrictScalars ℚ := hPs x hx
    rw [← Submodule.span_smul_of_span_eq_top hs] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨b, hb, p, hp, rfl⟩
    obtain ⟨hpA, hpS⟩ := hPm p hp
    refine ⟨IntermediateField.smul_mem A hpA, ?_⟩
    change IsSmallAlgebraicInteger (C₀ * H ^ (C * m)) (b • p)
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact small_mul₂ (hsm b hb) hpS

end MumfordTateTateForms

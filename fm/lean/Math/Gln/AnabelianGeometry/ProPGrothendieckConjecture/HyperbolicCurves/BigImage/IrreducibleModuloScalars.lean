import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Module Matrix
open scoped Kronecker
variable {K : Type} [Field K] {r : ℕ}

def matrixLieAdjoint : Matrix (Fin r) (Fin r) K →ₗ[K] End K (Matrix (Fin r) (Fin r) K) := LinearMap.mul K _ - (LinearMap.mul K _).flip

@[simp] lemma matrixLieAdjoint_apply (X Y : Matrix (Fin r) (Fin r) K) : matrixLieAdjoint X Y = X * Y - Y * X := rfl

def scalarTraceZeroPreservingMaps : Submodule K (End K (Matrix (Fin r) (Fin r) K)) where
  carrier := {T | ∃ c : K, T 1 = c • 1 ∧ ∀ Y, (T Y).trace = c * Y.trace}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro S T ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
    exact ⟨a + b, by simp [a1, b1, add_smul], fun Y => by simp [a2, b2, add_mul]⟩
  smul_mem' := by
    rintro t T ⟨a, a1, a2⟩
    exact ⟨t * a, by simp [a1, smul_smul], fun Y => by simp [a2, mul_assoc]⟩

lemma matrix_scalar_of_commute_all (a : Matrix (Fin r) (Fin r) K) (h : ∀ Y, a * Y = Y * a) : ∃ c : K, a = c • 1 := by
  obtain ⟨c, hc⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => (h (single i j 1)).symm
  exact ⟨c, by rw [← hc, scalar_apply, smul_one_eq_diagonal]⟩

section
variable [CharZero K]

lemma trace_sub_inv_mul_trace_smul_one (hr : r ≠ 0) (Y : Matrix (Fin r) (Fin r) K) : (Y - ((r : K)⁻¹ * Y.trace) • 1).trace = 0 := by
  have : (r : K) ≠ 0 := Nat.cast_ne_zero.2 hr
  simp only [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

lemma finrank_scalarTraceZeroPreservingMaps (hr : r ≠ 0) : finrank K (scalarTraceZeroPreservingMaps (K := K) (r := r)) ≤ (r ^ 2 - 1) ^ 2 + 1 := by
  have r0 : (r : K) ≠ 0 := Nat.cast_ne_zero.2 hr
  let t := traceLinearMap (Fin r) K K
  have h1 : finrank K t.ker = r ^ 2 - 1 := by
    have := LinearMap.finrank_range_add_finrank_ker t
    have e : t.range = ⊤ := LinearMap.range_eq_top.2 fun c => ⟨((r : K)⁻¹ * c) • 1, by
      simp only [t, traceLinearMap_apply, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      field_simp⟩
    rw [e, finrank_top, finrank_self, finrank_matrix, Fintype.card_fin, finrank_self] at this
    rw [sq]
    omega
  let π : Matrix (Fin r) (Fin r) K →ₗ[K] t.ker :=
    LinearMap.codRestrict _ (LinearMap.id - ((r : K)⁻¹ • t).smulRight 1) fun Y => trace_sub_inv_mul_trace_smul_one hr Y
  let ψ : End K (Matrix (Fin r) (Fin r) K) →ₗ[K] End K t.ker × K :=
    ((LinearMap.llcomp K _ _ _ π) ∘ₗ (LinearMap.lcomp K _ t.ker.subtype)).prod (t ∘ₗ LinearMap.applyₗ 1)
  have hi : Function.Injective (ψ ∘ₗ (scalarTraceZeroPreservingMaps (K := K) (r := r)).subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨T, c, c1, c2⟩ h
    have h2 : (T 1).trace = 0 := congrArg Prod.snd h
    have hc : c = 0 := by simpa [c2, hr] using h2
    subst hc
    refine Subtype.ext (LinearMap.ext fun Y => ?_)
    have h3 : T (π Y) - ((r : K)⁻¹ * (T (π Y)).trace) • 1 = 0 :=
      congrArg Subtype.val (LinearMap.congr_fun (congrArg Prod.fst h) (π Y))
    have h4 : (π Y).1 = Y - ((r : K)⁻¹ * Y.trace) • 1 := rfl
    simpa [c2, h4, c1] using h3
  have := LinearMap.finrank_le_finrank_of_injective hi
  rwa [finrank_prod, finrank_self, finrank_linearMap, h1, ← sq] at this

lemma eq_top_of_scalarTraceZeroPreservingMaps_stable (hr : r ≠ 0) (L : Submodule K (Matrix (Fin r) (Fin r) K)) (h1 : 1 ∈ L) (hL : ∀ T ∈ scalarTraceZeroPreservingMaps, ∀ Y ∈ L, T Y ∈ L)
    (X : Matrix (Fin r) (Fin r) K) (hX : X ∈ L) (hs : ¬ ∃ c : K, X = c • 1) : L = ⊤ := by
  have : X ∉ K ∙ (1 : Matrix (Fin r) (Fin r) K) := fun h => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    exact hs ⟨c, hc.symm⟩
  obtain ⟨f, f1, f2⟩ := LinearMap.exists_extend_of_notMem (0 : _ →ₗ[K] K) this 1
  have f3 : f 1 = 0 := LinearMap.congr_fun f1 ⟨1, Submodule.mem_span_singleton_self _⟩
  refine eq_top_iff.2 fun Y _ => ?_
  have := hL (f.smulRight (Y - ((r : K)⁻¹ * Y.trace) • 1)) ⟨0, by simp [f3], fun Z => by
    rw [LinearMap.smulRight_apply, trace_smul, trace_sub_inv_mul_trace_smul_one hr]; simp⟩ X hX
  rw [LinearMap.smulRight_apply, f2, one_smul] at this
  simpa using add_mem this (L.smul_mem ((r : K)⁻¹ * Y.trace) h1)

omit [CharZero K] in
lemma matrixLieAdjoint_single_twice {k l : Fin r} (h : k ≠ l) (Y : Matrix (Fin r) (Fin r) K) :
    matrixLieAdjoint (single k l 1) (matrixLieAdjoint (single k l 1) Y) = (-2 * Y l k) • single k l 1 := by
  have e : single k l (1 : K) * single k l (1 : K) = 0 := single_mul_single_of_ne _ _ _ _ h.symm _
  have e2 : single k l (1 : K) * Y * single k l (1 : K) = Y l k • single k l 1 := by
    rw [single_mul_mul_single]; simp
  simp only [matrixLieAdjoint_apply, mul_sub, sub_mul, ← mul_assoc, e, e2, zero_mul]
  rw [mul_assoc Y, e, mul_zero]
  module

lemma mem_lieIdeal_of_trace_eq_zero_of_single_mem (I : Submodule K (Matrix (Fin r) (Fin r) K)) (hI : ∀ Z, ∀ Y ∈ I, matrixLieAdjoint Z Y ∈ I) {i j : Fin r} (hij : i ≠ j)
    (h : single i j 1 ∈ I) (Y : Matrix (Fin r) (Fin r) K) (hY : Y.trace = 0) : Y ∈ I := by
  have h1 : ∀ k l, k ≠ l → single k l 1 ∈ I := by
    intro k l hkl
    have := hI (single k l 1) _ (hI (single k l 1) _ (hI (single l i 1) _ (hI (single j k 1) _ h)))
    rw [matrixLieAdjoint_single_twice hkl] at this
    refine (I.smul_mem_iff (mul_ne_zero (by simp) ?_)).1 this
    by_cases a : k = i <;> by_cases b : j = l
    · subst a b
      simp [mul_sub, sub_mul, hij]
      norm_num
    · subst a
      simp [mul_sub, sub_mul, hij, hkl, b]
    · subst b
      simp [a]
    · simp [a, hkl]
  have h2 : ∀ k l, single k l 1 - (if k = l then single i i 1 else 0) ∈ I := by
    intro k l
    split_ifs with hkl
    · subst hkl
      by_cases a : k = i
      · simp [a]
      · simpa using hI (single k i 1) _ (h1 i k (Ne.symm a))
    · simpa using h1 k l hkl
  have : Y = ∑ k, ∑ l, Y k l • (single k l 1 - if k = l then single i i 1 else 0) := by
    simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.sum_smul]
    rw [show ∑ k, Y k k = 0 from hY]
    simpa using matrix_eq_sum_single Y
  rw [this]
  exact sum_mem fun k _ => sum_mem fun l _ => I.smul_mem _ (h2 k l)

lemma scalarTraceZeroPreservingMaps_le_of_adjoint_mem (hr : 2 ≤ r) (A : Submodule K (End K (Matrix (Fin r) (Fin r) K))) (h1 : 1 ∈ A) (hm : ∀ S ∈ A, ∀ T ∈ A, S * T ∈ A)
    (ha : ∀ X, matrixLieAdjoint X ∈ A) : scalarTraceZeroPreservingMaps ≤ A := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let β : Matrix (Fin r) (Fin r) K →ₗ[K] Matrix (Fin r) (Fin r) K →ₗ[K] End K (Matrix (Fin r) (Fin r) K) :=
    LinearMap.smulRightₗ ∘ₗ (LinearMap.mul K _).compr₂ (traceLinearMap (Fin r) K K)
  have hβ : ∀ x y Y, β x y Y = (x * Y).trace • y := fun _ _ _ => rfl
  have s1 : ∀ y : Matrix (Fin r) (Fin r) K, y.trace = 0 → β (single i j 1) y ∈ A := by
    refine mem_lieIdeal_of_trace_eq_zero_of_single_mem (A.comap (β (single i j 1))) (fun Z Y hY => ?_) hij ?_
    · have := hm _ (ha Z) _ hY
      refine Submodule.mem_comap.2 ?_
      convert this using 1
      ext1 W
      rw [End.mul_apply, hβ, hβ, map_smul]
    · have := A.smul_mem (-2 : K)⁻¹ (hm _ (ha (single i j 1)) _ (ha (single i j 1)))
      refine Submodule.mem_comap.2 ?_
      convert this using 1
      ext1 W
      rw [LinearMap.smul_apply, End.mul_apply, hβ, matrixLieAdjoint_single_twice hij, smul_smul, trace_single_mul]
      congr 1
      simp
  have s2 : ∀ y : Matrix (Fin r) (Fin r) K, y.trace = 0 → ∀ x : Matrix (Fin r) (Fin r) K, x.trace = 0 → β x y ∈ A := by
    intro y hy
    refine mem_lieIdeal_of_trace_eq_zero_of_single_mem (A.comap (β.flip y)) (fun Z Y hY => ?_) hij (s1 y hy)
    have := neg_mem (hm _ hY _ (ha Z))
    refine Submodule.mem_comap.2 ?_
    convert this using 1
    ext1 W
    simp only [LinearMap.neg_apply, End.mul_apply, LinearMap.flip_apply, hβ, matrixLieAdjoint_apply, mul_sub, sub_mul, trace_sub,
      ← neg_smul]
    rw [← mul_assoc Y W, trace_mul_comm (Y * W), mul_assoc, mul_assoc, neg_sub]
  rintro T ⟨c, c1, c2⟩
  let S := T - c • 1
  have S1 : S 1 = 0 := by simp [S, c1]
  have S2 : ∀ Y, (S Y).trace = 0 := by simp [S, c2]
  have e : S = ∑ k, ∑ l, β (single l k 1 - ((r : K)⁻¹ * (single l k (1 : K)).trace) • 1) (S (single k l 1)) := by
    ext1 W
    have e1 : ∀ W : Matrix (Fin r) (Fin r) K, ∑ k, ∑ l, (single l k (1 : K) * W).trace • S (single k l 1) = S W := by
      intro W
      conv_rhs => rw [matrix_eq_sum_single W]
      simp [trace_single_mul, ← map_smul]
    have e2 := e1 1
    simp only [mul_one, S1] at e2
    simp only [LinearMap.sum_apply, hβ, sub_mul, trace_sub, sub_smul, Finset.sum_sub_distrib, e1, smul_mul_assoc,
      one_mul, trace_smul, smul_eq_mul]
    have e3 : ∀ a : K, (r : K)⁻¹ * a * W.trace = ((r : K)⁻¹ * W.trace) • a := fun a => by rw [smul_eq_mul]; ring
    simp only [e3, smul_assoc, ← Finset.smul_sum, e2]
    simp
  have : S ∈ A := by
    rw [e]
    exact sum_mem fun k _ => sum_mem fun l _ => s2 _ (S2 _) _ (trace_sub_inv_mul_trace_smul_one (by omega) _)
  simpa [S] using add_mem this (A.smul_mem c h1)
end

section
variable {G : Type} [Group G] (ρ : G →* Matrix (Fin r) (Fin r) K)

def matrixGroupAdjoint : G →* End K (Matrix (Fin r) (Fin r) K) where
  toFun g := LinearMap.mulLeftRight K (ρ g, ρ g⁻¹)
  map_one' := by ext1 Y; simp
  map_mul' g h := by ext1 Y; simp [mul_assoc]

@[simp] lemma matrixGroupAdjoint_apply (g : G) (Y : Matrix (Fin r) (Fin r) K) : matrixGroupAdjoint ρ g Y = ρ g * Y * ρ g⁻¹ := rfl

lemma matrixGroupAdjoint_mem (g : G) : matrixGroupAdjoint ρ g ∈ scalarTraceZeroPreservingMaps :=
  ⟨1, by simp [← map_mul], fun Y => by rw [matrixGroupAdjoint_apply, trace_mul_comm, ← mul_assoc, ← map_mul]; simp⟩

lemma matrixGroupAdjoint_eq_one (g : G) : matrixGroupAdjoint ρ g = 1 ↔ ∃ c : K, ρ g = c • 1 := by
  constructor
  · intro h
    refine matrix_scalar_of_commute_all _ fun Y => ?_
    have := congrArg (· * ρ g) (LinearMap.congr_fun h Y)
    simpa [mul_assoc, ← map_mul] using this
  · rintro ⟨c, hc⟩
    ext1 Y
    have : ρ g * Y = Y * ρ g := by simp [hc]
    simp [this, mul_assoc, ← map_mul]

lemma bg_iff_le_finrank_span_adjoint (S : Set G) : HasMaximalConjugationSpan (ρ '' S) ↔ (r ^ 2 - 1) ^ 2 + 1 ≤ finrank K (Submodule.span K (matrixGroupAdjoint ρ '' S)) := by
  let Φ := Matrix.toLin' (R := K) (m := Fin r × Fin r) (n := Fin r × Fin r) ≪≫ₗ
    (LinearEquiv.curry K K (Fin r) (Fin r) ≪≫ₗ Matrix.ofLinearEquiv K).conj
  have hd : ∀ g, (ρ g).det ≠ 0 := fun g h => by
    have := congrArg det (map_mul ρ g g⁻¹)
    simp [h] at this
  have h1 : ∀ g, Φ (ρ g ⊗ₖ (ρ g).adjugateᵀ) = (ρ g).det • matrixGroupAdjoint ρ g := by
    intro g
    have : (ρ g).adjugate = (ρ g).det • ρ g⁻¹ := by
      have := congrArg (· * ρ g⁻¹) (adjugate_mul (ρ g))
      simpa [mul_assoc, ← map_mul] using this
    rw [this, transpose_smul, kronecker_smul, map_smul]
    congr 1
    ext Y i j
    change ∑ x : Fin r × Fin r, ρ g i x.1 * ρ g⁻¹ x.2 j * Y x.1 x.2 = _
    simp only [matrixGroupAdjoint_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold HasMaximalConjugationSpan
  rw [← Φ.finrank_map_eq, Submodule.map_span]
  have : Submodule.span K ((Φ : _ →ₗ[K] _) '' ((fun a => a ⊗ₖ a.adjugateᵀ) '' (ρ '' S))) = Submodule.span K (matrixGroupAdjoint ρ '' S) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      change Φ _ ∈ _
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
    · rintro _ ⟨g, hg, rfl⟩
      refine (Submodule.smul_mem_iff _ (hd g)).1 ?_
      rw [← h1]
      exact Submodule.subset_span ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
  rw [this]

lemma span_matrixGroupAdjoint_eq [CharZero K] (hr : r ≠ 0) (S : Set G) (h : HasMaximalConjugationSpan (ρ '' S)) : Submodule.span K (matrixGroupAdjoint ρ '' S) = scalarTraceZeroPreservingMaps :=
  Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (by rintro _ ⟨g, -, rfl⟩; exact matrixGroupAdjoint_mem ρ g))
    ((finrank_scalarTraceZeroPreservingMaps hr).trans ((bg_iff_le_finrank_span_adjoint ρ S).1 h))

lemma eq_top_of_conj_stable_of_not_scalar [CharZero K] (hr : r ≠ 0) (S : Set G) (h : HasMaximalConjugationSpan (ρ '' S)) (L : Submodule K (Matrix (Fin r) (Fin r) K)) (h1 : 1 ∈ L)
    (hL : ∀ g ∈ S, ∀ Y ∈ L, ρ g * Y * ρ g⁻¹ ∈ L) (X : Matrix (Fin r) (Fin r) K) (hX : X ∈ L) (hs : ¬ ∃ c : K, X = c • 1) :
    L = ⊤ := by
  refine eq_top_of_scalarTraceZeroPreservingMaps_stable hr L h1 (fun T hT Y hY => ?_) X hX hs
  rw [← span_matrixGroupAdjoint_eq ρ hr S h] at hT
  refine (Submodule.span_le.2 ?_ : _ ≤ L.comap (LinearMap.applyₗ Y)) hT
  rintro _ ⟨g, hg, rfl⟩
  exact hL g hg Y hY
end

end ProPGrothendieck.HyperbolicCurves

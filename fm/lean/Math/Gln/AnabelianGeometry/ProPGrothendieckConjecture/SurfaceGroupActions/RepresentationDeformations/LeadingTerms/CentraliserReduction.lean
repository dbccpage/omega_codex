import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.GeneratorCentraliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.Calculus

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix FreeAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
theorem dw_eq_generatorDerivation {K I : Type} [CommRing K] (δ : I → FreeAlgebra K I) (t : FreeAlgebra K I) : dw δ t = generatorDerivation δ t := by
  induction t using FreeAlgebra.induction with
  | grade0 r => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, freeAlgebraDerivation_one, generatorDerivation_one]
  | grade1 x => rw [dw_generator, generatorDerivation_generator]
  | mul a b ha hb => rw [freeAlgebraDerivation_mul, generatorDerivation_mul, ha, hb, add_comm]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
section
variable {K : Type} [Field K] {g : ℕ} (o : Fin g)
theorem elim_id_ne_iff {i : Fin g ⊕ Fin g} : i.elim id id ≠ o ↔ i ≠ .inl o ∧ i ≠ .inr o := by cases i <;> simp
theorem diagonal_ndc_spec : diagonal (ndc (K := K) (.inl o : Fin g ⊕ Fin g) (.inr o)) ∈ LieAlgebra.Symplectic.sp (Fin g) K := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  show _ * _ = _ * _
  ext i k
  rw [diagonal_transpose, diagonal_neg, diagonal_mul, mul_diagonal]
  rcases i with i | i <;> rcases k with k | k <;> by_cases h : i = k <;> by_cases h' : k = o <;> simp_all [J, ndc]
theorem iterate_lie_sum_smul {A : Type} [Ring A] [Algebra K A] (a : A) (m : ℕ) {J : Type} (s : Finset J) (c : J → K) (y : J → A) :
    (fun t => ⁅a, t⁆)^[m] (∑ k ∈ s, c k • y k) = ∑ k ∈ s, c k • (fun t => ⁅a, t⁆)^[m] (y k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih]
    simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, smul_sub, Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc]
theorem mu_sum_smul_add_mu_eq_sum_lie {A : Type} [Ring A] [Algebra K A] (y z : Fin g ⊕ Fin g → A) (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) K) :
    mu (fun i => ∑ k, M i k • z k) y + mu y (fun i => ∑ k, M i k • z k) = ∑ l, ∑ k, (J (Fin g) K * M) l k • ⁅z k, y l⁆ := by
  have h1 : ∀ i k, (J (Fin g) K * M) (.inl i) k = -M (.inr i) k := fun i k => by simp [J, Matrix.mul_apply, Matrix.one_apply]
  have h2 : ∀ i k, (J (Fin g) K * M) (.inr i) k = M (.inl i) k := fun i k => by simp [J, Matrix.mul_apply, Matrix.one_apply]
  rw [Fintype.sum_sum_type (f := fun l => ∑ k, (J (Fin g) K * M) l k • ⁅z k, y l⁆), mu, mu, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h1, h2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, mul_smul_comm, smul_mul_assoc, Ring.lie_def]
  exact Finset.sum_congr rfl fun k _ => by module
theorem exists_mu_iterate_lie_add_lie_eq_zero [CharZero K] (U : Submodule K (FreeAlgebra K (Fin g ⊕ Fin g))) (a : FreeAlgebra K (Fin g ⊕ Fin g)) {m : ℕ} (hm : Even m) {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) K}
    (hM : M ∈ LieAlgebra.Symplectic.sp (Fin g) K) (ho : IsSupportedOffHandle o M)
    (hU : ∀ u v : Fin g ⊕ Fin g, u.elim id id ≠ o → v.elim id id ≠ o → ∀ i j, i + j + 1 = m → ⁅(fun t => ⁅a, t⁆)^[i] (ι K u), (fun t => ⁅a, t⁆)^[j] (ι K v)⁆ ∈ U) :
    ∃ D ∈ U, mu (fun i => (fun t => ⁅a, t⁆)^[m] (∑ k, M i k • ι K k)) (ι K) + mu (ι K) (fun i => (fun t => ⁅a, t⁆)^[m] (∑ k, M i k • ι K k)) + ⁅a, D⁆ = 0 := by
  simp only [iterate_lie_sum_smul, mu_sum_smul_add_mu_eq_sum_lie]
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hM
  have hs : ∀ l k, (J (Fin g) K * M) l k = (J (Fin g) K * M) k l := fun l k => by
    have e : Mᵀ * J (Fin g) K = J (Fin g) K * -M := hM
    have : (J (Fin g) K * M)ᵀ = J (Fin g) K * M := by rw [transpose_mul, J_transpose, Matrix.mul_neg, e, Matrix.mul_neg, neg_neg]
    exact congrFun (congrFun this k) l
  have hv : ∀ l k, (J (Fin g) K * M) l k ≠ 0 → k.elim id id ≠ o := fun l k h => by
    rw [Matrix.mul_apply] at h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ho j k (right_ne_zero_of_mul hj)).2
  generalize J (Fin g) K * M = N at hs hv
  have h : ∑ l, ∑ k, N l k • (⁅(fun t => ⁅a, t⁆)^[m] (ι K k), ι K l⁆ + ⁅(fun t => ⁅a, t⁆)^[m] (ι K l), ι K k⁆) ∈ U.map (LieAlgebra.ad K _ a) := by
    refine sum_mem fun l _ => sum_mem fun k _ => ?_
    by_cases h0 : N l k = 0
    · simp [h0]
    obtain ⟨D, hD, e⟩ := exists_lie_eq_iterate_lie_sub U a (ι K k) (ι K l) m (hU k l (hv l k h0) (hv k l (hs l k ▸ h0))) m 0 rfl
    refine Submodule.smul_mem _ _ ⟨D, hD, ?_⟩
    rw [LieAlgebra.ad_apply, e, hm.neg_one_pow, one_smul, sub_eq_add_neg, lie_skew]; rfl
  obtain ⟨D, hD, e⟩ := h
  refine ⟨(-(2 : K)⁻¹) • D, U.smul_mem _ hD, ?_⟩
  rw [LieAlgebra.ad_apply] at e
  simp only [smul_add, Finset.sum_add_distrib] at e
  rw [Finset.sum_comm (f := fun l k => N l k • ⁅(fun t => ⁅a, t⁆)^[m] (ι K l), ι K k⁆)] at e
  have e' : (∑ l, ∑ k, N k l • ⁅(fun t => ⁅a, t⁆)^[m] (ι K k), ι K l⁆) = ∑ l, ∑ k, N l k • ⁅(fun t => ⁅a, t⁆)^[m] (ι K k), ι K l⁆ :=
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [hs]
  have e2 : ⁅a, (-(2 : K)⁻¹) • D⁆ = (-(2 : K)⁻¹) • ⁅a, D⁆ := by simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [e2, e, e', ← two_smul K, smul_smul, neg_mul, inv_mul_cancel₀ two_ne_zero, neg_one_smul, add_neg_cancel]
theorem mu_add_single_inr {A : Type} [Ring A] (y z : Fin g ⊕ Fin g → A) (t : A) :
    mu (z + Pi.single (.inr o) t) y + mu y (z + Pi.single (.inr o) t) = mu z y + mu y z + ⁅y (.inl o), t⁆ := by
  simp only [mu, Pi.add_apply, Pi.single_apply, reduceCtorEq, if_false, Sum.inr.injEq, add_zero, add_mul, mul_add, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Ring.lie_def]
  abel
theorem iterated_bracket_leading_term_properties [CharZero K] (hg : 2 ≤ g) {m : ℕ} (m1 : 1 ≤ m) (hm : Even m) {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) K}
    (hM : M ∈ LieAlgebra.Symplectic.sp (Fin g) K) (ho : IsSupportedOffHandle o M) (H : (Fin g ⊕ Fin g → FreeAlgebra K (Fin g ⊕ Fin g)) → Prop)
    (a : FreeAlgebra K (Fin g ⊕ Fin g)) (ha : a = ι K (.inl o)) (c : Fin g ⊕ Fin g → K) (hc : c = ndc (.inl o) (.inr o))
    (W : FreeAlgebra K (Fin g ⊕ Fin g) →ₗ[K] FreeAlgebra K (Fin g ⊕ Fin g)) (hW : W = generatorDerivation fun i => c i • ι K i)
    (Hd : Submodule K (FreeAlgebra K (Fin g ⊕ Fin g))) (hHd : Hd = Submodule.span K (Set.range (ι K)) ^ (m + 1))
    (Om : TwoSidedIdeal (FreeAlgebra K (Fin g ⊕ Fin g))) (hOm : Om = .span {mu (ι K) (ι K)})
    (k1 : ∀ δ δ' (r : K), H δ → H δ' → H (δ + r • δ')) (kW : ∀ ε, H ε → H fun i => W (ε i) - c i • ε i) (k3 : ∀ δ, H δ → mu δ (ι K) + mu (ι K) δ ∈ Om)
    (fm : ∀ δ, (∀ i, δ i ∈ Hd) → (∀ i, δ i ∈ Om) → H δ) (δ : _) (hδ : H δ) (hB : δ (.inr o) ∈ Hd)
    (hd : ∀ i ≠ .inr o, δ i = (fun t => ⁅a, t⁆)^[m] (∑ k, M i k • ι K k)) :
    ∃ δ', (H δ' ∧ ∀ i ≠ .inr o, δ' i = (fun t => ⁅a, t⁆)^[m] (∑ k, M i k • ι K k)) ∧ mu δ' (ι K) + mu (ι K) δ' = 0 ∧ ∀ (φ : FreeAlgebra K (Fin g ⊕ Fin g) →ₐ[K] K) i, φ (δ' i) = 0 := by
  have Wa : W a = a := by simp [hW, ha, hc, generatorDerivation_generator, ndc]
  have Wv : ∀ u : Fin g ⊕ Fin g, u.elim id id ≠ o → W (ι K u) = 0 := fun u h => by
    have := (elim_id_ne_iff o).1 h
    simp [hW, hc, generatorDerivation_generator, ndc, this.1, this.2]
  have ad : ∀ {t}, W t = 0 → ∀ n : ℕ, W ((fun t => ⁅a, t⁆)^[n] t) = (n : K) • (fun t => ⁅a, t⁆)^[n] t := by
    subst hW; exact fun h n => eig_ad _ Wa h n
  have lie : ∀ {s t} {x y : K}, W s = x • s → W t = y • t → W ⁅s, t⁆ = (x + y) • ⁅s, t⁆ := by
    subst hW; exact fun h h' => eig_lie _ h h'
  have cb : c (.inr o) = -1 := by simp [hc, ndc]
  have h0 : H (0 : Fin g ⊕ Fin g → FreeAlgebra K (Fin g ⊕ Fin g)) := by simpa using k1 δ δ (-1) hδ hδ
  let N : Submodule K (FreeAlgebra K (Fin g ⊕ Fin g)) :=
    { carrier := {t | H (Pi.single (.inr o : Fin g ⊕ Fin g) t : Fin g ⊕ Fin g → FreeAlgebra K (Fin g ⊕ Fin g))}
      add_mem' := fun {s t} hs ht => by simpa [Pi.single_add] using k1 _ _ 1 hs ht
      zero_mem' := by simpa using h0
      smul_mem' := fun r t ht => by simpa [Pi.single_smul] using k1 _ _ r h0 ht }
  have hN : ∀ t, t ∈ N ↔ H (Pi.single (.inr o : Fin g ⊕ Fin g) t : Fin g ⊕ Fin g → FreeAlgebra K (Fin g ⊕ Fin g)) := fun _ => Iff.rfl
  have NW : ∀ t ∈ N, W t ∈ N := fun t ht => by
    rw [hN]
    convert k1 _ _ (-1) (kW _ ht) ht using 1
    funext i
    by_cases hi : i = .inr o
    · subst hi; simp [cb]
    · simp [hi]
  have NO : ∀ t ∈ N, ⁅a, t⁆ ∈ Om := fun t ht => by
    have := k3 _ ht
    rw [← zero_add (Pi.single _ _), mu_add_single_inr, ← ha] at this
    simpa [mu] using this
  have ON : ∀ t ∈ Hd, t ∈ Om → t ∈ N := fun t h1 h2 => by
    have h3 : ∀ i, (Pi.single (.inr o : Fin g ⊕ Fin g) t : Fin g ⊕ Fin g → FreeAlgebra K (Fin g ⊕ Fin g)) i ∈ Hd := fun i => by
      rw [Pi.single_apply]; split_ifs; exacts [h1, zero_mem _]
    refine fm _ h3 fun i => ?_
    rw [Pi.single_apply]; split_ifs; exacts [h2, zero_mem _]
  have fl : ∀ (φ : FreeAlgebra K (Fin g ⊕ Fin g) →ₐ[K] K) (s t : FreeAlgebra K (Fin g ⊕ Fin g)), φ ⁅s, t⁆ = 0 := fun φ s t => by rw [Ring.lie_def, map_sub, map_mul, map_mul, mul_comm, sub_self]
  have gm : ∀ u : Fin g ⊕ Fin g, ι K u ∈ Submodule.span K (Set.range (ι K : Fin g ⊕ Fin g → FreeAlgebra K (Fin g ⊕ Fin g))) := fun u => Submodule.subset_span ⟨u, rfl⟩
  obtain ⟨D, ⟨⟨D1, D2⟩, D3⟩, D4⟩ := exists_mu_iterate_lie_add_lie_eq_zero o (Hd ⊓ Module.End.eigenspace W ((m : K) - 1) ⊓ ⨅ φ : FreeAlgebra K (Fin g ⊕ Fin g) →ₐ[K] K, LinearMap.ker φ.toLinearMap) a hm hM ho
    fun u v hu hv i j hij => ⟨⟨by
      rw [hHd, show m + 1 = (i + 1) + (j + 1) by omega]
      exact lie_mem_submodule_pow_add (iterate_lie_mem_submodule_pow_succ (ha ▸ gm _) (gm u) i) (iterate_lie_mem_submodule_pow_succ (ha ▸ gm _) (gm v) j), Module.End.mem_eigenspace_iff.2 (by
      rw [lie (ad (Wv u hu) i) (ad (Wv v hv) j), ← hij]; simp)⟩, (Submodule.mem_iInf _).2 fun φ => fl φ _ _⟩
  have D2 := Module.End.mem_eigenspace_iff.1 D2
  set ε : Fin g ⊕ Fin g → FreeAlgebra K (Fin g ⊕ Fin g) := fun i => (fun t => ⁅a, t⁆)^[m] (∑ k, M i k • ι K k) with hε
  have ε0 : ∀ i : Fin g ⊕ Fin g, i.elim id id = o → ε i = 0 := fun i hi => by
    have : ∀ k, M i k = 0 := fun k => by_contra fun h => (ho i k h).1 hi
    simp only [hε, iterate_lie_sum_smul, this, zero_smul, Finset.sum_const_zero]
  have εW : ∀ i, W (ε i) = (m : K) • ε i := fun i => ad (by
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : M i k = 0
    · simp [h]
    · rw [map_smul, Wv k (ho i k h).2, smul_zero]) m
  have εc : ∀ i, c i • ε i = 0 := fun i => by
    by_cases hi : i.elim id id = o
    · rw [ε0 i hi, smul_zero]
    · have := (elim_id_ne_iff o).1 hi
      simp [hc, ndc, this.1, this.2]
  have eδ : δ = ε + Pi.single (.inr o) (δ (.inr o)) := funext fun i => by
    by_cases hi : i = .inr o
    · subst hi; simp [ε0 (.inr o) rfl]
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]; exact hd i hi
  generalize δ (.inr o) = B at hB eδ
  subst eδ
  have h1 : W (B - D) - ((m : K) - 1) • (B - D) ∈ N := by
    rw [hN]
    convert k1 _ _ (-(m : K)) (kW _ hδ) hδ using 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, map_add, smul_add, εW, εc, map_sub, D2]
    by_cases hi : i = .inr o
    · subst hi; simp only [Pi.single_eq_same, cb]; module
    · simp [hi]
  have h2 : ⁅a, B - D⁆ ∈ Om := by
    have := k3 _ hδ
    rw [mu_add_single_inr, ← ha, eq_neg_of_add_eq_zero_left D4] at this
    rwa [lie_sub, sub_eq_neg_add]
  have h3 : B - D ∈ Hd := sub_mem hB D1
  obtain ⟨y, y1, y2⟩ := exists_mem_span_weight_sub_mem W N NW (fun f : Fin (m + 1) → Fin g ⊕ Fin g => ((List.ofFn f).map (ι K)).prod) 
    (fun f => ((List.ofFn f).length : K) - lengthSubWeight (.inl o) (.inr o) (List.ofFn f)) (fun f => by rw [hW, hc]; exact generatorDerivation_word _ _ _) ((m : K) - 1)
    (Set.finite_range _).toFinset (B - D) (by
      rw [hHd, span_range_pow_eq_span_words] at h3
      exact Submodule.span_mono (by rintro _ ⟨f, rfl⟩; exact ⟨f, Or.inr ((Set.Finite.mem_toFinset _).2 ⟨f, rfl⟩), rfl⟩) h3) h1
  have y3 : y ∈ Om := hOm ▸ mem_relation_ideal_of_commute_generator o hg m (Submodule.span_mono (Set.image_mono fun f hf => by
      simp only [Set.mem_ofPred_eq, List.length_ofFn] at hf ⊢
      refine Nat.cast_injective (R := K) ?_
      push_cast at hf ⊢
      linear_combination -hf) y1) (by
    have := (Om).sub_mem h2 (NO _ y2)
    rwa [← lie_sub, sub_sub_cancel, hOm, ha] at this)
  have y4 : y ∈ Hd := by
    rw [hHd, span_range_pow_eq_span_words]
    exact Submodule.span_mono (Set.image_subset_range _ _) y1
  have h4 : B - D ∈ N := by simpa using N.add_mem y2 (ON y y4 y3)
  refine ⟨ε + Pi.single (.inr o) D, ⟨?_, fun i hi => by simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, hε]⟩, by rw [mu_add_single_inr, ← ha]; exact D4, fun φ i => ?_⟩
  · convert k1 _ _ (-1) hδ h4 using 1
    rw [Pi.single_sub]; module
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have : φ D = 0 := (Submodule.mem_iInf _).1 D3 φ
    rw [Pi.add_apply, map_add, hε]
    simp only [Function.iterate_succ_apply', fl, Pi.single_apply]
    split_ifs <;> simp [this]
end
theorem evenSymplecticOffHandleTerm_of_wordGrading (sk : LeadingTermCalculusRules) (fm : GradedRingOneRelation) (gr : WordGrading) : EvenSymplecticOffHandleTerm := by
  intro p _ X o m M δ m1 hm hM ⟨ho, hδ, hd⟩
  obtain ⟨k1, k2, k3, -⟩ := sk p X
  obtain ⟨e, he⟩ := gr p X
  have hh : IsHomogeneousLeadingTerm 0 fun i => (ndc (K := ℚ_[p]) (.inl o) (.inr o) i • ι ℚ_[p] i : GeneratorFreeAlgebra X) := by
    simpa only [diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] using (he _ fun _ => rfl).2.2.1 _ (diagonal_ndc_spec o)
  obtain ⟨δ', h1, h2⟩ := iterated_bracket_leading_term_properties o X.sf.1 m1 hm hM ho (IsHomogeneousLeadingTerm m) _ rfl _ rfl _ rfl _ rfl (SurfaceRelationIdeal X) rfl (k1 m)
    (fun ε h => by simpa only [zero_add, dw_eq_generatorDerivation, map_smul, generatorDerivation_generator] using k2 0 m _ ε hh h) (k3 m)
    (fun ε h h' => ⟨⟨0, (fm p X m ε h).2 h'⟩, h⟩) δ hδ (hδ.2 _) hd
  exact ⟨δ', ⟨ho, h1⟩, h2⟩
end ProPGrothendieck.SurfaceGroupOuterActions.A

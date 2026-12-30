import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.TriangularRepresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.Calculus

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem algHom_map_symplectic_sum {K A B : Type} [CommRing K] [Ring A] [Ring B] [Algebra K A] [Algebra K B] {g : ℕ} (f : A →ₐ[K] B) (Y Z : Fin g ⊕ Fin g → A) :
    f (mu Y Z) = mu (fun k => f (Y k)) fun k => f (Z k) := by simp [mu]
theorem symplectic_sum_triangular_matrix {C : Type} [Field C] {g : ℕ} (x v y w : Fin g ⊕ Fin g → C) :
    mu (fun k => !![x k, v k; 0, 0]) (fun k => !![y k, w k; 0, 0]) = !![mu x y, mu x w; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mu, Matrix.sum_apply]
theorem triangularRep_eq_zero_of_mem_om {x v : X.I → ℂ_[p]} (h : mu x v = 0) {t} (ht : t ∈ SurfaceRelationIdeal X) : triangularRep ℚ_[p] x v t = 0 := by
  have : SurfaceRelationIdeal X ≤ TwoSidedIdeal.ker (triangularRep ℚ_[p] x v) := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ rfl
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, algHom_map_symplectic_sum]
    simp only [FreeAlgebra.lift_ι_apply]
    rw [symplectic_sum_triangular_matrix, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mu, mul_comm]
  exact (TwoSidedIdeal.mem_ker _).1 (this ht)
theorem exists_lie_triangularRep_eq (fm : GradedRingOneRelation) (gr : WordGrading) {m : ℕ} {δ : X.I → GeneratorFreeAlgebra X} (h : IsHomogeneousLeadingTerm m δ) : ∃ δ' : X.I → GeneratorFreeAlgebra X, IsHomogeneousLeadingTerm m δ' ∧
    (∀ i, δ' i ∈ LieSubalgebra.lieSpan ℚ_[p] (GeneratorFreeAlgebra X) (Set.range (FreeAlgebra.ι ℚ_[p]))) ∧
    ∀ x v : X.I → ℂ_[p], mu x v = 0 → ∀ i, triangularRep ℚ_[p] x v (δ i) = triangularRep ℚ_[p] x v (δ' i) := by
  obtain ⟨e, he⟩ := gr p X
  obtain ⟨δ', a, b, c⟩ := (he _ fun _ => rfl).2.2.2 m δ h
  refine ⟨δ', a, c, fun x v hx i => ?_⟩
  have := triangularRep_eq_zero_of_mem_om hx ((fm p X m (δ - δ') fun i => Submodule.sub_mem _ (h.2 i) (a.2 i)).1 b i)
  rwa [Pi.sub_apply, map_sub, sub_eq_zero] at this
theorem generator_weight_eq_zero_iff {g : ℕ} (o : Fin g) (k) : ncd o k = 0 ↔ k = .inl o := by
  rcases k with k | k <;> simp [ncd]
  split_ifs <;> simp
theorem generator_weight_eq_one_iff {g : ℕ} (o : Fin g) (k) : ncd o k = 1 ↔ k.elim id id ≠ o := by
  rcases k with k | k <;> simp [ncd]
theorem eq_inl_or_eq_inr_or_elim_ne {g : ℕ} (o : Fin g) (k : Fin g ⊕ Fin g) : k = .inl o ∨ k = .inr o ∨ k.elim id id ≠ o := by
  rcases k with k | k <;> simp [em]
theorem symplectic_sum_single_inl {C : Type} [Field C] {g : ℕ} (o : Fin g) (v : Fin g ⊕ Fin g → C) : mu (Pi.single (.inl o) 1) v = v (.inr o) := by
  simp [mu, Pi.single_apply]
theorem triangularRep_entry_mem_span (s1 : LeadingTermLinearity X) (s3 : ∀ m (δ : X.I → GeneratorFreeAlgebra X), IsHomogeneousLeadingTerm m δ → mu δ (FreeAlgebra.ι ℚ_[p]) + mu (FreeAlgebra.ι ℚ_[p]) δ ∈ SurfaceRelationIdeal X) (s4 : LeadingTermSymplecticStability X)
    (fm : GradedRingOneRelation) (gr : WordGrading) (o : Fin X.g) {m : ℕ} (hm : 1 ≤ m)
    (hn : ∀ M δ, IsOffHandleLeadingTerm o m M δ → ∃ s : ℚ_[p], ∀ i k, i.elim id id ≠ o → M i k = scalar _ s i k)
    {δ : X.I → GeneratorFreeAlgebra X} (h : IsHomogeneousLeadingTerm m δ) (u : X.I → ℂ_[p]) (hu : u (.inr o) = 0) :
    (fun i => triangularRep ℚ_[p] (Pi.single (.inl o) 1) u (δ i) 0 1) ∈ Submodule.span ℂ_[p] {Pi.single (.inl o) 1, u} := by
  obtain ⟨δ', h, hl, e⟩ := exists_lie_triangularRep_eq fm gr h
  have hx : mu (Pi.single (.inl o) 1) u = 0 := by rw [symplectic_sum_single_inl, hu]
  simp only [e _ _ hx]
  choose h0 l l1 l2 using fun i => coeff_one_weightPartsHom_eq_ad_pow (ncd o) (.inl o) (generator_weight_eq_zero_iff o) hm (h.2 i) (hl i)
  have ev : ∀ i, triangularRep ℚ_[p] (Pi.single (.inl o) 1) u (δ' i) = !![0, ∑ k, l i k • u k; 0, 0] := fun i => by
    rw [(triangularRep_coeff_weightPartsHom (ncd o) _ u (fun k hk => ⟨Pi.single_eq_of_ne (mt (generator_weight_eq_zero_iff o k).2 hk) _, fun c => by
      rcases eq_inl_or_eq_inr_or_elim_ne o k with rfl | rfl | b
      exacts [absurd ((generator_weight_eq_zero_iff o _).2 rfl) hk, hu, absurd ((generator_weight_eq_one_iff o k).2 b) c]⟩) (δ' i)).1, h0, map_zero, zero_add, l2]
    refine triangularRep_ad_pow_of_strictUpper _ _ _ (by simp) _ _ _ ?_
    have : l i (.inl o) = 0 := by
      by_contra c
      exact (generator_weight_eq_one_iff o _).1 (l1 i _ c) rfl
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.sum_apply, Pi.single_apply, this]
  obtain ⟨s, hs⟩ := hn (of fun i k => if i.elim id id = o then 0 else l i k) _ ⟨fun i k c => by
      simp only [of_apply, ne_eq, ite_eq_left_iff, Classical.not_imp] at c
      exact ⟨c.1, (generator_weight_eq_one_iff o k).1 (l1 i k c.2)⟩, leadingTerm_coeff_weightPartsHom s1 s4 o h 0, fun i hi => by
      rw [iterate_lie_eq_ad_pow (K := ℚ_[p]), add_zero]
      rcases eq_inl_or_eq_inr_or_elim_ne o i with rfl | rfl | b
      · simp [(generator_weight_eq_zero_iff o _).2 rfl, h0]
      · exact absurd rfl hi
      · simp only [(generator_weight_eq_one_iff o i).2 b, l2, of_apply, if_neg b]⟩
  have hb : ∑ k, l (.inr o) k • u k = 0 := by
    have := triangularRep_eq_zero_of_mem_om hx (s3 m δ' h)
    rw [map_add, algHom_map_symplectic_sum, algHom_map_symplectic_sum] at this
    simp only [FreeAlgebra.lift_ι_apply, ev, symplectic_sum_triangular_matrix, symplectic_sum_single_inl] at this
    simpa [mu] using congrFun (congrFun this 0) 1
  refine Submodule.mem_span_pair.2 ⟨∑ k, l (.inl o) k • u k - s • u (.inl o), algebraMap _ _ s, funext fun i => ?_⟩
  rw [ev]
  rcases eq_inl_or_eq_inr_or_elim_ne o i with rfl | rfl | b
  · simp [Algebra.smul_def]
  · simp [hb, hu]
  · have c : i ≠ .inl o := by rintro rfl; exact b rfl
    have : ∀ k, l i k = if i = k then s else 0 := fun k => by simpa [b, diagonal_apply] using hs i k b
    simp only [this, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [c, Algebra.smul_def]
theorem exists_isOffHandleLeadingTerm_not_scalar (s1 : LeadingTermLinearity X) (s3 : ∀ m (δ : X.I → GeneratorFreeAlgebra X), IsHomogeneousLeadingTerm m δ → mu δ (FreeAlgebra.ι ℚ_[p]) + mu (FreeAlgebra.ι ℚ_[p]) δ ∈ SurfaceRelationIdeal X) (s4 : LeadingTermSymplecticStability X)
    (fm : GradedRingOneRelation) (gr : WordGrading) (sz : NeighbourhoodOrbitsDense) (ns : NonScalarLeadingTerm) :
    ∃ m ≥ 1, ∃ (o : Fin X.g) (M δ : _), IsOffHandleLeadingTerm o m M δ ∧ ¬ ∃ s : ℚ_[p], ∀ i k, i.elim id id ≠ o → M i k = scalar _ s i k := by
  obtain ⟨m, hm, δ₀, h, x, v, hx, hv⟩ := ns p X
  let o : Fin X.g := ⟨0, by have := X.sf.1; omega⟩
  refine ⟨m, hm, o, ?_⟩
  by_contra hn
  simp only [not_exists, not_and] at hn
  replace hn : ∀ M δ, IsOffHandleLeadingTerm o m M δ → ∃ s : ℚ_[p], ∀ i k, i.elim id id ≠ o → M i k = scalar _ s i k := fun M δ a => by
    by_contra c
    exact hn M δ a (not_exists.1 c)
  obtain ⟨δ, h, hl, e⟩ := exists_lie_triangularRep_eq fm gr h
  apply hv
  choose L l1 l2 l3 using fun i => exists_poly_triangularRep_upper_right (C := ℂ_[p]) hm (h.2 i) (hl i)
  have e' : (fun i => triangularRep ℚ_[p] x v (δ₀ i) 0 1) = fun i => triangularRep ℚ_[p] x v (δ i) 0 1 := funext fun i => by rw [e x v hx]
  refine e' ▸ mem_span_pair_of_minor_relation (fun i j k => ?_) (by rintro rfl; ext i; simp only [l1, l3]; simp) (by
    rintro c rfl; ext i; simp [l1, mul_left_comm _ c, ← Finset.mul_sum, l2])
  obtain ⟨η, η0, hη⟩ := id s4
  let F : X.I → MvPolynomial (X.I ⊕ X.I) ℂ_[p] := fun i => ∑ k, MvPolynomial.rename .inl (L i k) * .X (.inr k)
  have hF : ∀ x v i, (F i).eval (Sum.elim x v) = triangularRep ℚ_[p] x v (δ i) 0 1 := fun x v i => by
    simp [F, l1, MvPolynomial.eval_rename]
  have := sz p X.g o η (F i * (.X (.inl j) * .X (.inr k) - .X (.inl k) * .X (.inr j)) - .X (.inl i) * (F j * .X (.inr k) - F k * .X (.inr j)) +
    .X (.inr i) * (F j * .X (.inl k) - F k * .X (.inl j))) η0 (fun S hS hs u hu => ?_) x v hx
  · simpa [hF] using this
  obtain ⟨R, hR⟩ : ∃ R, S * R = 1 := ⟨((⟨S, hS⟩ : symplecticGroup _ _)⁻¹).1, congrArg Subtype.val (mul_inv_cancel (⟨S, hS⟩ : symplecticGroup _ _))⟩
  let σ := FreeAlgebra.lift ℚ_[p] (fun j => (∑ k, S j k • FreeAlgebra.ι ℚ_[p] k : GeneratorFreeAlgebra X))
  have hσ : ∀ i, ∑ k, S i k • ∑ j, R k j • σ (δ j) = σ (δ i) := fun i => by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← mul_apply, hR, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 (triangularRep_entry_mem_span s1 s3 s4 fm gr o hm hn (hη S hS hs m δ _ h hσ) (algebraMap _ _ ∘ u) (by simp [hu]))
  have hc : (triangularRep ℚ_[p] (Pi.single (.inl o) 1) (algebraMap _ ℂ_[p] ∘ u)).comp σ = triangularRep ℚ_[p] (algebraMap _ _ ∘ (S · (.inl o))) (algebraMap _ _ ∘ (S *ᵥ u)) := by
    ext1
    ext j a b
    fin_cases a <;> fin_cases b <;> simp [σ, Matrix.sum_apply, Pi.single_apply, mulVec, dotProduct, Algebra.smul_def (A := ℂ_[p]), -Fintype.sum_sum_type]
  have hφ : ∀ i, triangularRep ℚ_[p] (algebraMap _ ℂ_[p] ∘ (S · (.inl o))) (algebraMap _ _ ∘ (S *ᵥ u)) (δ i) 0 1 =
      α * algebraMap _ _ (S i (.inl o)) + β * algebraMap _ _ ((S *ᵥ u) i) := fun i => by
    rw [← hc, AlgHom.comp_apply, ← hσ, map_sum, Matrix.sum_apply]
    simp only [map_smul, Matrix.smul_apply, ← congrFun hαβ]
    simp [Pi.single_apply, mulVec, dotProduct, Algebra.smul_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm, mul_comm, -Fintype.sum_sum_type]
  rw [Sum.comp_elim]
  simp only [map_add, map_sub, map_mul, hF, hφ, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, Function.comp]
  ring
end
theorem nonscalarOffHandleTermExists_of_nonScalarLeadingTerm (sk : LeadingTermCalculusRules) (fm : GradedRingOneRelation) (gr : WordGrading) (sz : NeighbourhoodOrbitsDense) (ns : NonScalarLeadingTerm) : NonscalarOffHandleTermExists := fun p _ X =>
  exists_isOffHandleLeadingTerm_not_scalar (sk p X).1 (sk p X).2.2.1 (sk p X).2.2.2 fm gr sz ns
end ProPGrothendieck.SurfaceGroupOuterActions.A

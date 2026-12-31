import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {K I : Type} [CommRing K] (δ : I → FreeAlgebra K I)
def n1_D (t : FreeAlgebra K I) : FreeAlgebra K I :=
  TrivSqZeroExt.snd (FreeAlgebra.lift K (A := DualNumber (FreeAlgebra K I)) (fun k => .inl (FreeAlgebra.ι K k) + .inr (δ k)) t)
def n1_Is (D : FreeAlgebra K I → FreeAlgebra K I) : Prop := IsLinearMap K D ∧ (∀ a t, D (a * t) = a * D t + D a * t) ∧ ∀ k, D (FreeAlgebra.ι K k) = δ k
theorem n1_is : n1_Is δ (n1_D δ) := by
  have f t : TrivSqZeroExt.fst (FreeAlgebra.lift K (A := DualNumber (FreeAlgebra K I)) (fun k => .inl (FreeAlgebra.ι K k) + .inr (δ k)) t) = t :=
    AlgHom.congr_fun (show (TrivSqZeroExt.fstHom K _ _).comp (FreeAlgebra.lift K (A := DualNumber (FreeAlgebra K I)) (fun k => .inl (FreeAlgebra.ι K k) + .inr (δ k))) = AlgHom.id K _ by ext; simp) t
  exact ⟨⟨fun a b => by simp [n1_D], fun c a => by simp [n1_D]⟩, fun a t => by simp only [n1_D, map_mul, DualNumber.snd_mul, f], fun k => by simp [n1_D]⟩
variable {δ} {D : FreeAlgebra K I → FreeAlgebra K I} (hD : n1_Is δ D)
include hD in
theorem derivation_iterate_lie_of_eq_zero {a : FreeAlgebra K I} (h : D a = 0) (m : ℕ) (t : FreeAlgebra K I) : D ((fun t => ⁅a, t⁆)^[m] t) = (fun t => ⁅a, t⁆)^[m] (D t) :=
  (Function.Semiconj.iterate_right (f := D) (fun t => by simp [Ring.lie_def, hD.1.map_sub, hD.2.1, h]) m) t
include hD in
theorem n1_lin [Fintype I] (c : I → K) : D (∑ k, c k • FreeAlgebra.ι K k) = ∑ k, c k • δ k :=
  (map_sum (hD.1.mk' D) _ _).trans (Finset.sum_congr rfl fun k _ => by rw [map_smul, IsLinearMap.mk'_apply, hD.2.2])
theorem n1_ad {A : Type} [Ring A] [Algebra K A] (a : A) (m : ℕ) : (fun t => ⁅a, t⁆)^[m] = ⇑(LieAlgebra.ad K A a ^ m) := by
  rw [Module.End.coe_pow]; rfl
theorem sum_smul_sum_smul_eq_matrix_mul {A : Type} [AddCommGroup A] [Module K A] [Fintype I] (S T : Matrix I I K) (a : I → A) (i : I) : ∑ k, S i k • ∑ j, T k j • a j = ∑ j, (S * T) i j • a j := by
  simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]; exact Finset.sum_comm
theorem n1_mu {A : Type} [Ring A] [Algebra K A] {g : ℕ} (a b : Fin g ⊕ Fin g → A) : mu a b = -∑ i, a i * ∑ j, J (Fin g) K i j • b j := by
  simp [mu, J, one_apply, ite_smul, sub_eq_add_neg, Finset.sum_add_distrib, add_comm]
theorem symplectic_sum_invariant_symplecticGroup {A : Type} [Ring A] [Algebra K A] {g : ℕ} {S : Matrix _ _ K} (h : S ∈ symplecticGroup (Fin g) K) (a b : Fin g ⊕ Fin g → A) :
    mu (fun i => ∑ k, S i k • a k) (fun i => ∑ k, S i k • b k) = mu a b := by
  rw [n1_mu (K := K), n1_mu (K := K)]
  conv_rhs => rw [← SymplecticGroup.mem_iff'.1 h, Matrix.mul_assoc]
  simp only [← sum_smul_sum_smul_eq_matrix_mul Sᵀ, sum_smul_sum_smul_eq_matrix_mul (J _ _) S, transpose_apply]
  simp only [Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.mul_sum]
  simp only [mul_smul_comm]
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {o : Fin X.g}
theorem n1_zero (m : ℕ) : IsHomogeneousLeadingTerm m (0 : X.I → GeneratorFreeAlgebra X) := ⟨⟨0, fun f _ i => by simp [ev]⟩, fun _ => zero_mem _⟩
theorem n1_mul {A B : Matrix X.I X.I ℚ_[p]} (a : IsSupportedOffHandle o A) (b : IsSupportedOffHandle o B) : IsSupportedOffHandle o (A * B) := fun i k h => by
  rw [mul_apply] at h
  obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨(a _ _ (left_ne_zero_of_mul h)).1, (b _ _ (right_ne_zero_of_mul h)).2⟩
theorem n1_add {A B : Matrix X.I X.I ℚ_[p]} (c : ℚ_[p]) (a : IsSupportedOffHandle o A) (b : IsSupportedOffHandle o B) : IsSupportedOffHandle o (A + c • B) := fun i k h => by
  by_cases e : A i k = 0
  · exact b i k fun e' => h (by simp [e, e'])
  · exact a i k e
theorem derivation_leadingTerm_eq_ad_pow {m l A B δ δ' D} (hD : n1_Is δ D) (a : IsOffHandleLeadingTerm o m A δ) (b : IsOffHandleLeadingTerm o l B δ') (i) (hi : i ≠ .inr o) :
    D (δ' i) = (LieAlgebra.ad ℚ_[p] _ (FreeAlgebra.ι ℚ_[p] (.inl o : X.I)) ^ (l + m)) (∑ k, (B * A) i k • FreeAlgebra.ι ℚ_[p] k) := by
  have z : D (FreeAlgebra.ι ℚ_[p] (.inl o : X.I)) = 0 := by
    have e k : A (.inl o) k = 0 := by_contra fun h => (a.1 _ _ h).1 rfl
    simp [hD.2.2, a.2.2 (.inl o) Sum.inl_ne_inr, e, n1_ad (K := ℚ_[p])]
  rw [b.2.2 i hi, derivation_iterate_lie_of_eq_zero hD z, n1_lin hD, n1_ad (K := ℚ_[p]), pow_add, Module.End.mul_apply, ← sum_smul_sum_smul_eq_matrix_mul, map_sum (_ ^ m)]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  by_cases e : B i k = 0
  · simp [e]
  · rw [map_smul, a.2.2 k (by rintro rfl; exact (b.1 _ _ e).2 rfl), n1_ad (K := ℚ_[p])]
end
theorem n1_core (sk : ForAllFrattiniTrivialActions fun p _ X => (∀ m (δ δ' : X.I → GeneratorFreeAlgebra X) (c : ℚ_[p]), IsHomogeneousLeadingTerm m δ → IsHomogeneousLeadingTerm m δ' → IsHomogeneousLeadingTerm m (δ + c • δ')) ∧
    (∃ D : (X.I → GeneratorFreeAlgebra X) → GeneratorFreeAlgebra X → GeneratorFreeAlgebra X, (∀ δ, n1_Is δ (D δ)) ∧ ∀ m m' (δ δ' : X.I → GeneratorFreeAlgebra X), IsHomogeneousLeadingTerm m δ → IsHomogeneousLeadingTerm m' δ' → IsHomogeneousLeadingTerm (m + m') fun i => D δ (δ' i) - D δ' (δ i)) ∧
    ∃ η > 0, ∀ S ∈ symplecticGroup (Fin X.g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ m (δ δ' : X.I → GeneratorFreeAlgebra X), IsHomogeneousLeadingTerm m δ →
      (∀ i, ∑ k, S i k • δ' k = FreeAlgebra.lift ℚ_[p] (fun j => (∑ k, S j k • FreeAlgebra.ι ℚ_[p] k : GeneratorFreeAlgebra X)) (δ i)) → IsHomogeneousLeadingTerm m δ') (gr : WordGrading) (sp : HandleSymplecticLieAlgebra) (nc : NonscalarOffHandleTermExists) (nd : EvenSymplecticOffHandleTerm) : N1 := by
  intro p _ X
  obtain ⟨s1, ⟨D, hD, s2⟩, η, η0, s4⟩ := sk p X
  obtain ⟨e, g3⟩ := gr p X
  obtain ⟨-, -, g3, -⟩ := g3 _ fun _ => rfl
  obtain ⟨m, m1, o, B, β, hB, nB⟩ := nc p X
  have ad m A B δ δ' (c : ℚ_[p]) (a : IsOffHandleLeadingTerm o m A δ) (b : IsOffHandleLeadingTerm o m B δ') : IsOffHandleLeadingTerm o m (A + c • B) (δ + c • δ') := ⟨n1_add c a.1 b.1, s1 m δ δ' c a.2.1 b.2.1, fun i hi => by
    simp only [Pi.add_apply, Pi.smul_apply, a.2.2 i hi, b.2.2 i hi, n1_ad (K := ℚ_[p]), Matrix.add_apply, Matrix.smul_apply, add_smul, Finset.sum_add_distrib, map_add, smul_assoc, ← Finset.smul_sum, map_smul]⟩
  have z m : IsOffHandleLeadingTerm o m 0 0 := ⟨fun _ _ h => absurd rfl h, n1_zero m, fun i _ => by simp [n1_ad (K := ℚ_[p])]⟩
  let N (m : ℕ) : Submodule ℚ_[p] (Matrix X.I X.I ℚ_[p]) :=
    { carrier := {M | ∃ δ, IsOffHandleLeadingTerm o m M δ}
      zero_mem' := ⟨0, z m⟩
      add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by simpa only [one_smul] using ad m _ _ _ _ 1 a b⟩
      smul_mem' := fun c _ ⟨_, b⟩ => ⟨_, by simpa only [zero_add] using ad m _ _ _ _ c (z m) b⟩ }
  have br m l : ∀ A ∈ N m, ∀ B ∈ N l, ⁅A, B⁆ ∈ N (m + l) := by
    rintro A ⟨δ, a⟩ B ⟨δ', b⟩
    refine ⟨_, ?_, add_comm l m ▸ s2 l m δ' δ b.2.1 a.2.1, fun i hi => ?_⟩
    · simpa only [Ring.lie_def, neg_one_smul, sub_eq_add_neg] using n1_add (-1) (n1_mul a.1 b.1) (n1_mul b.1 a.1)
    · rw [derivation_leadingTerm_eq_ad_pow (hD _) a b i hi, derivation_leadingTerm_eq_ad_pow (hD _) b a i hi, add_comm l m, n1_ad (K := ℚ_[p]), ← map_sub, ← Finset.sum_sub_distrib]
      simp only [Ring.lie_def, Matrix.sub_apply, sub_smul]
  obtain ⟨k, k1, k2, k3⟩ := (sp ℚ_[p] X.g (· ≠ o)).2.2.2 N (fun m A a B b => by simpa only [zero_add] using br 0 m A ⟨_, a.2, g3 A a.1, fun _ _ => rfl⟩ B b) br m m1 B ⟨β, hB⟩ hB.1 nB
  refine ⟨k, k1, k2, o, η, η0, fun S hS nS y hy l l1 M hM oM => ?_⟩
  obtain ⟨δ₀, d0⟩ := k3 l l1 M ⟨hM, oM⟩
  obtain ⟨δ, d1, d2, d3⟩ := nd p X o (k * l) M δ₀ (Nat.mul_pos k1 l1) (k2.mul_right l) hM d0
  obtain rfl := funext hy
  set ψ := FreeAlgebra.lift ℚ_[p] fun j : X.I => (∑ k, S j k • FreeAlgebra.ι ℚ_[p] k : GeneratorFreeAlgebra X) with hψ
  have q i : ψ (FreeAlgebra.ι ℚ_[p] i) = ∑ k, S i k • FreeAlgebra.ι ℚ_[p] k := FreeAlgebra.lift_ι_apply _ _
  have e i : ∑ k, S i k • ∑ j, S⁻¹ k j • ψ (δ j) = ψ (δ i) := by
    rw [sum_smul_sum_smul_eq_matrix_mul, mul_nonsing_inv _ (SymplecticGroup.symplectic_det hS)]
    simp only [one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine ⟨fun k => ∑ j, S⁻¹ k j • ψ (δ j), s4 S hS nS _ δ _ d1.2.1 e, fun i hi => ?_, ?_, fun φ i => ?_⟩
  · rw [e, d1.2.2 i hi, Function.Semiconj.iterate_right (f := ψ) (gb := fun t => ⁅ψ (FreeAlgebra.ι ℚ_[p] (.inl o)), t⁆) (fun t => by simp only [Ring.lie_def, map_sub, map_mul]) _ _]
    simp only [map_sum, map_smul, q]
  · rw [← symplectic_sum_invariant_symplecticGroup hS, ← symplectic_sum_invariant_symplecticGroup hS (FreeAlgebra.ι ℚ_[p])]
    simp only [e, ← q]
    simpa only [mu, map_add, map_sum, map_sub, map_mul, map_zero] using congrArg ψ d2
  · have := d3 (φ.comp ψ)
    simp only [AlgHom.comp_apply] at this
    simp only [map_sum, map_smul, this, smul_zero, Finset.sum_const_zero]
end ProPGrothendieck.SurfaceGroupOuterActions.A

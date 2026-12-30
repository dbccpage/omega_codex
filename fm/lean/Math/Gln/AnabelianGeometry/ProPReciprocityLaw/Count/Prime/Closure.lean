import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Prime
open Filter Matrix

variable {G k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {F : Filter G} {r : ℕ}

variable (k V) in
def polynomials : Subalgebra k (V → k) := Algebra.adjoin k (Set.range fun f : Module.Dual k V => ⇑f)

theorem dual_mem_polynomials (f : Module.Dual k V) : ⇑f ∈ polynomials k V :=
  Algebra.subset_adjoin ⟨f, rfl⟩

theorem comp_mem_polynomials {P : W → k} (h : P ∈ polynomials k W) (L : V →ₗ[k] W) :
    P ∘ L ∈ polynomials k V := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h.choose_spec ▸ dual_mem_polynomials (h.choose ∘ₗ L)
  | algebraMap c => exact (polynomials k V).algebraMap_mem c
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem h h'

theorem exists_mvPolynomial {ι : Type} [Fintype ι] {P : (ι → k) → k} (h : P ∈ polynomials k _) :
    ∃ Q : MvPolynomial ι k, ∀ y, P y = Q.eval y := by
  classical
  induction h using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨f, rfl⟩ := h
    exact ⟨∑ i, .X i * .C (f fun j => if i = j then 1 else 0), fun y => by
      simpa using f.pi_apply_eq_sum_univ y⟩
  | algebraMap c => exact ⟨.C c, by simp⟩
  | add _ _ _ _ h h' => exact h.elim fun Q h => h'.elim fun Q' h' => ⟨Q + Q', by simp [h, h']⟩
  | mul _ _ _ _ h h' => exact h.elim fun Q h => h'.elim fun Q' h' => ⟨Q * Q', by simp [h, h']⟩

variable (k F) in
def Specialises (x y : G → V) : Prop :=
  ∀ᶠ σ in F, ∀ P ∈ polynomials k V, (∀ᶠ τ in F, P (x τ) = 0) → P (y σ) = 0

theorem Specialises.map {x y : G → V} (h : Specialises k F x y) (L : V →ₗ[k] W) {x' y' : G → W}
    (hx : ∀ᶠ σ in F, L (x σ) = x' σ) (hy : ∀ᶠ σ in F, L (y σ) = y' σ) : Specialises k F x' y' := by
  filter_upwards [h, hy] with σ h hy P hP h0
  exact hy ▸ h _ (comp_mem_polynomials hP L) (by filter_upwards [hx, h0] with τ hx h0; rwa [← hx] at h0)

theorem specialises_of_ideal {K K' ι : Type} [Field K] [Field K'] [Algebra ℚ K] [Algebra ℚ K'] [Fintype ι]
    (e : K →+* k) (e' : K' →+* k) {x : G → ι → K} {y : G → ι → K'} {I : Set (MvPolynomial ι ℚ)}
    (hx : ∀ Q : MvPolynomial ι K, (∀ᶠ σ in F, Q.eval (x σ) = 0) →
      Q ∈ Ideal.span (MvPolynomial.map (algebraMap ℚ K) '' I))
    (hy : ∀ᶠ σ in F, ∀ Q ∈ I, (Q.map (algebraMap ℚ K')).eval (y σ) = 0) :
    Specialises k F (fun σ => e ∘ x σ) fun σ => e' ∘ y σ := by
  let _ := e.toAlgebra
  filter_upwards [hy] with σ hy P hP h0
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial hP
  obtain ⟨Q, rfl⟩ := (MvPolynomial.algebraTensorAlgEquiv K k).surjective Q
  let b := Module.Free.chooseBasis K k
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b Q
  replace hQ (z) : P z = ∑ i ∈ c.support, (c i).eval₂ e z * b i := by
    simp [hQ, Finsupp.sum, mul_comm, RingHom.algebraMap_toAlgebra]
  refine (hQ _).trans (Finset.sum_eq_zero fun i hi => mul_eq_zero_of_left ?_ _)
  refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval₂Hom e (e' ∘ y σ)))).2 ?_
    (hx (c i) (h0.mono fun τ h => ?_))
  · rintro _ ⟨Q, hQ, rfl⟩
    change MvPolynomial.eval₂ _ _ _ = 0
    rw [MvPolynomial.eval₂_map, RingHom.ext_rat (e.comp _) (e'.comp (algebraMap ℚ K')),
      ← MvPolynomial.eval₂_map, ← MvPolynomial.eval₂_comp, hy Q hQ, map_zero]
  · refine linearIndependent_iff'.1 b.linearIndependent _ (fun i => (c i).eval (x τ)) ?_ i hi
    simp only [hQ, ← MvPolynomial.eval₂_comp] at h
    exact h

def IsPolynomial (M : V → Mat r k) : Prop := ∀ i j, (fun v => M v i j) ∈ polynomials k V

namespace IsPolynomial
variable {M N : V → Mat r k}

theorem const (X : Mat r k) : IsPolynomial fun _ : V => X :=
  fun i j => (polynomials k V).algebraMap_mem (X i j)

theorem linear (L : V →ₗ[k] Mat r k) : IsPolynomial L :=
  fun i j => dual_mem_polynomials (entryLinearMap k k i j ∘ₗ L)

theorem sub (hM : IsPolynomial M) (hN : IsPolynomial N) : IsPolynomial fun v => M v - N v :=
  fun i j => sub_mem (hM i j) (hN i j)

theorem mul (hM : IsPolynomial M) (hN : IsPolynomial N) : IsPolynomial fun v => M v * N v := fun i j => by
  simpa only [Finset.sum_fn, Pi.mul_apply, Matrix.mul_apply] using
    sum_mem (t := .univ) fun a _ => mul_mem (hM i a) (hN a j)

theorem adjugate (hM : IsPolynomial M) : IsPolynomial fun v => (M v).adjugate := fun i j => by
  let A : Mat r (polynomials k V) := fun i j => ⟨_, hM i j⟩
  convert (A.adjugate i j).2 with v
  exact (congrFun₂ (((Pi.evalRingHom _ v).comp (polynomials k V).val.toRingHom).map_adjugate A) i j).symm

theorem dual (hM : IsPolynomial M) (f : Module.Dual k (Mat r k)) :
    (fun v => f (M v)) ∈ polynomials k V := by
  convert sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ =>
    Subalgebra.smul_mem _ (hM i j) (f (single i j 1)) with v
  conv_lhs => rw [matrix_eq_sum_single (M v)]
  simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (f _)]
  simp only [← smul_eq_mul, ← map_smul]
  simp

theorem map (hM : IsPolynomial M) (f : Mat r k →ₗ[k] Mat r k) : IsPolynomial fun v => f (M v) :=
  fun i j => hM.dual (entryLinearMap k k i j ∘ₗ f)

theorem conj (hM : IsPolynomial M) (X : Mat r k) : IsPolynomial fun v => M v * X * (M v).adjugate :=
  (hM.mul (const X)).mul hM.adjugate

theorem det_smul (hM : IsPolynomial M) (hN : IsPolynomial N) : IsPolynomial fun v => (M v).det • N v := by
  simpa [mul_adjugate] using (hM.mul hM.adjugate).mul hN

end IsPolynomial

theorem Specialises.mem {x y : G → V} (h : Specialises k F x y) (U : Submodule k (Mat r k)) :
    ∀ᶠ σ in F, ∀ M, IsPolynomial M → (∀ᶠ τ in F, M (x τ) ∈ U) → M (y σ) ∈ U :=
  h.mono fun _ h _ hM hU => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun f hf =>
    h _ (hM.dual f) (hU.mono fun _ => (U.mem_dualAnnihilator f).1 hf _)

variable {ρ ρ' π π' : G → Mat r k}

theorem Specialises.isFull (h : Specialises k F ρ ρ') (full : IsFull F ρ') : IsFull F ρ := by
  refine fun U hU stable => full U hU ?_
  have key (A X : Mat r k) : A * X * A⁻¹ ∈ U ↔ A.det • (A * X * A.adjugate) ∈ U := by
    by_cases h : A.det = 0 <;> simp [inv_def, h, U.smul_mem_iff]
  simp only [key] at stable ⊢
  have hA := IsPolynomial.linear (.id (R := k) (M := Mat r k))
  exact (h.mem U).mono fun σ h X hX => h _ (hA.det_smul (hA.conj X)) (stable.mono fun _ h => h X hX)

theorem Specialises.isLinked (h : Specialises k F (fun σ => (ρ σ, π σ)) fun σ => (ρ' σ, π' σ))
    (hu : ∀ᶠ σ in F, (ρ σ).det ≠ 0 ∧ (π σ).det ≠ 0) (hu' : ∀ᶠ σ in F, (ρ' σ).det ≠ 0 ∧ (π' σ).det ≠ 0)
    (link : IsLinked F ρ π) : IsLinked F ρ' π' := by
  obtain ⟨f, hf⟩ := link
  have key {A B : Mat r k} (h : A.det ≠ 0 ∧ B.det ≠ 0) (X) : f (A * X * A⁻¹) = B * f X * B⁻¹ ↔
      B.det • f (A * X * A.adjugate) - A.det • (B * f X * B.adjugate) = 0 := by
    simp only [inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, map_smul]
    rw [inv_smul_eq_iff₀ h.1, smul_comm, eq_inv_smul_iff₀ h.2, sub_eq_zero]
  have hA := IsPolynomial.linear (.fst k (Mat r k) (Mat r k))
  have hB := IsPolynomial.linear (.snd k (Mat r k) (Mat r k))
  refine ⟨f, ((h.mem (r := r) ⊥).and hu').mono fun σ h X => (key h.2 X).2 ?_⟩
  exact h.1 _ ((hB.det_smul ((hA.conj X).map f.toLinearMap)).sub (hA.det_smul (hB.conj (f X))))
    ((hu.and hf).mono fun _ h => (key h.1 X).1 (h.2 X))

theorem isLinked_of_conj {S T : Mat r k} (h : S * T = 1) (link : IsLinked F ρ fun σ => S * π σ * T) :
    IsLinked F ρ π := by
  obtain ⟨f, hf⟩ := link
  have h' := mul_eq_one_comm.1 h
  refine ⟨f.trans (MulSemiringAction.toAlgEquiv k _ (ConjAct.toConjAct (Units.mk T S h' h))).toLinearEquiv,
    hf.mono fun σ hf X => show T * f _ * S = _ * (T * f X * S) * _ from ?_⟩
  simp only [hf, Matrix.mul_inv_rev, inv_eq_left_inv h, inv_eq_left_inv h', ← mul_assoc, h', one_mul]
  simp only [mul_assoc, h', mul_one]

variable {k' : Type} [Field k'] (e : k ≃+* k')

theorem mapMatrix_smul (c : k) (A : Mat r k) : e.mapMatrix (c • A) = e c • e.mapMatrix A := by
  ext; simp

theorem mapMatrix_inv (A : Mat r k) : e.mapMatrix A⁻¹ = (e.mapMatrix A)⁻¹ := by
  simp only [inv_def, Ring.inverse_eq_inv, mapMatrix_smul, map_inv₀, e.map_det]
  exact congrArg _ (e.toRingHom.map_adjugate A)

theorem isFull_map (h : IsFull F ρ) : IsFull F fun σ => e.mapMatrix (ρ σ) := by
  intro U
  let L : Mat r k →ₛₗ[e.toRingHom] Mat r k' := ⟨⟨e.mapMatrix, map_add _⟩, mapMatrix_smul e⟩
  have hL (X) : L X = e.mapMatrix X := rfl
  have ht (X : Mat r k) : (e.mapMatrix X).trace = e X.trace := by simp [trace]
  simpa only [Submodule.eq_bot_iff, (e.mapMatrix (m := Fin r)).surjective.forall, Submodule.mem_comap, hL,
    map_mul, mapMatrix_inv, ht, EmbeddingLike.map_eq_zero_iff] using h (U.comap L)

theorem isLinked_map (h : IsLinked F ρ π) :
    IsLinked F (fun σ => e.mapMatrix (ρ σ)) fun σ => e.mapMatrix (π σ) := by
  obtain ⟨f, hf⟩ := h
  let f' := e.mapMatrix.symm.toAddEquiv.trans (f.toAddEquiv.trans e.mapMatrix.toAddEquiv)
  have key (X) : f' (e.mapMatrix X) = e.mapMatrix (f X) :=
    congrArg (e.mapMatrix ∘ f) (e.mapMatrix.symm_apply_apply X)
  refine ⟨f'.toLinearEquiv (e.surjective.forall.2 fun c => e.mapMatrix.surjective.forall.2 fun X => ?_),
    hf.mono fun σ hf => e.mapMatrix.surjective.forall.2 fun X => ?_⟩
  · simp only [← mapMatrix_smul, key, map_smul]
  · simp only [AddEquiv.coe_toLinearEquiv, ← mapMatrix_inv, ← map_mul, key, hf]

end MainClauses.AnabelianReciprocity.ProP.Count.Prime

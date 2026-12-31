import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.ArtinMap
open scoped NumberField TensorProduct Classical ComplexConjugate Matrix
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Ct
section syl
variable {n : Type} [Fintype n] [DecidableEq n]
theorem diag_of {R : Type} [Field R] {d : n → R} (hd : Function.Injective d) {G : Matrix n n R}
    (h : G * diagonal d = diagonal d * G) : G = diagonal G.diag := by
  ext a b
  by_cases e : a = b
  · subst e; simp
  · have := congrFun (congrFun h a) b
    rw [mul_diagonal, diagonal_mul, mul_comm (d a)] at this
    rw [diagonal_apply_ne _ e]
    by_contra c
    exact e (hd (mul_left_cancel₀ c this)).symm
theorem qf (l : n → ℝ) (v : n → ℂ) : star v ⬝ᵥ diagonal (fun a => (l a : ℂ)) *ᵥ v = (∑ a, l a * ‖v a‖ ^ 2 : ℝ) := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, Complex.star_def, Complex.conj_mul']; simp
theorem card_pos_le_of_congruent_diagonal {l m : n → ℝ} {y : Matrix n n ℂ} (h : diagonal (fun a => (l a : ℂ)) = yᴴ * diagonal (fun a => (m a : ℂ)) * y) :
    (Finset.univ.filter fun a => 0 < l a).card ≤ (Finset.univ.filter fun a => 0 < m a).card := by
  let X : ({a // 0 < l a} → ℂ) →ₗ[ℂ] n → ℂ := LinearMap.pi fun a => if h : 0 < l a then .proj ⟨a, h⟩ else 0
  let T := LinearMap.funLeft ℂ ℂ (Subtype.val : {a // 0 < m a} → n) ∘ₗ y.mulVecLin ∘ₗ X
  have hX : ∀ v a, X v a = if h : 0 < l a then v ⟨a, h⟩ else 0 := fun v a => by
    simp only [X, LinearMap.pi_apply]; split_ifs <;> rfl
  have : Function.Injective T := (injective_iff_map_eq_zero _).2 fun v hv => by
    have e := qf l (X v)
    rw [h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, qf, Complex.ofReal_inj] at e
    have p : ∀ a ∈ Finset.univ, 0 ≤ l a * ‖X v a‖ ^ 2 := fun a _ => by
      rw [hX]; split_ifs with c
      · positivity
      · simp
    have z := (Finset.sum_eq_zero_iff_of_nonneg p).1 (le_antisymm (e ▸ Finset.sum_nonpos fun a _ => by
      by_cases c : 0 < m a
      · rw [show (y *ᵥ X v) a = 0 from congrFun hv ⟨a, c⟩]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) (sq_nonneg _)) (Finset.sum_nonneg p))
    ext a
    have := z a.1 (Finset.mem_univ _)
    rw [hX, dif_pos a.2] at this
    simpa [a.2.ne'] using this
  simpa [Fintype.card_subtype] using LinearMap.finrank_le_finrank_of_injective this
theorem sylvester_inertia_iff_card_pos_eq {l m : n → ℝ} (hl : ∀ a, l a ≠ 0) (hm : ∀ a, m a ≠ 0) :
    (∃ y : GL n ℂ, diagonal (fun a => (l a : ℂ)) = y.valᴴ * diagonal (fun a => (m a : ℂ)) * y.val) ↔
    (Finset.univ.filter fun a => 0 < l a).card = (Finset.univ.filter fun a => 0 < m a).card := by
  refine ⟨fun ⟨y, h⟩ => le_antisymm (card_pos_le_of_congruent_diagonal h) ?_, fun h => ?_⟩
  · refine card_pos_le_of_congruent_diagonal (y := (y⁻¹).val) ?_
    rw [h, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul, mul_assoc, y.mul_inv]; simp
  · obtain ⟨e⟩ : Nonempty ({a // 0 < l a} ≃ {a // 0 < m a}) :=
      ⟨Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using h)⟩
    let τ := e.extendSubtype
    have p : ∀ a, 0 < l a / m (τ a) := fun a => by
      by_cases c : 0 < l a
      · exact div_pos c (e.extendSubtype_mem a c)
      · exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 c) (hl a))
          (lt_of_le_of_ne (not_lt.1 (e.extendSubtype_not_mem a c)) (hm _))
    let y : Matrix n n ℂ := (diagonal fun a => (√(l a / m (τ a)) : ℂ)).submatrix τ.symm id
    have e : diagonal (fun a => (l a : ℂ)) = yᴴ * diagonal (fun a => (m a : ℂ)) * y := by
      rw [show diagonal (fun a => (m a : ℂ)) = (diagonal fun a => (m (τ a) : ℂ)).submatrix τ.symm τ.symm by
        rw [submatrix_diagonal_equiv]; simp [Function.comp_def], conjTranspose_submatrix, submatrix_mul_equiv,
        submatrix_mul_equiv, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal, submatrix_id_id]
      congr 1; ext a
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      norm_cast
      rw [mul_right_comm, Real.mul_self_sqrt (p a).le, div_mul_cancel₀ _ (hm _)]
    refine ⟨GeneralLinearGroup.mkOfDetNeZero y fun c => ?_, e⟩
    have := congrArg det e
    simp [c, Finset.prod_eq_zero_iff, hl] at this
end syl
theorem indep {E B R M : Type} [Field E] [Ring B] [Algebra E B] [Algebra.IsCentral E B] [IsSimpleRing B]
    [Field R] [Algebra E R] [Ring M] [Nontrivial M] [Algebra R M] [Algebra E M] [IsScalarTower E R M] (ψ : B →ₐ[E] M) {ι : Type}
    {c : ι → R} (hc : LinearIndependent E c) (s : Finset ι) :
    ∀ b : ι → B, ∑ j ∈ s, c j • ψ (b j) = 0 → ∀ j ∈ s, b j = 0 := by
  induction s using Finset.strongInduction with | _ s ih => ?_
  intro b hb j hj
  by_contra h0
  let I := TwoSidedIdeal.mk' {x | ∃ b : ι → B, ∑ j ∈ s, c j • ψ (b j) = 0 ∧ b j = x} ⟨0, by simp⟩
    (by rintro _ _ ⟨b, h, rfl⟩ ⟨b', h', rfl⟩; exact ⟨b + b', by simp [Finset.sum_add_distrib, h, h'], rfl⟩)
    (by rintro _ ⟨b, h, rfl⟩; exact ⟨-b, by simp [h], rfl⟩)
    (by rintro x _ ⟨b, h, rfl⟩
        exact ⟨fun k => x * b k, by simp only [map_mul, ← mul_smul_comm, ← Finset.mul_sum, h, mul_zero], rfl⟩)
    (by rintro _ x ⟨b, h, rfl⟩
        exact ⟨fun k => b k * x, by simp only [map_mul, ← smul_mul_assoc, ← Finset.sum_mul, h, zero_mul], rfl⟩)
  obtain ⟨b, hb, h1⟩ := (TwoSidedIdeal.mem_mk' ..).1
    (IsSimpleRing.one_mem_of_ne_zero_mem I h0 ((TwoSidedIdeal.mem_mk' ..).2 ⟨b, hb, rfl⟩))
  have : ∀ k ∈ s, ∃ a, b k = algebraMap E B a := fun k hk => (Algebra.IsCentral.mem_center_iff E).1
    (Subalgebra.mem_center_iff.2 fun x => by
      by_cases e : k = j
      · simp [e, h1]
      refine sub_eq_zero.1 (ih _ (Finset.erase_ssubset hj) (fun k => x * b k - b k * x) ?_ k (by simp [e, hk]))
      rw [Finset.sum_erase _ (by simp [h1])]
      simp only [map_sub, map_mul, smul_sub, Finset.sum_sub_distrib]
      simp only [← mul_smul_comm (_ : R) (ψ x), ← smul_mul_assoc _ _ (ψ x), ← Finset.mul_sum, ← Finset.sum_mul, hb]
      simp)
  choose! a ha using this
  have z := linearIndependent_iff'.1 hc s a ((algebraMap R M).injective (by
    rw [map_zero, ← hb, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ha k hk, ψ.commutes, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      Algebra.commutes])) j hj
  rw [ha j hj, z, map_zero] at h1
  exact zero_ne_one h1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
theorem exPsi (hN : 0 < N) (i : A.I) : letI := (A.φ i).toAlgebra
    ∃ Ψ : ℂ ⊗[E] 𝔅 ≃ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ, ∀ b, Ψ (1 ⊗ₜ b) = A.ψ i b := by
  let _ := (A.φ i).toAlgebra
  have := A.central
  have := A.simple
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let ψ : 𝔅 →ₐ[E] Matrix (Fin N) (Fin N) ℂ := ⟨A.ψ i, A.scal i⟩
  let Ψ := Algebra.TensorProduct.lift (Algebra.ofId ℂ _) ψ fun x y => Algebra.commutes _ _
  have e : ∀ x b, Ψ (x ⊗ₜ b) = x • ψ b := fun x b => by rw [Algebra.smul_def]; rfl
  have inj : Function.Injective Ψ := (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left (Module.Basis.ofVectorSpace E ℂ) x
    rw [Finsupp.sum, map_sum] at hx
    simp only [e] at hx
    exact Finset.sum_eq_zero fun j hj => by
      rw [indep ψ (Module.Basis.ofVectorSpace E ℂ).linearIndependent _ _ hx j hj]; exact TensorProduct.tmul_zero _ _
  refine ⟨.ofBijective Ψ ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Ψ.toLinearMap) ?_).1 inj⟩,
    fun b => (e 1 b).trans (one_smul _ _)⟩
  rw [Module.finrank_baseChange, A.dim, Module.finrank_matrix]; simp [sq]
variable {K : Type} [Field K] [NumberField K] [Algebra E K] (ι : K →ₐ[E] 𝔅) {g : K}
theorem exists_common_eigenvector_of_embedding (hN : 0 < N) (hg : Algebra.adjoin E {g} = ⊤) (i : A.I) (σ : K →+* ℂ)
    (hσ : σ.comp (algebraMap E K) = A.φ i) : ∃ v ≠ 0, ∀ y, A.ψ i (ι y) *ᵥ v = σ y • v := by
  let _ := (A.φ i).toAlgebra
  have : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  have := A.simple
  obtain ⟨Ψ, hΨ⟩ := exPsi A hN i
  let χ : ℂ ⊗[E] K →ₐ[ℂ] ℂ := Algebra.TensorProduct.lift (AlgHom.id _ _) ⟨σ, RingHom.congr_fun hσ⟩ fun _ _ => .all _ _
  let j := Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) ι
  have hj : Function.Injective j := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) ι.toLinearMap
    ι.toRingHom.injective
  let u : ℂ ⊗[E] K := 1 ⊗ₜ g - algebraMap _ _ (σ g)
  obtain ⟨w, hw, w0⟩ : ∃ w, u * w = 0 ∧ w ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℂ u)).1
      ((injective_iff_map_eq_zero _).2 h) 1
    have := congrArg χ hx
    simp [u, χ] at this
  have h1 : Ψ (j w) ≠ 0 := fun h => w0 (hj (Ψ.injective (by simpa using h)))
  have h2 : A.ψ i (ι g) * Ψ (j w) = σ g • Ψ (j w) := by
    have := congrArg (fun x => Ψ (j x)) hw
    simp only [u, map_mul, map_sub, sub_mul, map_zero, sub_eq_zero, ← Algebra.smul_def, map_smul] at this
    rw [← this, ← hΨ]; rfl
  obtain ⟨v, hv⟩ : ∃ v, Ψ (j w) *ᵥ v ≠ 0 := by
    by_contra! h
    exact h1 (toLin'.injective (LinearMap.ext fun v => by simpa using h v))
  refine ⟨_, hv, fun y => ?_⟩
  have hy : y ∈ Algebra.adjoin E {g} := hg ▸ trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx => rw [hx, mulVec_mulVec, h2, smul_mulVec]
  | algebraMap r => rw [ι.commutes, A.scal, show σ _ = _ from RingHom.congr_fun hσ r]; ext; simp [mulVec_diagonal]
  | add x y _ _ a b => simp only [map_add, add_mulVec, a, b, add_smul]
  | mul x y _ _ a b => rw [map_mul, map_mul, ← mulVec_mulVec, b, mulVec_smul, a, map_mul, smul_smul, mul_comm]
structure Eig (g : K) (i : A.I) where
  σ : Fin N → K →+* ℂ
  V : GL (Fin N) ℂ
  inj : Function.Injective fun a => InfinitePlace.mk (σ a)
  rng : ∀ w : InfinitePlace K, w.comap (algebraMap E K) = .mk (A.φ i) → ∃ a, .mk (σ a) = w
  ov : ∀ a, (σ a).comp (algebraMap E K) = A.φ i
  ig : Function.Injective fun a => σ a g
  dg : ∀ y, A.ψ i (ι y) * V.val = V.val * diagonal fun a => σ a y
theorem exEig (hN : 0 < N) (hg : Algebra.adjoin E {g} = ⊤) (hd : Module.finrank E K = N) (i : A.I) :
    Nonempty (Eig A ι g i) := by
  let _ := (A.φ i).toAlgebra
  let e := (Finset.equivFinOfCardEq ((UnitaryTraceComparison.CMClassFieldTheory.card_over (K := K) (.mk (A.φ i))).trans hd)).symm
  have : ∀ a, ∃ σ : K →+* ℂ, .mk σ = (e a).1 ∧ σ.comp (algebraMap E K) = A.φ i := fun a => by
    have := (Finset.mem_filter.1 (e a).2).2
    rw [← (e a).1.mk_embedding, InfinitePlace.comap_mk] at this
    obtain h | h := InfinitePlace.mk_eq_iff.1 this
    · exact ⟨_, InfinitePlace.mk_embedding _, h⟩
    · exact ⟨ComplexEmbedding.conjugate _, (InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding _), h⟩
  choose σ h1 h2 using this
  choose v v0 hv using fun a => exists_common_eigenvector_of_embedding A ι hN hg i (σ a) (h2 a)
  have inj : Function.Injective fun a => InfinitePlace.mk (σ a) := fun a b h =>
    e.injective (Subtype.ext ((h1 a).symm.trans (h.trans (h1 b))))
  have ig : Function.Injective fun a => σ a g := fun a b h => inj (congrArg InfinitePlace.mk (by
    have := AlgHom.ext_of_adjoin_eq_top hg (φ₁ := (⟨σ a, RingHom.congr_fun (h2 a)⟩ : K →ₐ[E] ℂ))
      (φ₂ := ⟨σ b, RingHom.congr_fun (h2 b)⟩) (by rintro _ rfl; exact h)
    exact congrArg AlgHom.toRingHom this))
  have li := Module.End.eigenvectors_linearIndependent' (toLin' (A.ψ i (ι g))) _ ig v fun a =>
    ⟨Module.End.mem_eigenspace_iff.2 (hv a g), v0 a⟩
  have u : IsUnit (of v)ᵀ := linearIndependent_cols_iff_isUnit.1 li
  refine ⟨σ, u.unit, inj, fun w hw => ⟨e.symm ⟨w, by simpa using hw⟩, by rw [h1]; simp⟩, h2, ig, fun y => ?_⟩
  ext a b
  rw [mul_diagonal, mul_comm]
  exact congrFun (hv b y) a
end UnitaryBaseChange.Ct

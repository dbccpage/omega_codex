import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Defs
import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs
import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.GaussianMajorant

namespace ConjugateThetaModels

open Five ThetaAlgebraization AnalyticThetaSeries.K Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

def prj (i : ι) : RationalVectorPair (Σ i, n i) →ₗ[ℚ] RationalVectorPair (n i) :=
  (LinearMap.funLeft ℚ ℚ (Sigma.mk i)).prodMap (LinearMap.funLeft ℚ ℚ (Sigma.mk i))

def glue (a : ∀ i, RationalVectorPair (n i)) : RationalVectorPair (Σ i, n i) := (fun x => (a x.1).1 x.2, fun x => (a x.1).2 x.2)

def sigmaComponent {R : Type} (x : (Σ i, n i) → R) (i : ι) : n i → R := fun t => x ⟨i, t⟩

def sigmaPairComponent {R : Type} (a : ((Σ i, n i) → R) × ((Σ i, n i) → R)) (i : ι) : (n i → R) × (n i → R) :=
  (sigmaComponent a.1 i, sigmaComponent a.2 i)

omit [DecidableEq ι] [∀ i, DecidableEq (n i)] in
theorem dotProduct_eq_sum_sigmaComponent {R : Type} [CommRing R] (x y : (Σ i, n i) → R) :
    x ⬝ᵥ y = ∑ i, sigmaComponent x i ⬝ᵥ sigmaComponent y i := Fintype.sum_sigma _

omit [∀ i, DecidableEq (n i)] in
theorem sigmaComponent_blockDiagonal_mulVec {R : Type} [CommRing R] (A : ∀ i, Matrix (n i) (n i) R) (x : (Σ i, n i) → R) (i) :
    sigmaComponent (blockDiagonal' A *ᵥ x) i = A i *ᵥ sigmaComponent x i := by
  funext t
  change blockDiagonal' A ⟨i, t⟩ ⬝ᵥ x = _
  rw [dotProduct_eq_sum_sigmaComponent, Finset.sum_eq_single i (fun i' _ c => ?_) (by simp)]
  · exact congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_eq _ _ _ _)
  · exact (congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_ne _ _ _ c.symm)).trans
      (zero_dotProduct _)

section
variable {Ω : ∀ i, Matrix (n i) (n i) ℂ}

omit [∀ i, DecidableEq (n i)] in
theorem sigmaComponent_per_blockDiagonal (a : V (Σ i, n i)) (i) :
    sigmaComponent (per (blockDiagonal' Ω) a) i = per (Ω i) (sigmaPairComponent a i) :=
  congrArg (· + cx (sigmaComponent a.2 i)) (sigmaComponent_blockDiagonal_mulVec Ω (cx a.1) i)

omit [∀ i, DecidableEq (n i)] in
theorem sg_blockDiagonal (h : ∀ i, InSiegelHalfSpace₂ (Ω i)) : InSiegelHalfSpace₂ (blockDiagonal' Ω) := by
  have s : (blockDiagonal' Ω).IsSymm := by
    rw [IsSymm, blockDiagonal'_transpose]
    simp only [fun i => (h i).1.eq]
  refine ⟨s, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (s.map _)) fun x hx => ?_⟩
  obtain ⟨⟨i, t⟩, hi⟩ := Function.ne_iff.1 hx
  rw [blockDiagonal'_map _ _ Complex.zero_im, star_trivial, dotProduct_eq_sum_sigmaComponent]
  simp only [sigmaComponent_blockDiagonal_mulVec]
  exact Finset.sum_pos' (fun i _ => (h i).2.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, (h i).2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨t, hi⟩)⟩

end

theorem theta_char_sum_eq_prod {k κ : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m] {r : ℕ} {E : ℚ → k}
    {θ : RationalVectorPair m → k} (h : ThetaRelations₂ r E θ) (s : Finset κ) (t : κ → ℚ) :
    E (∑ i ∈ s, t i) = ∏ i ∈ s, E (t i) := by
  have h0 : E 0 = 1 := by
    have := h.add 0 1
    rw [zero_add, h.one] at this
    linear_combination this
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h.add, ih]

theorem prj_spec (a b : RationalVectorPair (Σ i, n i)) (x : ∀ i, RationalVectorPair (n i)) : (∀ i, prj i (glue x) = x i) ∧
    (glue fun i => prj i a) = a ∧ sy a b = ∑ i, sy (prj i a) (prj i b) ∧
      (a ∈ ThetaAlgebraization.IntegralVectors₂ _ ↔ ∀ i, prj i a ∈ ThetaAlgebraization.IntegralVectors₂ _) := by
  refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
  · simp only [sy, dotProduct_eq_sum_sigmaComponent, ← Finset.sum_sub_distrib]
    rfl
  · simp only [ThetaAlgebraization.IntegralVectors₂, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
      Sigma.forall, forall_and]
    rfl

theorem sy_eq_sum_prj (a b : RationalVectorPair (Σ i, n i)) : sy a b = ∑ i, sy (prj i a) (prj i b) :=
  (prj_spec a b 0).2.2.1

theorem mem_La_iff_forall_prj {a : RationalVectorPair (Σ i, n i)} : a ∈ ThetaAlgebraization.IntegralVectors₂ _ ↔ ∀ i, prj i a ∈ ThetaAlgebraization.IntegralVectors₂ _ :=
  (prj_spec a a 0).2.2.2

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem ext_of_prj_eq {a b : RationalVectorPair (Σ i, n i)} (h : ∀ i, prj i a = prj i b) : a = b :=
  congrArg glue (funext h)

def sigmaSumMap (U : ∀ i, RationalVectorPair (n i) →ₗ[ℚ] RationalVectorPair (n i)) : RationalVectorPair (Σ i, n i) →ₗ[ℚ] RationalVectorPair (Σ i, n i) where
  toFun a := glue fun i => U i (prj i a)
  map_add' a b := ext_of_prj_eq fun i => by rw [map_add]; exact (U i ∘ₗ prj i).map_add a b
  map_smul' c a := ext_of_prj_eq fun i => by rw [map_smul]; exact (U i ∘ₗ prj i).map_smul c a

noncomputable def ratPeriodHom {m : Type} [Fintype m] [DecidableEq m] (Ω : Matrix m m ℂ) :
    RationalVectorPair m →+ m → ℂ :=
  AddMonoidHom.mk' (fun a => per Ω (re a)) fun a b => by
    rw [← per_add₂]
    congr 1
    ext <;> simp [re]

end ConjugateThetaModels

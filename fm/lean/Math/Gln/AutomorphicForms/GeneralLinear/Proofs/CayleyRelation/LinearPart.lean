import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyChainRule
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem cc_add (x y : 𝕜) : cc (x + y) = cc x + cc y := by
  simp only [cc, map_add, ofReal_add]; ring

theorem cc_smul (r : ℝ) (x : 𝕜) : cc (r • x) = r * cc x := by
  simp only [cc, RCLike.smul_re, RCLike.smul_im, ofReal_mul]; ring

theorem cc_zero : cc (0 : 𝕜) = 0 := by simp [cc]

theorem mul_placeInclusion (σ : k →+* ℂ) (y : EE k) (w : ℂ) : y * uS σ w = uS σ (sS σ y * w) := by
  unfold uS sS
  by_cases h : (InfinitePlace.mk σ).IsReal
  · simp only [dif_pos h]
    refine Prod.ext ?_ ?_
    · funext i
      by_cases hi : i = ⟨_, h⟩
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
    · simp
  · simp only [dif_neg h]
    refine Prod.ext ?_ ?_
    · simp
    · funext i
      by_cases hi : i = ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩
      · subst hi
        by_cases he : (InfinitePlace.mk σ).embedding = σ
        · simp [he]
        · simp [he]
      · simp [Pi.single_eq_of_ne hi]

theorem uS_I_eq_zero_of_isReal (σ : k →+* ℂ) (h : (InfinitePlace.mk σ).IsReal) : uS σ I = 0 := by
  unfold uS; simp [dif_pos h]

theorem sS_im_eq_zero_of_isReal (σ : k →+* ℂ) (h : (InfinitePlace.mk σ).IsReal) (y : EE k) : (sS σ y).im = 0 := by
  unfold sS; simp [dif_pos h]

structure IsRealLinearSection (σ : k →+* ℂ) : Prop where
  add : ∀ c c', uS σ (c + c') = uS σ c + uS σ c'
  smul : ∀ (r : ℝ) c, uS σ (r * c) = r • uS σ c

theorem IsRealLinearSection.of (hS : EmbeddingRingMapSection) (σ : k →+* ℂ) : IsRealLinearSection σ :=
  ⟨(hS k σ).2.2.2.2.2.2.1, (hS k σ).2.2.2.2.2.2.2.1⟩

theorem IsRealLinearSection.zero {σ : k →+* ℂ} (h : IsRealLinearSection σ) : uS σ 0 = 0 := by
  have := h.smul 0 0
  simpa using this

theorem IsRealLinearSection.lin {σ : k →+* ℂ} (h : IsRealLinearSection σ) (z : ℂ) : uS σ z = z.re • uS σ 1 + z.im • uS σ I := by
  rw [← h.smul, ← h.smul, ← h.add, mul_one, Complex.re_add_im]

def LinearPart₂ (σ : k →+* ℂ) (Y : Matrix (Fin n) (Fin n) (EE k)) (v : Mx n 𝕜) (i : Fin (n * n)) : EE k :=
  ∑ j, Y i.divNat j * uS σ (cc (v j i.modNat))

def CayleyLinearPart {σ : k →+* ℂ} (h : IsRealLinearSection σ) (Y : Matrix (Fin n) (Fin n) (EE k)) : Mx n 𝕜 →ₗ[ℝ] (Fin (n * n) → EE k) where
  toFun := LinearPart₂ σ Y
  map_add' v w := by
    funext i
    simp only [LinearPart₂, Pi.add_apply, cc_add, h.add, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    funext i
    simp only [LinearPart₂, Pi.smul_apply, cc_smul, h.smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

def E1 : Mx n 𝕜 := fun a c => (1 : Matrix (Fin n) (Fin n) 𝕜) a c

theorem aS_eq (σ : k →+* ℂ) (Y : Matrix (Fin n) (Fin n) (EE k)) (x : Mx n 𝕜) :
    aS σ Y x = MatrixZetaIntegrals.vec Y + LinearPart₂ σ Y (x - E1) := by
  funext i
  unfold aS
  rw [Matrix.mul_add, Matrix.mul_one]
  simp only [MatrixZetaIntegrals.vec, Matrix.add_apply, Pi.add_apply, LinearPart₂, Matrix.mul_apply, Matrix.of_apply, Pi.sub_apply, E1]

theorem div_fp (r c : Fin n) : (finProdFinEquiv (r, c)).divNat = r :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (r, c))
theorem mod_fp (r c : Fin n) : (finProdFinEquiv (r, c)).modNat = c :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (r, c))

theorem Lf_sgl_eq_sum_single {σ : k →+* ℂ} (h : IsRealLinearSection σ) (Y : Matrix (Fin n) (Fin n) (EE k)) (a c : Fin n) (z : 𝕜) :
    LinearPart₂ σ Y (singleTerm₂ a c z) = ∑ r, Pi.single (finProdFinEquiv (r, c)) (uS σ (sS σ (Y r a) * cc z)) := by
  funext i
  obtain ⟨⟨r0, c0⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [LinearPart₂, div_fp, mod_fp, Finset.sum_apply, ← mul_placeInclusion]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single r0]
  · by_cases hc : c0 = c
    · subst hc; simp [singleTerm₂]
    · have : finProdFinEquiv (r0, c0) ≠ finProdFinEquiv (r0, c) := by
        intro e; exact hc (congrArg Prod.snd (finProdFinEquiv.injective e))
      rw [Pi.single_eq_of_ne this]
      simp [singleTerm₂, Pi.single_eq_of_ne hc, cc_zero, h.zero]
  · intro r _ hr
    apply Pi.single_eq_of_ne
    intro e; exact hr (congrArg Prod.fst (finProdFinEquiv.injective e)).symm
  · simp
  · intro j _ hj
    simp [singleTerm₂, Pi.single_eq_of_ne hj, cc_zero, h.zero]
  · simp

end GeneralLinearForms.Proofs₂.CayleyChainRule

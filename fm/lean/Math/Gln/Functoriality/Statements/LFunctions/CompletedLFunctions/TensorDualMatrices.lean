import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLiftStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.Statements.Assembly.LocalGlobal.WeilDeligneOperations
section
open Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace CompletedLFunctionTheory.TensorDualMatrices
variable {x : LocalCorrespondence.LF} {n m : ℕ}

def matrixToTensor (t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] Fin m → ℂ) (C : Mat n) : Mat n →ₗ[ℂ] (Fin m → ℂ) where
  toFun X := ∑ i, t (Pi.single i 1) (C *ᵥ X i)
  map_add' X Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add, ← mulVec_add]
    rfl
  map_smul' c X := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RingHom.id_apply, ← map_smul, ← mulVec_smul]
    rfl

theorem tmap_vecMulVec (t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] Fin m → ℂ) (C : Mat n) (a c : Fin n → ℂ) :
    matrixToTensor t C (vecMulVec a c) = t a (C *ᵥ c) := by
  show ∑ i, t (Pi.single i 1) (C *ᵥ vecMulVec a c i) = _
  have h1 : ∀ i, vecMulVec a c i = a i • c := fun i => by ext k; simp [vecMulVec_apply]
  have h2 : a = ∑ i, a i • Pi.single i (1 : ℂ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h2]
  simp only [h1, mulVec_smul, map_smul, map_sum, LinearMap.sum_apply, LinearMap.smul_apply]

theorem linearMap_ext_vecMulVec {E : Type} [AddCommGroup E] [Module ℂ E] (F G : Mat n →ₗ[ℂ] E)
    (h : ∀ a c, F (vecMulVec a c) = G (vecMulVec a c)) : F = G := by
  ext X
  rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have e : single i k (X i k) = vecMulVec (Pi.single i (X i k)) (Pi.single k 1) := by
    ext a b
    rw [vecMulVec_apply, single_apply]
    by_cases ha : i = a
    · subst ha
      by_cases hb : k = b
      · subst hb; simp
      · simp [hb, Pi.single_apply, Ne.symm hb]
    · simp [ha, Pi.single_apply, Ne.symm ha]
  rw [e, h]

end CompletedLFunctionTheory.TensorDualMatrices
end
end
section
open Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace CompletedLFunctionTheory.TensorDualMatrices
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem matrixToTensor_inv_vecMulVec_mulVec (t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] Fin m → ℂ) (B : GL (Fin n) ℂ) (a b : Fin n → ℂ) :
    matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val (vecMulVec a (B.val *ᵥ b)) = t a b := by
  rw [tmap_vecMulVec, mulVec_mulVec, Units.inv_mul, one_mulVec]

theorem rho_inv (V : WD x n) (w : x.W) : V.ρ w * V.ρ w⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem L_rho (V V' : WD x n) (T : WD x m) (t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] Fin m → ℂ) (B : GL (Fin n) ℂ)
    (hB : ∀ w, (V.ρ w)ᵀ * B.val * V'.ρ w = B.val)
    (ht : ∀ a b w, T.ρ w *ᵥ t a b = t (V.ρ w *ᵥ a) (V'.ρ w *ᵥ b)) (w : x.W) (X : Mat n) :
    T.ρ w *ᵥ matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val X = matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val (V.ρ w * X * V.ρ w⁻¹) := by
  have hK : (V.ρ w⁻¹)ᵀ * B.val = B.val * V'.ρ w := by
    calc (V.ρ w⁻¹)ᵀ * B.val = (V.ρ w⁻¹)ᵀ * ((V.ρ w)ᵀ * B.val * V'.ρ w) := by rw [hB w]
      _ = (V.ρ w * V.ρ w⁻¹)ᵀ * B.val * V'.ρ w := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = B.val * V'.ρ w := by rw [rho_inv, transpose_one, Matrix.one_mul]
  have := linearMap_ext_vecMulVec ((T.ρ w).mulVecLin ∘ₗ matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val)
    (matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val ∘ₗ (LinearMap.mulLeft ℂ (V.ρ w) ∘ₗ LinearMap.mulRight ℂ (V.ρ w⁻¹))) (by
      intro a c
      obtain ⟨b, rfl⟩ : ∃ b, c = B.val *ᵥ b := ⟨(B⁻¹ : GL (Fin n) ℂ).val *ᵥ c, by
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
      simp only [LinearMap.comp_apply, mulVecLin_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [matrixToTensor_inv_vecMulVec_mulVec, ht, ← Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, mulVec_mulVec, hK,
        ← mulVec_mulVec, matrixToTensor_inv_vecMulVec_mulVec])
  have h2 := LinearMap.congr_fun this X
  simpa [Matrix.mul_assoc] using h2


theorem L_N (V V' : WD x n) (T : WD x m) (t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] Fin m → ℂ) (B : GL (Fin n) ℂ)
    (hB : V.Nᵀ * B.val = -(B.val * V'.N))
    (ht : ∀ a b, T.N *ᵥ t a b = t (V.N *ᵥ a) b + t a (V'.N *ᵥ b)) (X : Mat n) :
    T.N *ᵥ matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val X = matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val (V.N * X - X * V.N) := by
  have := linearMap_ext_vecMulVec ((T.N).mulVecLin ∘ₗ matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val)
    (matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val ∘ₗ (LinearMap.mulLeft ℂ V.N - LinearMap.mulRight ℂ V.N)) (by
      intro a c
      obtain ⟨b, rfl⟩ : ∃ b, c = B.val *ᵥ b := ⟨(B⁻¹ : GL (Fin n) ℂ).val *ᵥ c, by
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
      simp only [LinearMap.comp_apply, mulVecLin_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply]
      rw [matrixToTensor_inv_vecMulVec_mulVec, ht, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, mulVec_mulVec, hB, neg_mulVec,
        ← mulVec_mulVec, ← mulVec_neg, map_sub, matrixToTensor_inv_vecMulVec_mulVec, matrixToTensor_inv_vecMulVec_mulVec, map_neg, sub_neg_eq_add])
  simpa using LinearMap.congr_fun this X

theorem L_surj (t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] Fin m → ℂ) (B : GL (Fin n) ℂ)
    (hs : Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤) :
    Function.Surjective (matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
  rintro _ ⟨a, b, rfl⟩
  exact ⟨_, matrixToTensor_inv_vecMulVec_mulVec t B a b⟩

theorem L_inj (t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] Fin (n * n) → ℂ) (B : GL (Fin n) ℂ)
    (hs : Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤) :
    Function.Injective (matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) := by
  rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_matrix])]
  exact L_surj t B hs

theorem isSemisimple_conjAlgEquiv {M₁ M₂ : Type} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [FiniteDimensional ℂ M₁] (e : M₁ ≃ₗ[ℂ] M₂) (f : Module.End ℂ M₁) (hf : f.IsSemisimple) :
    (e.conjAlgEquiv ℂ f).IsSemisimple := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hf.minpoly_squarefree ?_
  rw [Polynomial.aeval_algEquiv]
  simp [minpoly.aeval]

def triv (x : LocalCorrespondence.LF) : WD x 1 where
  ρ := 1
  N := 0
  smooth := by simp
  nil := IsNilpotent.zero
  rel w := by simp
  ss w := by
    have : (1 : x.W →* Mat 1) w = 1 := rfl
    rw [this]
    simpa using Module.End.isSemisimple_id

end CompletedLFunctionTheory.TensorDualMatrices
end
end
section
open Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace CompletedLFunctionTheory.TensorDualMatrices
variable {x : LocalCorrespondence.LF} {n : ℕ}

def traceZeroMatrices (n : ℕ) : Submodule ℂ (Mat n) := LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)

theorem mem_traceZero_iff₂ (X : Mat n) : X ∈ traceZeroMatrices n ↔ X.trace = 0 := Iff.rfl

theorem finrank_traceZero₂ (hn : 0 < n) : Module.finrank ℂ (traceZeroMatrices n) = n * n - 1 := by
  have hs : LinearMap.range (Matrix.traceLinearMap (Fin n) ℂ ℂ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨single ⟨0, hn⟩ ⟨0, hn⟩ c, by simp [trace_single_eq_same]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  rw [hs] at h
  simp only [finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at h
  have e : Module.finrank ℂ (traceZeroMatrices n) = Module.finrank ℂ (LinearMap.ker (traceLinearMap (Fin n) ℂ ℂ)) := rfl
  have h1 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hn.ne' hn.ne')
  omega

def eS (hn : 0 < n) : (Fin (n * n - 1) → ℂ) ≃ₗ[ℂ] traceZeroMatrices n :=
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_traceZero₂ hn, Module.finrank_fin_fun])

def jS (hn : 0 < n) : (Fin (n * n - 1) → ℂ) →ₗ[ℂ] Mat n := (traceZeroMatrices n).subtype ∘ₗ (eS hn).toLinearMap

theorem traceZeroEmbedding_injective (hn : 0 < n) : Function.Injective (jS hn) :=
  (traceZeroMatrices n).injective_subtype.comp (eS hn).injective

theorem mem_range_jS_iff_trace_eq_zero (hn : 0 < n) (X : Mat n) : X ∈ LinearMap.range (jS hn) ↔ X.trace = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ((eS hn) a).2
  · intro h
    exact ⟨(eS hn).symm ⟨X, h⟩, by simp [jS]⟩

def mU (hn : 0 < n) (f : Module.End ℂ (Mat n)) (hf : traceZeroMatrices n ∈ f.invtSubmodule) : Mat (n * n - 1) :=
  LinearMap.toMatrix' ((eS hn).symm.toLinearMap ∘ₗ f.restrict hf ∘ₗ (eS hn).toLinearMap)

theorem mU_spec (hn : 0 < n) (f : Module.End ℂ (Mat n)) (hf : traceZeroMatrices n ∈ f.invtSubmodule) (a : Fin (n * n - 1) → ℂ) :
    jS hn (mU hn f hf *ᵥ a) = f (jS hn a) := by
  simp [mU, jS, LinearMap.toMatrix'_mulVec]
  rfl

theorem matrix_ext_of_jS_mulVec (hn : 0 < n) {A A' : Mat (n * n - 1)} (h : ∀ a, jS hn (A *ᵥ a) = jS hn (A' *ᵥ a)) : A = A' := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro a
  simp only [Matrix.toLin'_apply]
  exact traceZeroEmbedding_injective hn (h a)

theorem isSemisimple_restrict_traceZero (hn : 0 < n) (f : Module.End ℂ (Mat n)) (hf : traceZeroMatrices n ∈ f.invtSubmodule) (hs : f.IsSemisimple) :
    Module.End.IsSemisimple (mU hn f hf).mulVecLin := by
  have e : (mU hn f hf).mulVecLin = (eS hn).symm.conjAlgEquiv ℂ (f.restrict hf) := by
    refine LinearMap.ext fun a => ?_
    simp [mU, LinearEquiv.conjAlgEquiv_apply, Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  rw [e]
  exact isSemisimple_conjAlgEquiv _ _ (hs.restrict hf)

theorem mU_pow (hn : 0 < n) (f : Module.End ℂ (Mat n)) (hf : traceZeroMatrices n ∈ f.invtSubmodule) (k : ℕ) (a) :
    jS hn ((mU hn f hf) ^ k *ᵥ a) = (f ^ k) (jS hn a) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, ih, mU_spec, pow_succ, Module.End.mul_apply]

theorem mU_nil (hn : 0 < n) (f : Module.End ℂ (Mat n)) (hf : traceZeroMatrices n ∈ f.invtSubmodule) (h : IsNilpotent f) :
    IsNilpotent (mU hn f hf) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, matrix_ext_of_jS_mulVec hn fun a => ?_⟩
  rw [mU_pow, hk, zero_mulVec]
  simp

end CompletedLFunctionTheory.TensorDualMatrices
end
end
section
open Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace CompletedLFunctionTheory.TensorDualMatrices
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem rho_inv' (V : WD x n) (w : x.W) : V.ρ w⁻¹ * V.ρ w = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

def cj (V : WD x n) (w : x.W) : Module.End ℂ (Mat n) :=
  LinearMap.mulLeft ℂ (V.ρ w) ∘ₗ LinearMap.mulRight ℂ (V.ρ w⁻¹)

theorem conjAction_apply (V : WD x n) (w : x.W) (X : Mat n) : cj V w X = V.ρ w * (X * V.ρ w⁻¹) := rfl

def adN (V : WD x n) : Module.End ℂ (Mat n) := LinearMap.mulLeft ℂ V.N - LinearMap.mulRight ℂ V.N

theorem adMonodromy_apply (V : WD x n) (X : Mat n) : adN V X = V.N * X - X * V.N := rfl

theorem traceZero_mem_invtSubmodule (f : Module.End ℂ (Mat n)) (h : ∀ X : Mat n, X.trace = 0 → (f X).trace = 0) :
    traceZeroMatrices n ∈ f.invtSubmodule :=
  (Module.End.mem_invtSubmodule f).2 fun X hX => h X hX

theorem traceZero_mem_invtSubmodule_conjAction (V : WD x n) (w : x.W) : traceZeroMatrices n ∈ (cj V w).invtSubmodule := traceZero_mem_invtSubmodule _ fun X hX => by
  rw [conjAction_apply, trace_mul_comm, Matrix.mul_assoc, rho_inv', Matrix.mul_one, hX]

theorem traceZero_mem_invtSubmodule_adMonodromy (V : WD x n) : traceZeroMatrices n ∈ (adN V).invtSubmodule := traceZero_mem_invtSubmodule _ fun X _ => by
  rw [adMonodromy_apply, trace_sub, trace_mul_comm, sub_self]

def adR (V : WD x n) (hn : 0 < n) : x.W →* Mat (n * n - 1) where
  toFun w := mU hn (cj V w) (traceZero_mem_invtSubmodule_conjAction V w)
  map_one' := matrix_ext_of_jS_mulVec hn fun a => by
    rw [mU_spec, one_mulVec, conjAction_apply, inv_one, map_one, Matrix.one_mul, Matrix.mul_one]
  map_mul' u v := matrix_ext_of_jS_mulVec hn fun a => by
    rw [mU_spec, ← mulVec_mulVec, mU_spec, mU_spec]
    simp only [conjAction_apply, map_mul, _root_.mul_inv_rev, Matrix.mul_assoc]

theorem traceZeroEmbedding_adjointRep_mulVec (V : WD x n) (hn : 0 < n) (w : x.W) (a) :
    jS hn (adR V hn w *ᵥ a) = V.ρ w * (jS hn a * V.ρ w⁻¹) := mU_spec hn _ _ a

theorem isNilpotent_adMonodromy (V : WD x n) : IsNilpotent (adN V) := by
  have hl : IsNilpotent (LinearMap.mulLeft ℂ V.N) := by rw [LinearMap.isNilpotent_mulLeft_iff]; exact V.nil
  have hr : IsNilpotent (LinearMap.mulRight ℂ V.N) := by rw [LinearMap.isNilpotent_mulRight_iff]; exact V.nil
  exact (LinearMap.commute_mulLeft_right V.N V.N).isNilpotent_sub hl hr

def adW (V : WD x n) (hn : 0 < n) (hss : ∀ w, (cj V w).IsSemisimple) : WD x (n * n - 1) where
  ρ := adR V hn
  N := mU hn (adN V) (traceZero_mem_invtSubmodule_adMonodromy V)
  smooth := by
    have h := Subgroup.isOpen_mono (H₁ := V.ρ.ker) (H₂ := (adR V hn).ker) (fun w hw => by
      have hw : V.ρ w = 1 := hw
      have hw' : V.ρ w⁻¹ = 1 := by have := rho_inv V w; rwa [hw, Matrix.one_mul] at this
      show adR V hn w = 1
      exact matrix_ext_of_jS_mulVec hn fun a => by rw [traceZeroEmbedding_adjointRep_mulVec, hw, hw', one_mulVec, Matrix.one_mul, Matrix.mul_one]) V.smooth
    exact h
  nil := mU_nil hn _ _ (isNilpotent_adMonodromy V)
  rel w := matrix_ext_of_jS_mulVec hn fun a => by
    have h1 : V.ρ w * V.N = nrm 1 w • (V.N * V.ρ w) := V.rel w
    have h2 : V.N * V.ρ w⁻¹ = nrm 1 w • (V.ρ w⁻¹ * V.N) := by
      calc V.N * V.ρ w⁻¹ = V.ρ w⁻¹ * (V.ρ w * V.N) * V.ρ w⁻¹ := by
            rw [← Matrix.mul_assoc, rho_inv', Matrix.one_mul]
        _ = nrm 1 w • (V.ρ w⁻¹ * V.N) := by
            rw [h1, Matrix.mul_smul, Matrix.smul_mul]
            congr 1
            simp only [Matrix.mul_assoc, rho_inv, Matrix.mul_one]
    rw [← mulVec_mulVec, traceZeroEmbedding_adjointRep_mulVec, mU_spec, Matrix.smul_mulVec, map_smul, ← mulVec_mulVec, mU_spec,
      traceZeroEmbedding_adjointRep_mulVec, adMonodromy_apply, adMonodromy_apply]
    calc V.ρ w * ((V.N * jS hn a - jS hn a * V.N) * V.ρ w⁻¹)
        = (V.ρ w * V.N) * jS hn a * V.ρ w⁻¹ - V.ρ w * jS hn a * (V.N * V.ρ w⁻¹) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = _ := by
          rw [h1, h2]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, Matrix.mul_assoc]
  ss w := isSemisimple_restrict_traceZero hn _ _ (hss w)

end CompletedLFunctionTheory.TensorDualMatrices
end
end
section
open Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace CompletedLFunctionTheory.TensorDualMatrices
variable {x : LocalCorrespondence.LF} {n l : ℕ}

theorem isAdjoint_adjointWeilDeligne (V : WD x n) (hn : 0 < n) (hss : ∀ w, (cj V w).IsSemisimple) : CompletedLFunctionResults.IsAdjointWeilDeligne V (adW V hn hss) := by
  refine ⟨jS hn, traceZeroEmbedding_injective hn, mem_range_jS_iff_trace_eq_zero hn, fun a => ⟨mU_spec hn _ _ a, fun w => ?_⟩⟩
  show jS hn (adR V hn w *ᵥ a) * V.ρ w = _
  rw [traceZeroEmbedding_adjointRep_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, rho_inv', Matrix.mul_one]

theorem isSemisimple_cj (V V' : WD x n) (T : WD x (n * n)) (t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] Fin (n * n) → ℂ)
    (B : GL (Fin n) ℂ) (hB : ∀ w, (V.ρ w)ᵀ * B.val * V'.ρ w = B.val)
    (ht : ∀ a b w, T.ρ w *ᵥ t a b = t (V.ρ w *ᵥ a) (V'.ρ w *ᵥ b))
    (hs : Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤) (w : x.W) : (cj V w).IsSemisimple := by
  let Le := LinearEquiv.ofBijective (matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) ⟨L_inj t B hs, L_surj t B hs⟩
  have e : cj V w = Le.symm.conjAlgEquiv ℂ (T.ρ w).mulVecLin := by
    refine LinearMap.ext fun X => ?_
    rw [LinearEquiv.conjAlgEquiv_apply]
    apply Le.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
      Matrix.mulVecLin_apply]
    show matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val (V.ρ w * (X * V.ρ w⁻¹)) = T.ρ w *ᵥ matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val X
    rw [L_rho V V' T t B hB ht, Matrix.mul_assoc]
  rw [e]
  exact isSemisimple_conjAlgEquiv _ _ (T.ss w)

theorem dim_of_adF (V : WD x n) (U : WD x l) (hn : 0 < n) (hU : CompletedLFunctionResults.IsAdjointWeilDeligne V U) : l = n * n - 1 := by
  obtain ⟨j, hj, hr, -⟩ := hU
  have e : LinearMap.range j = traceZeroMatrices n := by
    ext X
    rw [hr, mem_traceZero_iff₂]
  have h := LinearMap.finrank_range_of_inj hj
  rw [e, finrank_traceZero₂ hn, Module.finrank_fin_fun] at h
  exact h.symm

end CompletedLFunctionTheory.TensorDualMatrices
end
end
section
open Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace CompletedLFunctionTheory.TensorDualMatrices
variable {x : LocalCorrespondence.LF} {n l : ℕ}

theorem matrix_ext_mulVec₃ {p q : ℕ} {A A' : Matrix (Fin p) (Fin q) ℂ} (h : ∀ v, A *ᵥ v = A' *ᵥ v) : A = A' :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa only [Matrix.toLin'_apply] using h v)

theorem nrm_zero' (w : x.W) : nrm 0 w = 1 := by simp [nrm]

def sc (n : ℕ) : (Fin 1 → ℂ) →ₗ[ℂ] Mat n := (LinearMap.proj 0).smulRight (1 : Mat n)

theorem sc_apply (v : Fin 1 → ℂ) : sc n v = v 0 • (1 : Mat n) := rfl

def dd (l : ℕ) : Bool → ℕ
  | true => l
  | false => 1

def fam (U : WD x l) : ∀ b, WD x (dd l b)
  | true => U
  | false => triv x

def jj {m : ℕ} (L : Mat n →ₗ[ℂ] (Fin m → ℂ)) (j : (Fin l → ℂ) →ₗ[ℂ] Mat n) : ∀ b, Matrix (Fin m) (Fin (dd l b)) ℂ
  | true => LinearMap.toMatrix' (L ∘ₗ j)
  | false => LinearMap.toMatrix' (L ∘ₗ sc n)

section eqs
variable (V V' : WD x n) (T : WD x (n * n)) (t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] Fin (n * n) → ℂ)
    (B : GL (Fin n) ℂ)

theorem monodromy_intertwines_scalar_embedding (hBN : V.Nᵀ * B.val = -(B.val * V'.N))
    (htN : ∀ a b, T.N *ᵥ t a b = t (V.N *ᵥ a) b + t a (V'.N *ᵥ b)) :
    T.N * LinearMap.toMatrix' ((matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) ∘ₗ sc n) = LinearMap.toMatrix' ((matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) ∘ₗ sc n) * (triv x).N := by
  refine matrix_ext_mulVec₃ fun v => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, L_N V V' T t B hBN htN,
    sc_apply, show (triv x).N = 0 from rfl]
  simp

theorem eqρ_false (hBρ : ∀ w, (V.ρ w)ᵀ * B.val * V'.ρ w = B.val)
    (htρ : ∀ a b w, T.ρ w *ᵥ t a b = t (V.ρ w *ᵥ a) (V'.ρ w *ᵥ b)) (w : x.W) :
    T.ρ w * LinearMap.toMatrix' ((matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) ∘ₗ sc n) = nrm 0 w • (LinearMap.toMatrix' ((matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) ∘ₗ sc n) * (triv x).ρ w) := by
  rw [nrm_zero', one_smul, show (triv x).ρ w = 1 from rfl, Matrix.mul_one]
  refine matrix_ext_mulVec₃ fun v => ?_
  rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, L_rho V V' T t B hBρ htρ, sc_apply,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, rho_inv]

theorem monodromy_intertwines_embedding (hBN : V.Nᵀ * B.val = -(B.val * V'.N))
    (htN : ∀ a b, T.N *ᵥ t a b = t (V.N *ᵥ a) b + t a (V'.N *ᵥ b)) (U : WD x l) (j : (Fin l → ℂ) →ₗ[ℂ] Mat n)
    (hj2 : ∀ a, j (U.N *ᵥ a) = V.N * j a - j a * V.N ∧ ∀ w, j (U.ρ w *ᵥ a) * V.ρ w = V.ρ w * j a) :
    T.N * LinearMap.toMatrix' ((matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) ∘ₗ j) = LinearMap.toMatrix' ((matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) ∘ₗ j) * U.N := by
  refine matrix_ext_mulVec₃ fun v => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
    LinearMap.comp_apply, L_N V V' T t B hBN htN, (hj2 v).1]

theorem eqρ_true (hBρ : ∀ w, (V.ρ w)ᵀ * B.val * V'.ρ w = B.val)
    (htρ : ∀ a b w, T.ρ w *ᵥ t a b = t (V.ρ w *ᵥ a) (V'.ρ w *ᵥ b)) (U : WD x l) (j : (Fin l → ℂ) →ₗ[ℂ] Mat n)
    (hj2 : ∀ a, j (U.N *ᵥ a) = V.N * j a - j a * V.N ∧ ∀ w, j (U.ρ w *ᵥ a) * V.ρ w = V.ρ w * j a) (w : x.W) :
    T.ρ w * LinearMap.toMatrix' ((matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) ∘ₗ j) = nrm 0 w • (LinearMap.toMatrix' ((matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) ∘ₗ j) * U.ρ w) := by
  rw [nrm_zero', one_smul]
  refine matrix_ext_mulVec₃ fun v => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
    LinearMap.comp_apply, L_rho V V' T t B hBρ htρ]
  congr 1
  have h := (hj2 v).2 w
  calc V.ρ w * j v * V.ρ w⁻¹ = j (U.ρ w *ᵥ v) * V.ρ w * V.ρ w⁻¹ := by rw [h]
    _ = j (U.ρ w *ᵥ v) := by rw [Matrix.mul_assoc, rho_inv, Matrix.mul_one]

end eqs

theorem isSum_fam (V V' : WD x n) (T : WD x (n * n)) (t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] Fin (n * n) → ℂ)
    (B : GL (Fin n) ℂ) (hBN : V.Nᵀ * B.val = -(B.val * V'.N)) (hBρ : ∀ w, (V.ρ w)ᵀ * B.val * V'.ρ w = B.val)
    (htN : ∀ a b, T.N *ᵥ t a b = t (V.N *ᵥ a) b + t a (V'.N *ᵥ b))
    (htρ : ∀ a b w, T.ρ w *ᵥ t a b = t (V.ρ w *ᵥ a) (V'.ρ w *ᵥ b))
    (hs : Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤) (hn : 0 < n) (U : WD x l) (hU : CompletedLFunctionResults.IsAdjointWeilDeligne V U) :
    WD.IsSum (fam U) (fun _ => 0) T := by
  have hl := dim_of_adF V U hn hU
  obtain ⟨j, hj, hr, hj2⟩ := hU
  have h1 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hn.ne' hn.ne')
  refine ⟨?_, jj (matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) j, ?_, ?_⟩
  · simp only [Fintype.sum_bool, dd]
    omega
  · rw [iSup_bool_eq, Submodule.eq_top_iff']
    intro y
    obtain ⟨X, rfl⟩ := L_surj t B hs y
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hc : (X - (X.trace / n) • (1 : Mat n)).trace = 0 := by
      rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hn', sub_self]
    obtain ⟨u, hu⟩ := (hr _).2 hc
    have eX : X = j u + sc n (fun _ => X.trace / n) := by rw [hu, sc_apply]; simp
    rw [eX, map_add]
    refine Submodule.add_mem_sup ⟨u, ?_⟩ ⟨fun _ => X.trace / n, ?_⟩
    · exact LinearMap.toMatrix'_mulVec ((matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) ∘ₗ j) u
    · exact LinearMap.toMatrix'_mulVec ((matrixToTensor t (B⁻¹ : GL (Fin n) ℂ).val) ∘ₗ sc n) (fun _ => X.trace / n)
  · intro i
    cases i
    · exact ⟨monodromy_intertwines_scalar_embedding V V' T t B hBN htN, fun w => eqρ_false V V' T t B hBρ htρ w⟩
    · exact ⟨monodromy_intertwines_embedding V V' T t B hBN htN U j hj2, fun w => eqρ_true V V' T t B hBρ htρ U j hj2 w⟩

end CompletedLFunctionTheory.TensorDualMatrices
end
end
section
open Matrix LocalCorrespondence LocalCorrespondence.LF
open SymmetricPowerDeduction.Loc (tenP parameterDim shift)
noncomputable section
namespace CompletedLFunctionTheory.TensorDualMatrices
variable {x : LocalCorrespondence.LF}

def tOne (m : ℕ) : (Fin 1 → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin m → ℂ :=
  LinearMap.mk₂ ℂ (fun a b => a 0 • b) (fun a a' b => by rw [Pi.add_apply, add_smul])
    (fun c a b => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]) (fun a b b' => smul_add _ _ _)
    (fun c a b => smul_comm _ _ _)

theorem trivial_isTensor_self {m : ℕ} (W : WD x m) : (triv x).IsTensorProductWD W W := by
  refine ⟨(one_mul m).symm, tOne m, ?_, fun a b => ⟨?_, fun w => ?_⟩⟩
  · rw [Submodule.eq_top_iff']
    intro b
    exact Submodule.subset_span ⟨fun _ => 1, b, by simp [tOne]⟩
  · simp [tOne, triv, mulVec_smul]
  · simp [tOne, triv, mulVec_smul]

theorem iso_refl {m : ℕ} (W : WD x m) : W.Iso W := ⟨1, by simp, fun w => by simp⟩

theorem par_triv (M : LocalFieldModel x) (o : WeilDeligneTheory.Par M.pt) (ho : ∀ φ, tenP φ o = φ) : M.par (triv x) = o := by
  obtain ⟨W, hW⟩ := (WeilDeligneDictionary.pIso x M (parameterDim o)).2 o rfl
  have h := (WeilDeligneDictionary.Fin1.parameterTensorCompat_holds x M 1 _ _ (triv x) W W).1 (trivial_isTensor_self W)
  rw [← ho (M.par (triv x)), ← hW, ← h]

end CompletedLFunctionTheory.TensorDualMatrices

namespace CompletedLFunctionTheory
open CompletedLFunctionResults

theorem adF : AdF := by
  intro x M n V hn
  obtain ⟨V', hV'⟩ := (WeilDeligneDictionary.ops x).2.2.2.1 n V
  have hd : V.IsDual V' := (hV' V').2 (TensorDualMatrices.iso_refl V')
  obtain ⟨T, hT⟩ := (WeilDeligneDictionary.ops x).2.1 n n V V'
  have ht : V.IsTensorProductWD V' T := (hT T).2 (TensorDualMatrices.iso_refl T)
  have hp2 := (WeilDeligneDictionary.Fin1.parameterTensorCompat_holds x M n n (n * n) V V' T).1 ht
  have hp3 := (WeilDeligneDictionary.Fin1.pDual x M n V V').1 hd
  obtain ⟨B, hBN, hBρ⟩ := hd
  obtain ⟨-, t, hs, hrel⟩ := ht
  refine ⟨⟨_, TensorDualMatrices.isAdjoint_adjointWeilDeligne V hn (TensorDualMatrices.isSemisimple_cj V V' T t B hBρ (fun a b w => (hrel a b).2 w) hs)⟩, ?_⟩
  intro l U hU o ho
  have hsum := TensorDualMatrices.isSum_fam V V' T t B hBN hBρ (fun a b => (hrel a b).1) (fun a b w => (hrel a b).2 w) hs hn U hU
  have hp1 := (WeilDeligneDictionary.Fin1.pSum x M Bool (TensorDualMatrices.dd l) (TensorDualMatrices.fam U) (fun _ => 0) (n * n) T).1 (by convert hsum using 2; skip)
  rw [Fintype.sum_bool] at hp1
  rw [← hp3, ← hp2, hp1, ← TensorDualMatrices.par_triv M o ho]
  simp [shift, TensorDualMatrices.fam]
  rfl

end CompletedLFunctionTheory

end
end

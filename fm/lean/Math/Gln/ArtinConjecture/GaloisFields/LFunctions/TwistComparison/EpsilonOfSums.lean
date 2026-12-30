import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.SemisimpleMatrices
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD)
open Matrix
variable {x : LocalCorrespondence.LF}

theorem eps_sum {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hE : LocalCorrespondence.IsEps a ε) (D : LocalCorrespondence.Ms x) :
    ∀ (k : ℕ) (f : Fin k → (x.W → ℂ)), (∀ i, ∃ d : ℕ, ∃ V : WD x d, V.tr = f i) →
      (∃ d : ℕ, ∃ V : WD x d, V.tr = ∑ i, f i) ∧ ε x D.ψ (∑ i, f i) = ∏ i, ε x D.ψ (f i) := by
  intro k
  induction k with
  | zero =>
    intro f _
    let Z : WD x 0 := diagonalWeilDeligne (Fin.elim0 : Fin 0 → WD x 1)
    have hZ : Z.tr = 0 := by rw [diagonal_weilDeligne_trace]; simp
    refine ⟨⟨0, Z, by simp [hZ]⟩, ?_⟩
    have h := hE.add x D 0 0 0 Z Z Z (by rw [hZ, add_zero])
    have hne := hE.ne x D 0 Z
    rw [hZ] at h hne
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    have : ε x D.ψ 0 * (ε x D.ψ 0 - 1) = 0 := by rw [mul_sub, ← h]; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hne
    · exact sub_eq_zero.mp h1
  | succ k ih =>
    intro f hf
    obtain ⟨⟨d, V, hV⟩, hp⟩ := ih (fun i => f i.castSucc) (fun i => hf _)
    obtain ⟨d', V', hV'⟩ := hf (Fin.last k)
    have htr : (sumWeilDeligne V V').tr = ∑ i, f i := by rw [sum_weilDeligne_trace, hV, hV', Fin.sum_univ_castSucc]
    refine ⟨⟨_, sumWeilDeligne V V', htr⟩, ?_⟩
    have h := hE.add x D d d' _ V V' (sumWeilDeligne V V') (sum_weilDeligne_trace V V')
    rw [htr, hV, hV', hp] at h
    rw [h, Fin.prod_univ_castSucc]

section block
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem kron_diagonal (A : Matrix ι ι ℂ) (d : κ → ℂ) : A ⊗ₖ diagonal d = blockDiagonal fun k => d k • A := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [kroneckerMap_apply, blockDiagonal_apply, diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp [mul_comm]
  · simp [h]

theorem blockDiagonal_mulVec' (M : κ → Matrix ι ι ℂ) (f : ι × κ → ℂ) (a : ι) (i : κ) :
    (blockDiagonal M *ᵥ f) (a, i) = (M i *ᵥ fun b => f (b, i)) a := by
  simp only [mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [ite_mul]

def pE : (ι × κ → ℂ) ≃ₗ[ℂ] (κ → ι → ℂ) where
  toFun f i b := f (b, i)
  invFun g p := g p.2 p.1
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := rfl
  right_inv g := rfl

theorem pE_blockDiagonal_mulVec (M : κ → Matrix ι ι ℂ) (f : ι × κ → ℂ) :
    pE (blockDiagonal M *ᵥ f) = LinearMap.pi (fun i => (M i).mulVecLin ∘ₗ LinearMap.proj i) (pE f) := by
  funext i b
  simp only [pE, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_proj, Function.eval, mulVecLin_apply]
  exact blockDiagonal_mulVec' M f b i

theorem det_blockDiagonal'' [LinearOrder κ] {m' : κ → Type*} [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
    (d : ∀ i, Matrix (m' i) (m' i) ℂ) : (blockDiagonal' d).det = ∏ i, (d i).det := by
  rw [(blockTriangular_blockDiagonal' d).det_fintype]
  refine Finset.prod_congr rfl fun a _ => ?_
  let e : m' a ≃ {p : (Σ i, m' i) // p.1 = a} :=
    { toFun := fun i => ⟨⟨a, i⟩, rfl⟩
      invFun := fun p => p.2 ▸ p.1.2
      left_inv := fun i => rfl
      right_inv := by rintro ⟨⟨k, i⟩, rfl⟩; rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  simp only [e, Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.submatrix_apply, Equiv.coe_fn_mk]
  exact Matrix.blockDiagonal'_apply_eq d a i j

theorem det_pi_dep [LinearOrder κ] {M : κ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, FiniteDimensional ℂ (M i)] (f : ∀ i, M i →ₗ[ℂ] M i) :
    (LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))).det = ∏ i, (f i).det := by
  let b := fun i => Module.finBasis ℂ (M i)
  let B := Pi.basis b
  rw [← LinearMap.det_toMatrix B]
  simp_rw [← LinearMap.det_toMatrix (b _)]
  have : LinearMap.toMatrix B B (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)) =
      Matrix.blockDiagonal' (fun i => LinearMap.toMatrix (b i) (b i) (f i)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [LinearMap.toMatrix_apply, Matrix.blockDiagonal'_apply, B, Pi.basis_apply, Pi.basis_repr,
      LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval]
    by_cases h : i₁ = j₁
    · subst h; simp
    · simp [h, Pi.single_apply, Ne.symm h]
  rw [this, det_blockDiagonal'']

theorem dOn_pi [LinearOrder κ] (A : κ → Matrix ι ι ℂ) (S : κ → Submodule ℂ (ι → ℂ)) :
    dOn (LinearMap.pi fun i => (A i).mulVecLin ∘ₗ LinearMap.proj i) (Submodule.pi Set.univ S) =
      ∏ i, dOn (A i).mulVecLin (S i) := by
  by_cases hst : ∀ i, ∀ a ∈ S i, (A i).mulVecLin a ∈ S i
  · have hst' : ∀ f ∈ Submodule.pi Set.univ S,
        (LinearMap.pi fun i => (A i).mulVecLin ∘ₗ LinearMap.proj i) f ∈ Submodule.pi Set.univ S := by
      intro f hf i _; exact hst i _ (hf i trivial)
    unfold dOn
    rw [dif_pos hst']
    simp only [dif_pos (hst _)]
    let φ : ↥(Submodule.pi Set.univ S) ≃ₗ[ℂ] (∀ i, ↥(S i)) :=
      { toFun := fun f i => ⟨f.1 i, f.2 i trivial⟩
        invFun := fun g => ⟨fun i => (g i).1, fun i _ => (g i).2⟩
        map_add' := fun f g => rfl
        map_smul' := fun c f => rfl
        left_inv := fun f => rfl
        right_inv := fun g => rfl }
    have : (φ : _ →ₗ[ℂ] _) ∘ₗ ((LinearMap.pi fun i => (A i).mulVecLin ∘ₗ LinearMap.proj i).restrict hst') ∘ₗ
        (φ.symm : _ →ₗ[ℂ] _) = LinearMap.pi fun i => ((A i).mulVecLin.restrict (hst i)) ∘ₗ LinearMap.proj i := by
      ext g i; rfl
    rw [← LinearMap.det_conj _ φ, this, det_pi_dep]
  · push Not at hst
    obtain ⟨i, a, ha, hna⟩ := hst
    have h0 : dOn (A i).mulVecLin (S i) = 0 := by unfold dOn; rw [dif_neg]; push Not; exact ⟨a, ha, hna⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0]
    unfold dOn; rw [dif_neg]; push Not
    refine ⟨Pi.single i a, ?_, ?_⟩
    · intro j _; by_cases h : j = i
      · subst h; simpa using ha
      · simp [h]
    · intro hmem
      apply hna
      have := hmem i trivial
      simpa using this
end block

section block2
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem ker_block (N : κ → Matrix ι ι ℂ) : LinearMap.ker (blockDiagonal N).mulVecLin =
    (Submodule.pi Set.univ fun i => LinearMap.ker (N i).mulVecLin).comap (pE (ι := ι) (κ := κ) : (ι × κ → ℂ) →ₗ[ℂ] (κ → ι → ℂ)) := by
  ext f
  simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies,
    LinearEquiv.coe_coe]
  constructor
  · intro h i
    have := congrArg pE h
    rw [pE_blockDiagonal_mulVec, map_zero] at this
    exact congrFun this i
  · intro h
    apply pE.injective
    rw [pE_blockDiagonal_mulVec, map_zero]; funext i; exact h i

theorem gInv_block (M : x.W → κ → Matrix ι ι ℂ) : gInv (fun w => blockDiagonal (M w)) =
    (Submodule.pi Set.univ fun i => gInv fun w => M w i).comap (pE (ι := ι) (κ := κ) : (ι × κ → ℂ) →ₗ[ℂ] (κ → ι → ℂ)) := by
  ext f
  simp only [gInv, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies]
  have h1 : ∀ w, blockDiagonal (M w) - 1 = blockDiagonal fun i => M w i - 1 := by
    intro w; rw [← blockDiagonal_one, ← blockDiagonal_sub]; rfl
  constructor
  · intro h i w hw
    have := h w hw; rw [h1, ker_block] at this
    exact this i trivial
  · intro h w hw
    rw [h1, ker_block]; intro i _; exact h i w hw

theorem inertiaMonodromyInvariants_blockDiagonal (M : x.W → κ → Matrix ι ι ℂ) (N : κ → Matrix ι ι ℂ) :
    inertiaMonodromyInvariants (fun w => blockDiagonal (M w)) (blockDiagonal N) =
      (Submodule.pi Set.univ fun i => inertiaMonodromyInvariants (fun w => M w i) (N i)).comap (pE (ι := ι) (κ := κ) : (ι × κ → ℂ) →ₗ[ℂ] (κ → ι → ℂ)) := by
  unfold inertiaMonodromyInvariants
  rw [gInv_block, ker_block]
  ext f
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem dOn_block [LinearOrder κ] (A : κ → Matrix ι ι ℂ) (S : κ → Submodule ℂ (ι → ℂ)) :
    dOn (blockDiagonal A).mulVecLin ((Submodule.pi Set.univ S).comap (pE (ι := ι) (κ := κ) : (ι × κ → ℂ) →ₗ[ℂ] (κ → ι → ℂ))) =
      ∏ i, dOn (A i).mulVecLin (S i) := by
  have h := dOn_conj (blockDiagonal A).mulVecLin (LinearMap.pi fun i => (A i).mulVecLin ∘ₗ LinearMap.proj i) pE
    (fun f => pE_blockDiagonal_mulVec A f) ((Submodule.pi Set.univ S).comap (pE (ι := ι) (κ := κ) : (ι × κ → ℂ) →ₗ[ℂ] (κ → ι → ℂ)))
  rw [Submodule.map_comap_eq_of_surjective pE.surjective] at h
  rw [← h, dOn_pi]

theorem gL_block [LinearOrder κ] (M : x.W → κ → Matrix ι ι ℂ) (N : κ → Matrix ι ι ℂ) (Φ : x.W) (s : ℂ) :
    gL (fun w => blockDiagonal (M w)) (blockDiagonal N) Φ s = ∏ i, gL (fun w => M w i) (N i) Φ s := by
  unfold gL
  rw [inertiaMonodromyInvariants_blockDiagonal]
  have : (1 - (x.q : ℂ) ^ (-s) • blockDiagonal (M Φ)) = blockDiagonal fun i => 1 - (x.q : ℂ) ^ (-s) • M Φ i := by
    rw [← blockDiagonal_one, ← blockDiagonal_smul, ← blockDiagonal_sub]; rfl
  rw [this, dOn_block]

theorem factor_blockDiagonal_eq_prod [LinearOrder κ] (M : x.W → κ → Matrix ι ι ℂ) (N : κ → Matrix ι ι ℂ) (Φ : x.W) (s : ℂ) :
    gR (fun w => blockDiagonal (M w)) (blockDiagonal N) Φ s = ∏ i, gR (fun w => M w i) (N i) Φ s := by
  unfold gR
  rw [inertiaMonodromyInvariants_blockDiagonal, gInv_block]
  have : (-(x.q : ℂ) ^ (-s) • blockDiagonal (M Φ)) = blockDiagonal fun i => -(x.q : ℂ) ^ (-s) • M Φ i := by
    rw [← blockDiagonal_smul]; rfl
  rw [this, dOn_block, dOn_block, Finset.prod_div_distrib]
end block2

theorem kron_diag_formulas {m k : ℕ} (V : WD x m) (c : Fin k → WD x 1) (Φ : x.W) (s : ℂ) :
    gL (fun w => V.ρ w ⊗ₖ (diagonalWeilDeligne c).ρ w) (V.N ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) + 1 ⊗ₖ (diagonalWeilDeligne c).N) Φ s =
      ∏ i, (weilDeligneTwistByChar V (c i)).WeilDeligneLFactorInv Φ s ∧
    gR (fun w => V.ρ w ⊗ₖ (diagonalWeilDeligne c).ρ w) (V.N ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) + 1 ⊗ₖ (diagonalWeilDeligne c).N) Φ s =
      ∏ i, gR (fun w => (weilDeligneTwistByChar V (c i)).ρ w) (weilDeligneTwistByChar V (c i)).N Φ s ∧
    (∀ w, (V.ρ w ⊗ₖ (diagonalWeilDeligne c).ρ w).trace = ∑ i, (weilDeligneTwistByChar V (c i)).tr w) := by
  have hρ : (fun w => V.ρ w ⊗ₖ (diagonalWeilDeligne c).ρ w) = fun w => blockDiagonal fun i => (weilDeligneTwistByChar V (c i)).ρ w := by
    funext w; rw [diagonal_weilDeligne_rho, kron_diagonal]; rfl
  have hN : V.N ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) + 1 ⊗ₖ (diagonalWeilDeligne c).N = blockDiagonal fun i => (weilDeligneTwistByChar V (c i)).N := by
    rw [diagonal_weilDeligne_monodromy, Matrix.kronecker_zero, add_zero, ← diagonal_one, kron_diagonal]
    congr 1; funext i; rw [one_smul]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hρ, hN, gL_block]; rfl
  · rw [hρ, hN, factor_blockDiagonal_eq_prod]
  · intro w
    have := congrFun hρ w
    rw [this, Matrix.trace_blockDiagonal]; rfl

import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.TensorProducts
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.IdempotentChainMapExistence
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)

section steinbergOrdinary₂
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {R : Type} [CommRing R] {σ : bS D c →+* R}
  {C : Cx D c H} {r : ℕ → ℕ} {K : Type} [Field K]

theorem matS_zero (hP : PatternMatrixRingHom) {k1 k2 : ℕ → ℕ} (a b : ℕ) :
    matrixFamilyInAlgebra σ a b (fun n => (0 : Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n))) = 0 := by
  have := specializedMatrix_sub_of_pattern σ hP a b (fun n => (0 : Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n))) (fun n => 0)
  simpa using this

theorem dR_succ_mul_dR (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (i : ℕ) : C.baseChangedDifferential σ r (i + 1) * C.baseChangedDifferential σ r i = 0 := by
  unfold Cx.baseChangedDifferential
  rw [specializedMatrix_mul_of_pattern σ hP (k1 := fun n => C.rk n i) (k2 := fun n => C.rk n (i+1)) (k3 := fun n => C.rk n (i+1+1))
    (indicator_three_ranks_eq_one_of_pattern hP hpat i (i+1) (i+1+1))]
  have : (fun n => C.d n (i + 1) * C.d n i) = fun n => 0 := funext fun n => C.dd n i
  rw [this, matS_zero hP]

theorem BR_le_ZR_of_pat (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (ρ : R →+* K) (i : ℕ) : C.BaseChangedBoundaries₃ σ r ρ i ≤ C.BaseChangeCycles₂ σ r ρ i := by
  cases i with
  | zero => exact bot_le
  | succ i =>
    rintro x ⟨z, rfl⟩
    show ((C.baseChangedDifferential σ r (i + 1)).map ρ) *ᵥ (((C.baseChangedDifferential σ r i).map ρ).mulVecLin z) = 0
    rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, dR_succ_mul_dR hP hpat, Matrix.map_zero _ (map_zero ρ),
      zero_mulVec]

theorem mem_cocycles_iff_mulVec_eq_zero {ρ : R →+* K} {i : ℕ} {x : Fin (r i) → K} : x ∈ C.BaseChangeCycles₂ σ r ρ i ↔ (C.baseChangedDifferential σ r i).map ρ *ᵥ x = 0 := by
  simp [Cx.BaseChangeCycles₂]

theorem mem_coboundaries_succ_iff {ρ : R →+* K} {i : ℕ} {x : Fin (r (i + 1)) → K} :
    x ∈ C.BaseChangedBoundaries₃ σ r ρ (i + 1) ↔ ∃ z, (C.baseChangedDifferential σ r i).map ρ *ᵥ z = x := by
  simp [Cx.BaseChangedBoundaries₃]

theorem chain_Z {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hM : IsChain (C.baseChangedDifferential σ r) M) (ρ : R →+* K) {i : ℕ}
    {x : Fin (r i) → K} (hx : x ∈ C.BaseChangeCycles₂ σ r ρ i) : (M i).map ρ *ᵥ x ∈ C.BaseChangeCycles₂ σ r ρ i := by
  rw [mem_cocycles_iff_mulVec_eq_zero] at hx ⊢
  rw [mulVec_mulVec, ← Matrix.map_mul, hM i, Matrix.map_mul, ← mulVec_mulVec, hx, mulVec_zero]

theorem chain_B {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hM : IsChain (C.baseChangedDifferential σ r) M) (ρ : R →+* K) {i : ℕ}
    {x : Fin (r i) → K} (hx : x ∈ C.BaseChangedBoundaries₃ σ r ρ i) : (M i).map ρ *ᵥ x ∈ C.BaseChangedBoundaries₃ σ r ρ i := by
  cases i with
  | zero =>
    have : x = 0 := (Submodule.mem_bot K).1 hx
    rw [this, mulVec_zero]; exact Submodule.zero_mem _
  | succ i =>
    obtain ⟨z, rfl⟩ := mem_coboundaries_succ_iff.1 hx
    refine mem_coboundaries_succ_iff.2 ⟨(M i).map ρ *ᵥ z, ?_⟩
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hM i]

theorem sub_mem_BR_of_chainHomotopic {M M' : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (h : ChainHomotopic (C.baseChangedDifferential σ r) M M') (ρ : R →+* K) {i : ℕ}
    {x : Fin (r i) → K} (hx : x ∈ C.BaseChangeCycles₂ σ r ρ i) : (M i).map ρ *ᵥ x - (M' i).map ρ *ᵥ x ∈ C.BaseChangedBoundaries₃ σ r ρ i := by
  obtain ⟨hh, h0, hs⟩ := h
  rw [mem_cocycles_iff_mulVec_eq_zero] at hx
  rw [← sub_mulVec, ← Matrix.map_sub _ (map_sub ρ)]
  cases i with
  | zero =>
    rw [h0, Matrix.map_mul, ← mulVec_mulVec, hx, mulVec_zero]; exact Submodule.zero_mem _
  | succ i =>
    rw [hs i, Matrix.map_add _ (map_add ρ), add_mulVec, Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, hx,
      mulVec_zero, add_zero]
    exact mem_coboundaries_succ_iff.2 ⟨_, rfl⟩

variable (y : bT D c →+* K)

theorem mem_GER_iff {ρ : R →+* K} {i : ℕ} {x : Fin (r i) → K} : x ∈ C.GeneralizedEigenCycles σ r y ρ i ↔
    x ∈ C.BaseChangeCycles₂ σ r ρ i ∧ ∀ t : bT D c, ∃ k : ℕ,
      ((C.tR σ r t i).map ρ - y t • (1 : Matrix (Fin (r i)) (Fin (r i)) K)) ^ k *ᵥ x ∈ C.BaseChangedBoundaries₃ σ r ρ i := Iff.rfl

variable (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (ρ : R →+* K)
include hP hpat

theorem N_B (t : bT D c) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangedBoundaries₃ σ r ρ i) (k : ℕ) :
    ((C.tR σ r t i).map ρ - y t • (1 : Matrix (Fin (r i)) (Fin (r i)) K)) ^ k *ᵥ x ∈ C.BaseChangedBoundaries₃ σ r ρ i := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
    exact Submodule.sub_mem _ (chain_B (tR_chain hP hpat t) ρ ih) (Submodule.smul_mem _ _ ih)

theorem mem_genEigen_of_mem_boundaries {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangedBoundaries₃ σ r ρ i) : x ∈ C.GeneralizedEigenCycles σ r y ρ i :=
  ⟨BR_le_ZR_of_pat hP hpat ρ i hx, fun t => ⟨0, by simpa using hx⟩⟩

theorem add_mem_genEigenvectors {i : ℕ} {x x' : Fin (r i) → K} (hx : x ∈ C.GeneralizedEigenCycles σ r y ρ i) (hx' : x' ∈ C.GeneralizedEigenCycles σ r y ρ i) :
    x + x' ∈ C.GeneralizedEigenCycles σ r y ρ i := by
  refine ⟨Submodule.add_mem _ hx.1 hx'.1, fun t => ?_⟩
  obtain ⟨k, hk⟩ := hx.2 t
  obtain ⟨k', hk'⟩ := hx'.2 t
  refine ⟨k' + k, ?_⟩
  rw [mulVec_add]
  refine Submodule.add_mem _ ?_ ?_
  · rw [pow_add, ← mulVec_mulVec]; exact N_B y hP hpat ρ t hk k'
  · rw [add_comm, pow_add, ← mulVec_mulVec]; exact N_B y hP hpat ρ t hk' k

theorem smul_mem_genEigenvectors {i : ℕ} (a : K) {x : Fin (r i) → K} (hx : x ∈ C.GeneralizedEigenCycles σ r y ρ i) : a • x ∈ C.GeneralizedEigenCycles σ r y ρ i := by
  refine ⟨Submodule.smul_mem _ a hx.1, fun t => ?_⟩
  obtain ⟨k, hk⟩ := hx.2 t
  exact ⟨k, by rw [mulVec_smul]; exact Submodule.smul_mem _ a hk⟩

theorem mem_genEigenvectors_of_sub_mem_coboundaries {i : ℕ} {x x' : Fin (r i) → K} (hd : x - x' ∈ C.BaseChangedBoundaries₃ σ r ρ i) (hx' : x' ∈ C.GeneralizedEigenCycles σ r y ρ i) :
    x ∈ C.GeneralizedEigenCycles σ r y ρ i := by
  have := add_mem_genEigenvectors y hP hpat ρ (mem_genEigen_of_mem_boundaries y hP hpat ρ hd) hx'
  simpa using this

def IntoGE (C : Cx D c H) (σ : bS D c →+* R) (r : ℕ → ℕ) (y : bT D c →+* K) (ρ : R →+* K)
    (T : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) : Prop :=
  ∀ i, ∀ x ∈ C.BaseChangeCycles₂ σ r ρ i, (T i).map ρ *ᵥ x ∈ C.GeneralizedEigenCycles σ r y ρ i


theorem intoGE_of_chainHomotopic_mul {T T0 Y : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hT0 : IntoGE C σ r y ρ T0)
    (hY : IsChain (C.baseChangedDifferential σ r) Y) (h : ChainHomotopic (C.baseChangedDifferential σ r) T (fun i => T0 i * Y i)) : IntoGE C σ r y ρ T := by
  intro i x hx
  refine mem_genEigenvectors_of_sub_mem_coboundaries y hP hpat ρ (x' := (T0 i).map ρ *ᵥ ((Y i).map ρ *ᵥ x)) ?_ (hT0 i _ (chain_Z hY ρ hx))
  have := sub_mem_BR_of_chainHomotopic h ρ hx
  simpa [Matrix.map_mul, mulVec_mulVec] using this

theorem intoGE_poly {T : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hT : IsChain (C.baseChangedDifferential σ r) T)
    (hT0 : IntoGE C σ r y ρ T) (E : Polynomial R) (hE : ρ (E.coeff 0) = 0) :
    IntoGE C σ r y ρ (fun i => Polynomial.aeval (T i) E) := by
  intro i x hx
  have hQ := chain_aeval _ hT (Polynomial.divX E)
  have e : Polynomial.aeval (T i) E = T i * Polynomial.aeval (T i) (Polynomial.divX E) +
      E.coeff 0 • (1 : Matrix (Fin (r i)) (Fin (r i)) R) := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add E]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have e0 : (E.coeff 0 • (1 : Matrix (Fin (r i)) (Fin (r i)) R)).map ρ = 0 := by
    ext a b; simp [hE]
  show (Polynomial.aeval (T i) E).map ρ *ᵥ x ∈ C.GeneralizedEigenCycles σ r y ρ i
  rw [e, Matrix.map_add _ (map_add ρ), add_mulVec, Matrix.map_mul, ← mulVec_mulVec, e0, zero_mulVec, add_zero]
  exact hT0 i _ (chain_Z hQ ρ hx)
end steinbergOrdinary₂
end ArtinGaloisProofs.IdempotentChainMapExistence

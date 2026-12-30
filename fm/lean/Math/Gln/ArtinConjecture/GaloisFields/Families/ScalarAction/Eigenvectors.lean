import Gln.ArtinConjecture.GaloisFields.Families.ScalarAction.MatrixRanks
import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.PaddedMatrices
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HomotopyTransferScalarAction
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {R : Type} [CommRing R] {σ : bS D c →+* R}
  {C : Cx D c H} {r : ℕ → ℕ} {K : Type} [Field K] {ρ : R →+* K}

theorem chain_Z {t : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (ht : IsChain (C.baseChangedDifferential σ r) t) {i : ℕ} {x : Fin (r i) → K}
    (hx : x ∈ C.BaseChangeCycles₂ σ r ρ i) : (t i).map ρ *ᵥ x ∈ C.BaseChangeCycles₂ σ r ρ i := by
  rw [Cx.BaseChangeCycles₂, LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  rw [mulVec_mulVec, ← Matrix.map_mul, ht i, Matrix.map_mul, ← mulVec_mulVec, hx, mulVec_zero]

theorem chain_B {t : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (ht : IsChain (C.baseChangedDifferential σ r) t) {i : ℕ} {x : Fin (r i) → K}
    (hx : x ∈ C.BaseChangedBoundaries₃ σ r ρ i) : (t i).map ρ *ᵥ x ∈ C.BaseChangedBoundaries₃ σ r ρ i := by
  cases i with
  | zero => simp only [Cx.BaseChangedBoundaries₃, Submodule.mem_bot] at hx ⊢; rw [hx, mulVec_zero]
  | succ i =>
    obtain ⟨z, rfl⟩ := hx
    exact ⟨(t i).map ρ *ᵥ z, by simp only [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, ht i]⟩

theorem mulVec_sub_mem_BR_of_chainHomotopic {t u : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (h1 : ChainHomotopic (C.baseChangedDifferential σ r) t u) {i : ℕ} {x : Fin (r i) → K}
    (hx : x ∈ C.BaseChangeCycles₂ σ r ρ i) : (t i).map ρ *ᵥ x - (u i).map ρ *ᵥ x ∈ C.BaseChangedBoundaries₃ σ r ρ i := by
  obtain ⟨h, h0, hs⟩ := h1
  rw [Cx.BaseChangeCycles₂, LinearMap.mem_ker, mulVecLin_apply] at hx
  rw [← sub_mulVec, ← Matrix.map_sub _ (map_sub ρ)]
  cases i with
  | zero => rw [h0, Matrix.map_mul, ← mulVec_mulVec, hx, mulVec_zero]; exact zero_mem _
  | succ i =>
    rw [hs i]
    simp only [Matrix.map_add _ (map_add ρ), add_mulVec, Matrix.map_mul, ← mulVec_mulVec, hx, mulVec_zero, add_zero]
    exact ⟨(h i).map ρ *ᵥ x, rfl⟩

theorem mem_cocycles_of_mem_coboundaries (hP : C.HasRankPattern σ r) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangedBoundaries₃ σ r ρ i) : x ∈ C.BaseChangeCycles₂ σ r ρ i := by
  cases i with
  | zero => simp only [Cx.BaseChangedBoundaries₃, Submodule.mem_bot] at hx; subst hx; exact zero_mem _
  | succ i =>
    obtain ⟨z, rfl⟩ := hx
    rw [Cx.BaseChangeCycles₂, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, dR_succ_mul_dR_eq_zero hP,
      Matrix.map_zero _ (map_zero ρ), zero_mulVec]

theorem occurs_iff_exists_genEigenvector_not_coboundary (hP : C.HasRankPattern σ r) {y : bT D c →+* K} (hy : y.comp (levelwiseAlgebraMap D c) = ρ.comp σ) (i : ℕ) :
    C.OccursInDegree i y ↔ ∃ x ∈ C.GeneralizedEigenCycles σ r y ρ i, x ∉ C.BaseChangedBoundaries₃ σ r ρ i := by
  have hi : ∀ j, y (ind {n | C.rk n j = r j}) = 1 := by
    intro j
    have e : ind (D := D) (c := c) {n | C.rk n j = r j} = levelwiseAlgebraMap D c (levelIndicator {n | C.rk n j = r j}) := by
      funext n
      by_cases hn : n ∈ {n | C.rk n j = r j}
      · exact (if_pos hn).trans ((map_one _).symm.trans (congrArg (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) (if_pos hn).symm))
      · exact (if_neg hn).trans ((map_zero _).symm.trans (congrArg (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) (if_neg hn).symm))
    rw [e]
    have h2 : σ (levelIndicator {n | C.rk n j = r j}) = 1 := by
      have := congr_on hP (u := levelIndicator {n | C.rk n j = r j}) (v := 1) fun n hn => by
        rw [map_one]
        exact if_pos (hn j)
      rw [this, map_one]
    have := congrArg (fun q : bS D c →+* K => q (levelIndicator {n | C.rk n j = r j})) hy
    simp only [RingHom.comp_apply] at this
    rw [this, h2, map_one]
  obtain rfl : r = fun j => rankAtPoint y fun n => C.rk n j := funext fun j => (ArtinGaloisProofs.f7_74.hasAttainedRank_of_ind_eq_one y (hi j)).2.symm
  have hM : ∀ {j j' : ℕ} (M : ∀ n, Matrix (Fin (C.rk n j')) (Fin (C.rk n j)) (LevelWeightDiamondAlgebra D c n)),
      (matrixFamilyInAlgebra σ (rankAtPoint y fun n => C.rk n j) (rankAtPoint y fun n => C.rk n j') M).map ρ = matrixFamilyAtPoint y M := by
    intro j j' M
    ext a b
    simp only [matrixFamilyAtPoint, matrixFamilyInAlgebra, Matrix.map_apply]
    refine (RingHom.congr_fun hy _).symm.trans (congrArg y (funext fun n => ?_))
    change algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (if h : a.val < C.rk n j' ∧ b.val < C.rk n j then M n ⟨a, h.1⟩ ⟨b, h.2⟩ else 0) = _
    by_cases hh : a.val < C.rk n j' ∧ b.val < C.rk n j
    · rw [dif_pos hh, dif_pos hh]
    · rw [dif_neg hh, dif_neg hh, map_zero]
  have hB : C.BaseChangedBoundaries₃ σ (fun j => rankAtPoint y fun n => C.rk n j) ρ i = BoundariesAtPoint₂ y C.rk C.d i := by
    cases i with
    | zero => rfl
    | succ i => simp only [Cx.BaseChangedBoundaries₃, BoundariesAtPoint₂, Cx.baseChangedDifferential, hM]
  have hG : C.GeneralizedEigenCycles σ (fun j => rankAtPoint y fun n => C.rk n j) y ρ i = GEy y C.rk C.d C.opT i := by
    simp only [Cx.GeneralizedEigenCycles, GEy, Cx.BaseChangeCycles₂, CyclesAtPoint₂, Cx.baseChangedDifferential, Cx.tR, hM, hB]
  rw [hG, hB]
  rfl

section eig
variable (σ C r ρ) (y : bT D c →+* K)

def nR (t : bT D c) (i : ℕ) : Matrix (Fin (r i)) (Fin (r i)) K :=
  (C.tR σ r t i).map ρ - y t • 1

variable {σ C r ρ}

theorem nR_mul (t : bT D c) (i : ℕ) (x : Fin (r i) → K) :
    nR σ C r ρ y t i *ᵥ x = (C.tR σ r t i).map ρ *ᵥ x - y t • x := by
  rw [nR, sub_mulVec, smul_mulVec, one_mulVec]

theorem nR_Z (hP : C.HasRankPattern σ r) (t : bT D c) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangeCycles₂ σ r ρ i) :
    nR σ C r ρ y t i *ᵥ x ∈ C.BaseChangeCycles₂ σ r ρ i := by
  rw [nR_mul]; exact sub_mem (chain_Z (tR_c hP t) hx) (Submodule.smul_mem _ _ hx)

theorem nR_B (hP : C.HasRankPattern σ r) (t : bT D c) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangedBoundaries₃ σ r ρ i) :
    nR σ C r ρ y t i *ᵥ x ∈ C.BaseChangedBoundaries₃ σ r ρ i := by
  rw [nR_mul]; exact sub_mem (chain_B (tR_c hP t) hx) (Submodule.smul_mem _ _ hx)

theorem nR_pow_mulVec_mem_cocycles (hP : C.HasRankPattern σ r) (t : bT D c) (k : ℕ) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangeCycles₂ σ r ρ i) :
    nR σ C r ρ y t i ^ k *ᵥ x ∈ C.BaseChangeCycles₂ σ r ρ i := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact nR_Z y hP t ih

theorem nR_pow_mulVec_mem_coboundaries (hP : C.HasRankPattern σ r) (t : bT D c) (k : ℕ) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangedBoundaries₃ σ r ρ i) :
    nR σ C r ρ y t i ^ k *ᵥ x ∈ C.BaseChangedBoundaries₃ σ r ρ i := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact nR_B y hP t ih

theorem nR_comm (hP : C.HasRankPattern σ r) (s t : bT D c) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangeCycles₂ σ r ρ i) :
    nR σ C r ρ y s i *ᵥ (nR σ C r ρ y t i *ᵥ x) - nR σ C r ρ y t i *ᵥ (nR σ C r ρ y s i *ᵥ x) ∈ C.BaseChangedBoundaries₃ σ r ρ i := by
  have := mulVec_sub_mem_BR_of_chainHomotopic (tR_tR hP s t) hx
  simp only [Matrix.map_mul, ← mulVec_mulVec] at this
  simp only [nR_mul, mulVec_sub, mulVec_smul, smul_sub, smul_comm (y t) (y s)]
  convert this using 1
  abel

theorem nR_pow_comm_mem_coboundaries (hP : C.HasRankPattern σ r) (s t : bT D c) (k : ℕ) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangeCycles₂ σ r ρ i) :
    nR σ C r ρ y s i ^ k *ᵥ (nR σ C r ρ y t i *ᵥ x) - nR σ C r ρ y t i *ᵥ (nR σ C r ρ y s i ^ k *ᵥ x) ∈ C.BaseChangedBoundaries₃ σ r ρ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := nR_B y hP s ih
    rw [mulVec_sub] at h1
    have h2 := add_mem h1 (nR_comm y hP s t (nR_pow_mulVec_mem_cocycles y hP s k hx))
    rw [sub_add_sub_cancel] at h2
    simpa only [pow_succ', ← mulVec_mulVec] using h2

theorem nR_pow_pow_comm_mem_coboundaries (hP : C.HasRankPattern σ r) (s t : bT D c) (k l : ℕ) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.BaseChangeCycles₂ σ r ρ i) :
    nR σ C r ρ y s i ^ k *ᵥ (nR σ C r ρ y t i ^ l *ᵥ x) - nR σ C r ρ y t i ^ l *ᵥ (nR σ C r ρ y s i ^ k *ᵥ x)
      ∈ C.BaseChangedBoundaries₃ σ r ρ i := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 := nR_B y hP t ih
    rw [mulVec_sub] at h1
    have h2 := add_mem (nR_pow_comm_mem_coboundaries y hP s t k (nR_pow_mulVec_mem_cocycles y hP t l hx)) h1
    rw [sub_add_sub_cancel] at h2
    simpa only [pow_succ', ← mulVec_mulVec] using h2

theorem eig_vec (hP : C.HasRankPattern σ r) {i : ℕ} {x : Fin (r i) → K} (hx : x ∈ C.GeneralizedEigenCycles σ r y ρ i) (hn : x ∉ C.BaseChangedBoundaries₃ σ r ρ i) :
    ∀ L : List (bT D c), ∃ z ∈ C.GeneralizedEigenCycles σ r y ρ i, z ∉ C.BaseChangedBoundaries₃ σ r ρ i ∧
      ∀ s ∈ L, nR σ C r ρ y s i *ᵥ z ∈ C.BaseChangedBoundaries₃ σ r ρ i
  | [] => ⟨x, hx, hn, by simp⟩
  | t :: L => by
    obtain ⟨z, hz, hzn, hzL⟩ := eig_vec hP hx hn L
    have hex : ∃ k, nR σ C r ρ y t i ^ k *ᵥ z ∈ C.BaseChangedBoundaries₃ σ r ρ i := hz.2 t
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => hzn (by
      have := Nat.find_spec hex
      rwa [h0, pow_zero, one_mulVec] at this)
    refine ⟨nR σ C r ρ y t i ^ m *ᵥ z, ⟨nR_pow_mulVec_mem_cocycles y hP t m hz.1, fun s => ?_⟩,
      Nat.find_min hex (show m < Nat.find hex by omega), fun s hs => ?_⟩
    · obtain ⟨k, hk⟩ := hz.2 s
      refine ⟨k, ?_⟩
      have := add_mem (nR_pow_pow_comm_mem_coboundaries y hP s t k m hz.1) (nR_pow_mulVec_mem_coboundaries y hP t m (show nR σ C r ρ y s i ^ k *ᵥ z ∈ _ from hk))
      rwa [sub_add_cancel] at this
    · rcases List.mem_cons.1 hs with rfl | hs
      · have := Nat.find_spec hex
        rwa [hm, pow_succ', ← mulVec_mulVec] at this
      · have h1 := nR_pow_pow_comm_mem_coboundaries y hP s t 1 m hz.1
        rw [pow_one] at h1
        have := add_mem h1 (nR_pow_mulVec_mem_coboundaries y hP t m (hzL s hs))
        rwa [sub_add_cancel] at this

theorem opE_mulVec_sub_smul_mem_coboundaries (e : List (bT D c × R)) {i : ℕ} {z : Fin (r i) → K}
    (hz : ∀ p ∈ e, nR σ C r ρ y p.1 i *ᵥ z ∈ C.BaseChangedBoundaries₃ σ r ρ i) :
    (C.opE σ r e i).map ρ *ᵥ z - (e.map fun p => ρ p.2 * y p.1).sum • z ∈ C.BaseChangedBoundaries₃ σ r ρ i := by
  induction e with
  | nil => simp [Cx.opE, Matrix.map_zero _ (map_zero ρ)]
  | cons p e ih =>
    have h1 := Submodule.smul_mem _ (ρ p.2) (hz p (by simp))
    rw [nR_mul] at h1
    have h2 := add_mem h1 (ih fun q hq => hz q (List.mem_cons_of_mem _ hq))
    have e1 : C.opE σ r (p :: e) i = p.2 • C.tR σ r p.1 i + C.opE σ r e i := by simp [Cx.opE, Cx.tR]
    rw [e1, Matrix.map_add _ (map_add ρ), Matrix.map_smul' _ _ _ (map_mul ρ), add_mulVec, smul_mulVec, List.map_cons,
      List.sum_cons, add_smul]
    convert h2 using 1
    rw [smul_sub, smul_smul]
    abel

end eig
end ArtinGaloisProofs.HomotopyTransferScalarAction

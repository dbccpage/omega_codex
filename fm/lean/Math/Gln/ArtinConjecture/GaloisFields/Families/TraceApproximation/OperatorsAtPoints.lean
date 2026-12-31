import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.Statement
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.AuxiliaryFamilyRings
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.EtaleNeighbourhood
import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.PaddedMatrices
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HeckeOperatorTraces
open ArtinGalois.Fam ArtinGalois.Fam.F8t_gen
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem hasRank_or_rankAtPoint_eq_zero {L : Type} [Field L] (y : bT D c →+* L) (rk : ℕ → ℕ) :
    ArtinGaloisProofs.f7_74.HasAttainedRank y rk ∨ rankAtPoint y rk = 0 := by
  by_cases h : ∃ r, y (ind {n | rk n = r}) = 1
  · obtain ⟨r, hr⟩ := h
    exact Or.inl (ArtinGaloisProofs.f7_74.hasAttainedRank_of_ind_eq_one y hr).1
  · exact Or.inr (dif_neg h)

theorem vec_zero {L : Type} [Field L] {k : ℕ} (hk : k = 0) (x : Fin k → L) : x = 0 := by
  funext j
  exact absurd j.2 (by omega)

theorem comm_at (C : Cx D c H) {L : Type} [Field L] (y : bT D c →+* L)
    (T : ∀ n, ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) (hT : ∀ n, IsChain (C.d n) (T n)) (i : ℕ)
    (h1 : ArtinGaloisProofs.f7_74.HasAttainedRank y fun n => C.rk n i) (h2 : ArtinGaloisProofs.f7_74.HasAttainedRank y fun n => C.rk n (i + 1)) :
    matrixFamilyAtPoint y (fun n => C.d n i) * matrixFamilyAtPoint y (fun n => T n i) =
      matrixFamilyAtPoint y (fun n => T n (i + 1)) * matrixFamilyAtPoint y (fun n => C.d n i) := by
  rw [← ArtinGaloisProofs.f7_74.matY_mul y h1, ← ArtinGaloisProofs.f7_74.matY_mul y h2]
  exact congrArg _ (funext fun n => hT n i)

theorem chain_any (C : Cx D c H) {L : Type} [Field L] (y : bT D c →+* L)
    (T : ∀ n, ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) (hT : ∀ n, IsChain (C.d n) (T n)) (i : ℕ) :
    ChainAt C i y (matrixFamilyAtPoint y fun n => T n i) := by
  intro x hx
  rcases hasRank_or_rankAtPoint_eq_zero y (fun n => C.rk n i) with h1 | h1
  · rcases hasRank_or_rankAtPoint_eq_zero y (fun n => C.rk n (i + 1)) with h2 | h2
    · have hx' : matrixFamilyAtPoint y (fun n => C.d n i) *ᵥ x = 0 := hx
      show matrixFamilyAtPoint y (fun n => C.d n i) *ᵥ _ = 0
      rw [mulVec_mulVec, comm_at C y T hT i h1 h2, ← mulVec_mulVec, hx', mulVec_zero]
    · show matrixFamilyAtPoint y (fun n => C.d n i) *ᵥ _ = 0
      exact vec_zero h2 _
  · rw [vec_zero h1 x, mulVec_zero]
    exact Submodule.zero_mem _

theorem bd_any (C : Cx D c H) {L : Type} [Field L] (y : bT D c →+* L)
    (T : ∀ n, ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) (hT : ∀ n, IsChain (C.d n) (T n)) (i : ℕ) :
    ∀ x ∈ C.Bc y i, (matrixFamilyAtPoint y fun n => T n i) *ᵥ x ∈ C.Bc y i := by
  intro x hx
  cases i with
  | zero =>
    obtain rfl : x = 0 := hx
    rw [mulVec_zero]
    exact Submodule.zero_mem _
  | succ j =>
    obtain ⟨z, rfl⟩ := hx
    rcases hasRank_or_rankAtPoint_eq_zero y (fun n => C.rk n j) with h1 | h1
    · rcases hasRank_or_rankAtPoint_eq_zero y (fun n => C.rk n (j + 1)) with h2 | h2
      · refine ⟨matrixFamilyAtPoint y (fun n => T n j) *ᵥ z, ?_⟩
        simp only [Matrix.mulVecLin_apply, mulVec_mulVec, comm_at C y T hT j h1 h2]
      · have e : (matrixFamilyAtPoint y fun n => C.d n j).mulVecLin z = 0 := vec_zero h2 _
        rw [e, mulVec_zero]
        exact Submodule.zero_mem _
    · rw [vec_zero h1 z, map_zero, mulVec_zero]
      exact Submodule.zero_mem _

theorem opH_read_at_point_eq_hY (C : Cx D c H) {L : Type} [Field L] (y : bT D c →+* L) (l : (∀ n, LevelWeightDiamondAlgebra D c n) →+* L)
    (hl : ∀ s : bS D c, l s = y (levelwiseAlgebraMap D c s)) (h : H) (i : ℕ) :
    matrixFamilyImage l (rankAtPoint y fun n => C.rk n i) (rankAtPoint y fun n => C.rk n i) (fun n => C.opH n h i) = C.hY y h i := by
  unfold Cx.hY
  rw [ArtinGaloisProofs.F8t_gen.matrixAtPoint_eq_matrixFamilyImage y (fun n (s : LevelWeightDiamondAlgebra D c n) => s) (fun n => rfl) l (fun s => hl s)]
  congr 1

theorem trFam_of_trOn (C : Cx D c H) (y : bT D c →+* Ql B.p) (h : H) (t : Ql B.p) (ht : C.TrOn y h t) :
    ∃ a : Matrix (Fin (C.hdim y D.β)) (Fin (C.hdim y D.β)) (Ql B.p),
      TrFam C D.β y (C.hY y h D.β) (C.hdim y D.β) a ∧ a.trace = t := by
  obtain ⟨x, M, hx, hind, hM, htr⟩ := ht
  refine ⟨M, ⟨x, hx, hind, fun j => ⟨[(1, 1)], ?_, ?_⟩⟩, htr⟩
  · simp
  · have := bd_any C y (fun n i => C.opT n ((1 : bT D c).at n) i) (fun n => C.opT_isChain n _) D.β _ (hM j)
    unfold heckeTensorActionAt
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
    exact this

end ArtinGaloisProofs.HeckeOperatorTraces

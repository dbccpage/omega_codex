import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.ReadingsDefs
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.OccurrenceByKernel
import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.PaddedMatrices
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.InfiniteFieldDeterminant
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.BoundaryPreservingTrace
open ArtinGalois.Fam ArtinGaloisProofs.F8F_rec ArtinGaloisProofs.f7_74
open DworkFamily.St (AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)
variable {L : Type} [Field L] (y : bT D c →+* L)

theorem hasRank_or_rankAtPoint_eq_zero₂ (rk : ℕ → ℕ) : HasAttainedRank y rk ∨ rankAtPoint y rk = 0 := by
  by_cases h : ∃ r, y (ind {n | rk n = r}) = 1
  · exact Or.inl (hasAttainedRank_of_ind_eq_one y h.choose_spec).1
  · exact Or.inr (dif_neg h)

theorem chain_bd {i : ℕ} {T : ∀ n, ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)}
    (hT : ∀ n, IsChain (C.d n) (T n)) {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.Bc y i) :
    matrixFamilyAtPoint y (fun n => T n i) *ᵥ x ∈ C.Bc y i := by
  cases i with
  | zero =>
    obtain rfl : x = 0 := hx
    rw [mulVec_zero]
    exact Submodule.zero_mem _
  | succ j =>
    rcases hasRank_or_rankAtPoint_eq_zero₂ y (fun n => C.rk n j) with h0 | h0
    · rcases hasRank_or_rankAtPoint_eq_zero₂ y (fun n => C.rk n (j + 1)) with h1 | h1
      · obtain ⟨z, rfl⟩ := hx
        refine ⟨matrixFamilyAtPoint y (fun n => T n j) *ᵥ z, ?_⟩
        simp only [Matrix.mulVecLin_apply, mulVec_mulVec, ← matY_mul y h0, ← matY_mul y h1, hT _ j]
      · rw [show matrixFamilyAtPoint y (fun n => T n (j + 1)) *ᵥ x = 0 from funext fun a => ((Fin.cast h1 a).elim0)]
        exact Submodule.zero_mem _
    · obtain ⟨z, rfl⟩ := hx
      rw [show z = 0 from funext fun a => (Fin.cast h0 a).elim0, map_zero, mulVec_zero]
      exact Submodule.zero_mem _

theorem pow_bd {i : ℕ} (t : bT D c) (j : ℕ) {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.Bc y i) :
    ((matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) - y t • (1 : Matrix _ _ L)) ^ j *ᵥ x ∈ C.Bc y i := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, sub_mulVec, Matrix.smul_mulVec, one_mulVec]
    exact Submodule.sub_mem _ (chain_bd C y (fun n => C.opT_isChain n (t.at n)) ih) (Submodule.smul_mem _ _ ih)

def GeneralisedEigenvectorSubspace (i : ℕ) : Submodule L (Fin (rankAtPoint y fun n => C.rk n i) → L) where
  carrier := C.GeneralizedEigenvectorsAtPoint y i
  zero_mem' := ⟨Submodule.zero_mem _, fun t => ⟨0, by rw [mulVec_zero]; exact Submodule.zero_mem _⟩⟩
  add_mem' {u v} hu hv := ⟨Submodule.add_mem _ hu.1 hv.1, fun t => by
    obtain ⟨j, hj⟩ := hu.2 t
    obtain ⟨j', hj'⟩ := hv.2 t
    refine ⟨j + j', ?_⟩
    rw [mulVec_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm j j', pow_add, ← mulVec_mulVec]
      exact pow_bd C y t j' hj
    · rw [pow_add, ← mulVec_mulVec]
      exact pow_bd C y t j hj'⟩
  smul_mem' a {u} hu := ⟨Submodule.smul_mem _ a hu.1, fun t => (hu.2 t).imp fun j hj => by
    rw [mulVec_smul]
    exact Submodule.smul_mem _ a hj⟩

theorem span_GE (i : ℕ) : Submodule.span L (C.GeneralizedEigenvectorsAtPoint y i) = GeneralisedEigenvectorSubspace C y i := Submodule.span_eq (GeneralisedEigenvectorSubspace C y i)

def CyclesOfRank (i r : ℕ) : Submodule L (Fin r → L) :=
  LinearMap.ker (matrixAtPointOfRanks y r (rankAtPoint y fun n => C.rk n (i + 1)) fun n => C.d n i).mulVecLin

def BoundariesOfRank : ∀ (_ r : ℕ), Submodule L (Fin r → L)
  | 0, _ => ⊥
  | j + 1, r => LinearMap.range (matrixAtPointOfRanks y (rankAtPoint y fun n => C.rk n j) r fun n => C.d n j).mulVecLin

def GeneralisedEigenvectorsOfRank (i r : ℕ) : Set (Fin r → L) :=
  {x | x ∈ CyclesOfRank C y i r ∧ ∀ t, ∃ j : ℕ, opR C y i r t ^ j *ᵥ x ∈ BoundariesOfRank C y i r}

theorem boundaries_rankAtPoint_eq (i : ℕ) : BoundariesOfRank C y i (rankAtPoint y fun n => C.rk n i) = C.Bc y i := by cases i <;> rfl

theorem genEigenspace_rankAtPoint_eq (i : ℕ) : GeneralisedEigenvectorsOfRank C y i (rankAtPoint y fun n => C.rk n i) = C.GeneralizedEigenvectorsAtPoint y i := by
  unfold GeneralisedEigenvectorsOfRank
  rw [boundaries_rankAtPoint_eq]
  rfl

variable {k : Type} [Field k] [Algebra k L] (z : bT D c →+* k)

theorem ZR_algebraMap_comp_eq_ext (i r : ℕ) : CyclesOfRank C ((algebraMap k L).comp z) i r = ext (CyclesOfRank C z i r) := by
  rw [CyclesOfRank, rankAtPoint_comp_fieldHom₂]
  exact ker_map _

theorem BR_algebraMap_comp_eq_ext (i r : ℕ) : BoundariesOfRank C ((algebraMap k L).comp z) i r = ext (BoundariesOfRank C z i r) := by
  cases i with
  | zero => exact ext_bot.symm
  | succ j =>
    rw [BoundariesOfRank, rankAtPoint_comp_fieldHom₂]
    exact range_map _

theorem span_GS_algebraMap_comp_eq_ext (i r : ℕ) : Submodule.span L (GeneralisedEigenvectorsOfRank C ((algebraMap k L).comp z) i r) =
    ext (Submodule.span k (GeneralisedEigenvectorsOfRank C z i r)) := by
  have hpow : ∀ (t : bT D c) (j : ℕ),
      opR C ((algebraMap k L).comp z) i r t ^ j = (opR C z i r t ^ j).map (algebraMap k L) := fun t j => by
    rw [congrFun (operatorAtPoint_comp C (algebraMap k L) z i r) t]
    exact (map_pow (algebraMap k L).mapMatrix _ j).symm
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    refine mem_ext_iff.2 fun π => Submodule.subset_span ?_
    obtain ⟨h1, h2⟩ := hx
    rw [ZR_algebraMap_comp_eq_ext] at h1
    refine ⟨mem_ext_iff.1 h1 π, fun t => (h2 t).imp fun j hj => ?_⟩
    rw [BR_algebraMap_comp_eq_ext, hpow] at hj
    rw [← proj_map]
    exact mem_ext_iff.1 hj π
  · rw [ArtinGaloisProofs.BoundaryPreservingTrace.ext, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    induction hw using Submodule.span_induction with
    | mem v hv =>
      refine Submodule.subset_span ⟨?_, fun t => (hv.2 t).imp fun j hj => ?_⟩
      · rw [ZR_algebraMap_comp_eq_ext]
        exact up_mem hv.1
      · rw [BR_algebraMap_comp_eq_ext, hpow, map_up]
        exact up_mem hj
    | zero =>
      rw [show (up (0 : Fin r → k) : Fin r → L) = 0 from funext fun _ => map_zero _]
      exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      rw [show (up (u + v) : Fin r → L) = up u + up v from funext fun _ => map_add _ _ _]
      exact Submodule.add_mem _ hu hv
    | smul a v _ hv =>
      rw [show (up (a • v) : Fin r → L) = algebraMap k L a • up v from funext fun _ => map_mul _ _ _]
      exact Submodule.smul_mem _ _ hv

end ArtinGaloisProofs.BoundaryPreservingTrace

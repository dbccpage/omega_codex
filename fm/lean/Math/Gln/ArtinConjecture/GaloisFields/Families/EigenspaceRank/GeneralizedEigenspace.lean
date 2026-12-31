import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceRank.DimensionFormula
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.GeneralisedEigenspaceDimension
open ArtinGalois.Fam

section asm
variable {R : Type} [CommRing R] {L : Type} [Field L] (yb : R →+* L)

theorem eq_zero_of_mem_Bl_of_rank_eq_zero {rD : ℕ → ℕ} (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R) (β : ℕ)
    (hlow : ∀ i < β, rD i = 0) (v : Fin (rD β) → L) (hv : v ∈ BaseChangedBoundaries₂ yb dD β) : v = 0 := by
  cases β with
  | zero => exact (mem_baseChangedBoundaries_zero_iff yb dD).1 hv
  | succ j =>
    obtain ⟨w, rfl⟩ := (mem_baseChangedBoundaries_succ_iff yb dD).1 hv
    have : w = 0 := funext fun a => absurd a.2 (by have := hlow j (Nat.lt_succ_self j); omega)
    rw [this, mulVec_zero]

theorem vec_eq_zero_of_dim_eq_zero {k : ℕ} (hk : k = 0) (v : Fin k → L) : v = 0 :=
  funext fun a => absurd a.2 (by omega)

variable {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) R)
variable (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R)

def IdempotentFixedSubmodule (i : ℕ) : Submodule L (Fin (r i) → L) where
  carrier := {x | Fix yb d Ep i x}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨Submodule.add_mem _ hx.1 hy.1, ?_⟩
    have e : (Ep i).map yb *ᵥ (x + y) - (x + y) = ((Ep i).map yb *ᵥ x - x) + ((Ep i).map yb *ᵥ y - y) := by
      rw [mulVec_add]; abel
    rw [e]; exact Submodule.add_mem _ hx.2 hy.2
  smul_mem' := by
    intro a x hx
    refine ⟨Submodule.smul_mem _ a hx.1, ?_⟩
    have e : (Ep i).map yb *ᵥ (a • x) - a • x = a • ((Ep i).map yb *ᵥ x - x) := by
      rw [mulVec_smul, smul_sub]
    rw [e]; exact Submodule.smul_mem _ a hx.2

theorem mem_idempotentFixedSubmodule_iff {i : ℕ} {x : Fin (r i) → L} : x ∈ IdempotentFixedSubmodule yb d Ep i ↔ Fix yb d Ep i x := Iff.rfl

variable {rD : ℕ → ℕ} (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R)
variable (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R) (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R)

theorem fix_fg (hfg : ChainHomotopic d (fun i => f i * g i) Ep) {i : ℕ} {z : Fin (r i) → L} (hz : Fix yb d Ep i z) :
    z - (f i).map yb *ᵥ ((g i).map yb *ᵥ z) ∈ BaseChangedBoundaries₂ yb d i := by
  have h1 := sub_mem_Bl_of_chainHomotopic yb d hfg hz.1
  rw [map_mul', ← mulVec_mulVec] at h1
  have e : z - (f i).map yb *ᵥ ((g i).map yb *ᵥ z) =
      -(((f i).map yb *ᵥ ((g i).map yb *ᵥ z) - (Ep i).map yb *ᵥ z) + ((Ep i).map yb *ᵥ z - z)) := by abel
  rw [e]
  exact Submodule.neg_mem _ (Submodule.add_mem _ h1 hz.2)

theorem mulVec_mulVec_eq_self_of_mem_baseChangedCycles (hgf : ChainHomotopic dD (fun i => g i * f i) 1) (β : ℕ) (hlow : ∀ i < β, rD i = 0)
    {v : Fin (rD β) → L} (hv : v ∈ BaseChangedCycles₂ yb dD β) : (g β).map yb *ᵥ ((f β).map yb *ᵥ v) = v := by
  have h2 := sub_mem_Bl_of_chainHomotopic yb dD hgf hv
  have h1' : (1 : Matrix (Fin (rD β)) (Fin (rD β)) R).map yb = 1 := Matrix.map_one _ (map_zero yb) (map_one yb)
  simp only [Pi.one_apply] at h2
  rw [h1', one_mulVec, map_mul', ← mulVec_mulVec] at h2
  exact sub_eq_zero.1 (eq_zero_of_mem_Bl_of_rank_eq_zero yb dD β hlow _ h2)

end asm

section asmC
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) {R : Type} [CommRing R]
  (σ : bS D c →+* R) (r : ℕ → ℕ)

theorem boundariesOverBase_eq_baseChangedBoundaries {L : Type} [Field L] (yb : R →+* L) (i : ℕ) : C.BaseChangedBoundaries₃ σ r yb i = BaseChangedBoundaries₂ yb (C.baseChangedDifferential σ r) i := by
  cases i <;> rfl

theorem fix_of_mem_GER (hPat : C.HasRankPattern σ r) (e : List (bT D c × R)) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R)
    (hEpc : IsChain (C.baseChangedDifferential σ r) Ep) (hEpP : ∀ i, Ep i * Ep i = Ep i) (hEpE : ChainHomotopic (C.baseChangedDifferential σ r) Ep (C.opE σ r e))
    {L : Type} [Field L] (yt : bT D c →+* L) (yb : R →+* L) (hlam : (e.map fun p => yb p.2 * yt p.1).sum ≠ 0)
    {i : ℕ} {x : Fin (r i) → L} (hx : x ∈ C.GeneralizedEigenCycles σ r yt yb i) : Fix yb (C.baseChangedDifferential σ r) Ep i x := by
  have hEpE' : ChainHomotopic (C.baseChangedDifferential σ r) Ep (fun i => (e.map fun p => p.2 • C.tR σ r p.1 i).sum) := hEpE
  refine fix_of_GE yb (C.baseChangedDifferential σ r) Ep (C.tR σ r) e yt (baseChangedDifferential_sq_eq_zero C σ r hPat) hEpP hEpc (tR_chain C σ r hPat)
    (tR_comm C σ r hPat) hEpE' hlam hx.1 ?_
  intro t
  obtain ⟨k, hk⟩ := hx.2 t
  exact ⟨k, by rw [← boundariesOverBase_eq_baseChangedBoundaries]; exact hk⟩

theorem GER_eq_genEigenSubmodule {L : Type} [Field L] (yt : bT D c →+* L) (yb : R →+* L) (hPat : C.HasRankPattern σ r) (i : ℕ) :
    C.GeneralizedEigenCycles σ r yt yb i = (GenEigenSubmodule yb (C.baseChangedDifferential σ r) (C.tR σ r) yt (tR_chain C σ r hPat) (baseChangedDifferential_sq_eq_zero C σ r hPat) i : Set _) := by
  cases i <;> rfl

end asmC
end ArtinGaloisProofs.GeneralisedEigenspaceDimension

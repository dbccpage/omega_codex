import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceRank.HomotopyCommutation
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.GeneralisedEigenspaceDimension
open ArtinGalois.Fam

section conv
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) {R : Type} [CommRing R]
  (σ : bS D c →+* R) {L : Type} [Field L] (yt : bT D c →+* L) (yb : R →+* L)

theorem levelwiseAlgebraMap_apply₂ (X : bS D c) (n : ℕ) : (levelwiseAlgebraMap D c X) n = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (X n) := rfl

theorem ind_eq (hc : yt.comp (levelwiseAlgebraMap D c) = yb.comp σ) (X : Set ℕ) : yt (ind X) = yb (σ (levelIndicator X)) := by
  rw [← RingHom.comp_apply yb σ, ← hc, RingHom.comp_apply]
  congr 1
  funext n
  rw [levelwiseAlgebraMap_apply₂]
  by_cases h : n ∈ X <;> simp [ind, levelIndicator, h]

theorem matrixAtPoint_eq_specializedMatrix_map (hc : yt.comp (levelwiseAlgebraMap D c) = yb.comp σ) {rk rk' : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint yt M = (matrixFamilyInAlgebra σ (rankAtPoint yt rk) (rankAtPoint yt rk') M).map yb := by
  ext a b
  rw [Matrix.map_apply, specializedMatrix_apply_eq_paddedEntryFamily, ← RingHom.comp_apply yb σ, ← hc, RingHom.comp_apply]
  show yt _ = yt _
  congr 1
  funext n
  rw [levelwiseAlgebraMap_apply₂]
  show (if h : a.val < rk' n ∧ b.val < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0) =
    algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (if h : a.val < rk' n ∧ b.val < rk n then M n ⟨a, h.1⟩ ⟨b, h.2⟩ else 0)
  split_ifs <;> simp

theorem rk_conv (hc : yt.comp (levelwiseAlgebraMap D c) = yb.comp σ) (r : ℕ → ℕ) (hP : C.HasRankPattern σ r) (i : ℕ) :
    rankAtPoint yt (fun n => C.rk n i) = r i := by
  have hP' : σ (levelIndicator {n | ∀ i, C.rk n i = r i}) = 1 := hP
  have h1 : yt (ind {n | C.rk n i = r i}) = 1 := by
    rw [ind_eq σ yt yb hc, sig_ind_sup σ _ {n | C.rk n i = r i} hP' fun n hn => hn i, map_one]
  classical
  unfold rankAtPoint
  rw [dif_pos ⟨r i, h1⟩, Nat.find_eq_iff]
  refine ⟨h1, fun m hm h => ?_⟩
  rw [ind_eq σ yt yb hc] at h
  have h0 : σ (levelIndicator (D := D) (c := c) {n | C.rk n i = m}) = σ 0 := by
    apply sig_eq_of_ind σ _ hP'
    intro n hn
    rw [evalLevel_apply, map_zero]
    have : C.rk n i ≠ m := by rw [hn i]; omega
    simp [levelIndicator, this]
  rw [h0, map_zero, map_zero] at h
  exact zero_ne_one h

variable (r : ℕ → ℕ)

theorem Zy_eq_ZR (hc : yt.comp (levelwiseAlgebraMap D c) = yb.comp σ) (i : ℕ) :
    CyclesAtPoint₂ yt C.rk C.d i = C.BaseChangeCycles₂ σ (fun i => rankAtPoint yt fun n => C.rk n i) yb i := by
  unfold CyclesAtPoint₂ Cx.BaseChangeCycles₂ Cx.baseChangedDifferential
  rw [matrixAtPoint_eq_specializedMatrix_map σ yt yb hc]

theorem By_eq (hc : yt.comp (levelwiseAlgebraMap D c) = yb.comp σ) (i : ℕ) :
    BoundariesAtPoint₂ yt C.rk C.d i = C.BaseChangedBoundaries₃ σ (fun i => rankAtPoint yt fun n => C.rk n i) yb i := by
  cases i with
  | zero => rfl
  | succ j =>
    show LinearMap.range (matrixFamilyAtPoint yt fun n => C.d n j).mulVecLin = _
    rw [matrixAtPoint_eq_specializedMatrix_map σ yt yb hc]
    rfl

theorem genEigenAtPoint_eq_genEigenOverBase (hc : yt.comp (levelwiseAlgebraMap D c) = yb.comp σ) (i : ℕ) :
    GEy yt C.rk C.d C.opT i = C.GeneralizedEigenCycles σ (fun i => rankAtPoint yt fun n => C.rk n i) yt yb i := by
  ext x
  unfold GEy Cx.GeneralizedEigenCycles
  simp only [Set.mem_setOf_eq]
  rw [Zy_eq_ZR C σ yt yb hc, By_eq C σ yt yb hc]
  simp only [matrixAtPoint_eq_specializedMatrix_map σ yt yb hc]
  rfl

theorem occurs_iff_exists_genEigen_not_mem_boundaries (hc : yt.comp (levelwiseAlgebraMap D c) = yb.comp σ) (hr : ∀ i, rankAtPoint yt (fun n => C.rk n i) = r i) (i : ℕ) :
    C.OccursInDegree i yt ↔ ∃ x ∈ C.GeneralizedEigenCycles σ r yt yb i, x ∉ C.BaseChangedBoundaries₃ σ r yb i := by
  have hs : (fun i => rankAtPoint yt fun n => C.rk n i) = r := funext hr
  subst hs
  unfold Cx.OccursInDegree
  rw [genEigenAtPoint_eq_genEigenOverBase C σ yt yb hc, By_eq C σ yt yb hc]

theorem simple_of (hc : yt.comp (levelwiseAlgebraMap D c) = yb.comp σ) (hr : ∀ i, rankAtPoint yt (fun n => C.rk n i) = r i) (β : ℕ)
    (h1 : ∀ i < β, ¬ ∃ x ∈ C.GeneralizedEigenCycles σ r yt yb i, x ∉ C.BaseChangedBoundaries₃ σ r yb i)
    (h2 : ∃ x ∈ C.GeneralizedEigenCycles σ r yt yb β, x ∉ C.BaseChangedBoundaries₃ σ r yb β)
    (h3 : ∀ f : Module.End L (Fin (r β) → L), (∀ x ∈ C.GeneralizedEigenCycles σ r yt yb β, f x ∈ C.GeneralizedEigenCycles σ r yt yb β) →
      (∀ x ∈ C.BaseChangedBoundaries₃ σ r yb β, f x ∈ C.BaseChangedBoundaries₃ σ r yb β) →
      ∃ m ∈ Submodule.span L (Set.range fun h : H => (C.hR σ r h β).map yb),
        ∀ x ∈ C.GeneralizedEigenCycles σ r yt yb β, m *ᵥ x - f x ∈ C.BaseChangedBoundaries₃ σ r yb β) : C.Simple β yt := by
  have hs : (fun i => rankAtPoint yt fun n => C.rk n i) = r := funext hr
  subst hs
  refine ⟨fun i hi => (occurs_iff_exists_genEigen_not_mem_boundaries C σ yt yb _ hc (fun _ => rfl) i).not.2 (h1 i hi),
    (occurs_iff_exists_genEigen_not_mem_boundaries C σ yt yb _ hc (fun _ => rfl) β).2 h2, ?_⟩
  intro f hf1 hf2
  rw [genEigenAtPoint_eq_genEigenOverBase C σ yt yb hc] at hf1
  rw [By_eq C σ yt yb hc] at hf2
  obtain ⟨m, hm, hm2⟩ := h3 f hf1 hf2
  refine ⟨m, ?_, ?_⟩
  · have e : (fun h : H => C.hY yt h β) = fun h : H => (C.hR σ (fun i => rankAtPoint yt fun n => C.rk n i) h β).map yb := by
      funext h; unfold Cx.hY Cx.hR; rw [matrixAtPoint_eq_specializedMatrix_map σ yt yb hc]
    rw [e]; exact hm
  · rw [genEigenAtPoint_eq_genEigenOverBase C σ yt yb hc, By_eq C σ yt yb hc]; exact hm2

theorem hdim_eq_finrank_sub_finrank_boundaries (hc : yt.comp (levelwiseAlgebraMap D c) = yb.comp σ) (hr : ∀ i, rankAtPoint yt (fun n => C.rk n i) = r i) (β : ℕ)
    (W : Submodule L (Fin (r β) → L)) (hW : (W : Set (Fin (r β) → L)) = C.GeneralizedEigenCycles σ r yt yb β) :
    C.hdim yt β = Module.finrank L W - Module.finrank L (C.BaseChangedBoundaries₃ σ r yb β) := by
  have hs : (fun i => rankAtPoint yt fun n => C.rk n i) = r := funext hr
  subst hs
  unfold Cx.hdim Cx.GeneralizedEigenvectorsAtPoint Cx.Bc
  rw [genEigenAtPoint_eq_genEigenOverBase C σ yt yb hc, By_eq C σ yt yb hc, ← hW, Submodule.span_eq]

end conv
end ArtinGaloisProofs.GeneralisedEigenspaceDimension

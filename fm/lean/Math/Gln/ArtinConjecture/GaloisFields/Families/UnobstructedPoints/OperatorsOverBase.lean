import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
import Gln.ArtinConjecture.GaloisFields.Families.UnobstructedPoints.FamilyEntries
import Gln.ArtinConjecture.GaloisFields.Families.UnobstructedPoints.MinimalComplexElement
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainMapImages
open ArtinGalois.Fam

variable {R K : Type} [CommRing R] [Field K] (ρ : R →+* K) {q : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (q (i + 1))) (Fin (q i)) R}

theorem chain_map {t : ∀ i, Matrix (Fin (q i)) (Fin (q i)) R} (h : IsChain d t) :
    IsChain (fun i => (d i).map ρ) (fun i => (t i).map ρ) := fun i => by
  simp only; rw [← Matrix.map_mul, ← Matrix.map_mul, h i]

theorem chainHomotopic_map₂ {t t' : ∀ i, Matrix (Fin (q i)) (Fin (q i)) R} (h : ChainHomotopic d t t') :
    ChainHomotopic (fun i => (d i).map ρ) (fun i => (t i).map ρ) (fun i => (t' i).map ρ) := by
  obtain ⟨k, k0, ks⟩ := h
  refine ⟨fun i => (k i).map ρ, ?_, fun i => ?_⟩
  · simp only; rw [← Matrix.map_sub ρ (map_sub ρ), k0, Matrix.map_mul]
  · simp only
    rw [← Matrix.map_sub ρ (map_sub ρ), ks i, Matrix.map_add ρ (map_add ρ), Matrix.map_mul, Matrix.map_mul]

theorem comm_map {t E : ∀ i, Matrix (Fin (q i)) (Fin (q i)) R} (ht : IsChain d t)
    (h : ChainHomotopic d (fun i => E i * t i) (fun i => t i * E i)) :
    Comm (fun i => (d i).map ρ) (fun i => (E i).map ρ) (fun i => (t i).map ρ) :=
  ⟨chain_map ρ ht, fun i x hx => by
    have := sub_mulVec_mem_boundary_of_chainHomotopic (chainHomotopic_map₂ ρ h) (i := i) (x := x) hx
    simpa only [Matrix.map_mul] using this⟩

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (σ : bS D c →+* R) {r : ℕ → ℕ}

theorem rank_indicator_eq_one_of_pattern (hp : C.HasRankPattern σ r) (i : ℕ) : σ (levelIndicator {n | C.rk n i = r i}) = 1 :=
  sub_ind σ (X := {n | ∀ i, C.rk n i = r i}) (fun _ hn => hn i) hp

theorem indicator_three_ranks_eq_one (hp : C.HasRankPattern σ r) (i j k : ℕ) :
    σ (levelIndicator {n | C.rk n i = r i ∧ C.rk n j = r j ∧ C.rk n k = r k}) = 1 :=
  sub_ind σ (X := {n | ∀ i, C.rk n i = r i}) (fun _ hn => ⟨hn i, hn j, hn k⟩) hp

theorem chain_mat (hp : C.HasRankPattern σ r) (op : ∀ n, ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (h : ∀ n, IsChain (C.d n) (op n)) :
    IsChain (C.baseChangedDifferential σ r) (fun i => matrixFamilyInAlgebra σ (r i) (r i) fun n => op n i) := by
  intro i
  show matrixFamilyInAlgebra σ (r i) (r (i + 1)) (fun n => C.d n i) * matrixFamilyInAlgebra σ (r i) (r i) (fun n => op n i) =
    matrixFamilyInAlgebra σ (r (i + 1)) (r (i + 1)) (fun n => op n (i + 1)) * matrixFamilyInAlgebra σ (r i) (r (i + 1)) (fun n => C.d n i)
  rw [specializedMatrix_mul_of_ranks σ (fun n => C.rk n i) (fun n => C.rk n i) (fun n => C.rk n (i + 1)) _ _ _
      (indicator_three_ranks_eq_one C σ hp i i (i + 1)),
    specializedMatrix_mul_of_ranks σ (fun n => C.rk n i) (fun n => C.rk n (i + 1)) (fun n => C.rk n (i + 1)) _ _ _
      (indicator_three_ranks_eq_one C σ hp i (i + 1) (i + 1))]
  exact congrArg _ (funext fun n => h n i)

theorem baseChangedDifferential_comp_eq_zero (hp : C.HasRankPattern σ r) (i : ℕ) : C.baseChangedDifferential σ r (i + 1) * C.baseChangedDifferential σ r i = 0 := by
  show matrixFamilyInAlgebra σ (r (i + 1)) (r (i + 1 + 1)) _ * matrixFamilyInAlgebra σ (r i) (r (i + 1)) _ = 0
  rw [specializedMatrix_mul_of_ranks σ (fun n => C.rk n i) (fun n => C.rk n (i + 1)) (fun n => C.rk n (i + 1 + 1)) _ _ _
      (indicator_three_ranks_eq_one C σ hp i (i + 1) (i + 1 + 1))]
  ext a b
  rw [specializedMatrix_apply_eq_entry, Matrix.zero_apply, ← map_zero σ]
  congr 1
  refine levelProduct_eq_of_evalLevel_eq fun n => ?_
  rw [evalLevel_entry, map_zero]
  split_ifs
  · rw [C.dd n i]; rfl
  · rfl

def opR (r : ℕ → ℕ) (z : H ⊕ {g : DworkFamily.St.AbsGaloisRat // GalK D g}) (i : ℕ) : Matrix (Fin (r i)) (Fin (r i)) R :=
  Sum.elim (fun h => C.hR σ r h i) (fun g => C.gR σ r g.1 i) z

theorem isChain_baseChangedOperator (hp : C.HasRankPattern σ r) : ∀ z, IsChain (C.baseChangedDifferential σ r) (opR C σ r z)
  | Sum.inl h => chain_mat C σ hp (fun n => C.opH n h) (fun n => C.opHc n h)
  | Sum.inr g => chain_mat C σ hp (fun n => C.opG n g.1) (fun n => C.opGc n g.1)

theorem U_map_of_unobstructed (hp : C.HasRankPattern σ r) (y : bT D c →+* K) (hy : y.comp (levelwiseAlgebraMap D c) = ρ.comp σ) {β : ℕ} (hU : C.IsUnobstructed₂ β y) :
    U r (fun i => (C.baseChangedDifferential σ r i).map ρ) (fun t i => (C.tR σ r t i).map ρ)
      (fun z i => (opR C σ r z i).map ρ) (⇑y) β := by
  have hq : ∀ i, rankAtPoint y (fun n => C.rk n i) = r i := fun i => rankAtPoint_eq_of_indicator_eq_one σ y ρ hy _ _ (rank_indicator_eq_one_of_pattern C σ hp i)
  refine U_cast (fun i => rankAtPoint y fun n => C.rk n i) r hq (fun i => matrixFamilyAtPoint y fun n => C.d n i) _ (fun i => ?_)
    (fun t i => matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) _ (fun t i => ?_)
    (fun z i => Sum.elim (fun h => C.hY y h i) (fun g => C.galoisMatrixAtPoint y g.1 i) z) _ (fun z i => ?_) _ β ?_
  · exact Matrix.ext fun a b => matrixAtPoint_apply₂ σ y ρ hy _ a b
  · exact Matrix.ext fun a b => matrixAtPoint_apply₂ σ y ρ hy _ a b
  · rcases z with h | g <;> exact Matrix.ext fun a b => matrixAtPoint_apply₂ σ y ρ hy _ a b
  · obtain ⟨-, -, P, h1, h2⟩ := hU
    have hB : BoundariesAtPoint₂ y C.rk C.d = Bd (q := fun i => rankAtPoint y fun n => C.rk n i) (fun i => matrixFamilyAtPoint y fun n => C.d n i) := by
      funext i; cases i <;> rfl
    unfold GEy at h1 h2
    rw [hB] at h1 h2
    refine ⟨P, ?_, ?_⟩
    · intro x hx hx'
      exact h1 x ⟨hx.1, hx.2⟩ hx'
    · intro x hx
      exact h2 x ⟨hx.1, hx.2⟩

theorem mem_genEigenCyclesModBoundaries_of_mem_overBase (y : bT D c →+* K) (i : ℕ) {x : Fin (r i) → K} (hx : x ∈ C.GeneralizedEigenCycles σ r y ρ i) :
    x ∈ GenEigenCyclesModBoundaries (fun i => (C.baseChangedDifferential σ r i).map ρ) (fun t i => (C.tR σ r t i).map ρ) (⇑y) i := by
  have hB : C.BaseChangedBoundaries₃ σ r ρ = Bd (fun i => (C.baseChangedDifferential σ r i).map ρ) := by funext i; cases i <;> rfl
  obtain ⟨a, b⟩ := hx
  rw [hB] at b
  exact ⟨a, b⟩

end ArtinGaloisProofs.ChainMapImages

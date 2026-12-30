import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentFibration.Shear
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.RationalUnipotent
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentBlockFibration
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGaloisProofs.DiagonalConjugationMeasure
open ArtinGalois.AutomorphicHeckeAnalysis.IdentityOrbitIntegral

section gen
variable {R : Type*} [CommRing R] {N r : ℕ}

theorem tri_unit {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (h1 : ∀ i, M i i = 1) (h2 : ∀ i j, j < i → M i j = 0) :
    IsUnit M := by
  have ht : M.BlockTriangular id := fun i j h => h2 i j h
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular ht]
  simp [h1]

theorem blk_one : blk N r (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  ext a b
  simp [blk, Matrix.one_apply, Fin.ext_iff]

theorem blk_iM (q : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) R) : blk N r (iM N r q) = q := by
  simpa [blk_one] using blk_iM_mul (N := N) (r := r) q 1
end gen

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

theorem glOfIsUnit_val {n : ℕ} (M : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) (h : IsUnit M) :
    ((GlobalChoices.un M : RamanujanSelberg.G k n) : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) = M := by
  simp [GlobalChoices.un, h]

theorem St_iM {w : Matrix (Fin N) (Fin N) k} (hw : IsInUnipotentStabiliser (cmComplexConjugation k) N r w) : iM N r (blk N r w) = w := by
  obtain ⟨⟨⟨hd, hl⟩, hc, hr'⟩, ho, -⟩ := hw
  refine Matrix.ext fun i j => ?_
  simp only [iM, blk, of_apply]
  split_ifs with h e
  · congr <;> omega
  · subst e; exact (hd i).symm
  · by_cases h1 : i.val < r
    · exact (ho i j e (Or.inl h1)).symm
    by_cases h2 : N - r ≤ j.val
    · exact (ho i j e (Or.inr h2)).symm
    by_cases h3 : j.val < r
    · exact (hc i j e h3).symm
    exact (hr' i j e (by by_contra z; exact h ⟨by omega, by omega, by omega, by omega⟩)).symm

theorem blk_tri {w : Matrix (Fin N) (Fin N) k} (hw : IsUpperUnitriangular₆ w) :
    (∀ a, blk N r w a a = 1) ∧ ∀ a b, b < a → blk N r w a b = 0 :=
  ⟨fun a => hw.1 _, fun a b h => hw.2 _ _ (show b.val + r < a.val + r by have : b.val < a.val := h; omega)⟩

def wb (N r : ℕ) (w : Matrix (Fin N) (Fin N) k) : RamanujanSelberg.G k (N - 2 * r) :=
  GlobalChoices.un ((blk N r w).map (algebraMap k (RamanujanSelberg.Ad k)))

theorem stabiliserBlock_val {w : Matrix (Fin N) (Fin N) k} (hw : IsInUnipotentStabiliser (cmComplexConjugation k) N r w) :
    ((wb N r w : RamanujanSelberg.G k _) : Matrix _ _ (RamanujanSelberg.Ad k)) = (blk N r w).map (algebraMap k (RamanujanSelberg.Ad k)) :=
  glOfIsUnit_val _ (tri_unit _ (fun a => by simp [(blk_tri hw.1.1).1 a]) (fun a b h => by simp [(blk_tri hw.1.1).2 a b h]))

theorem rationalPoint_eq_middleInclusion_stabiliserBlock {w : Matrix (Fin N) (Fin N) k} (hw : IsInUnipotentStabiliser (cmComplexConjugation k) N r w) : gQ w = iG N r (wb N r w) := by
  apply Units.ext
  have h : ((gQ w : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = w.map (algebraMap k (RamanujanSelberg.Ad k)) :=
    glOfIsUnit_val _ (tri_unit _ (fun i => by simp [hw.1.1.1 i]) (fun i j h => by simp [hw.1.1.2 i j h]))
  rw [h, middleInclusionGL_val, stabiliserBlock_val hw, ← iM_map, St_iM hw]

theorem wb_mem_UF (g : GlobalChoices k) {w : Matrix (Fin N) (Fin N) k} (hw : IsInUnipotentStabiliser (cmComplexConjugation k) N r w) : wb N r w ∈ FixedRationalUnipotent g (N - 2 * r) := by
  have ht := blk_tri (r := r) hw.1.1
  have hu : IsUnit (blk N r w) := tri_unit _ ht.1 ht.2
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.subset_closure ?_, ⟨hu.unit, Units.ext ?_⟩⟩, ?_⟩
  · rw [Set.mem_setOf_eq, stabiliserBlock_val hw]
    exact ⟨fun a b (h : b < a) => by simp [ht.2 a b h], fun a => by simp [ht.1 a]⟩
  · rw [stabiliserBlock_val hw]
    rfl
  · show Matrix.GeneralLinearGroup.map g.c.toRingHom (wb N r w) = wb N r w
    apply Units.ext
    refine Matrix.ext fun a b => ?_
    show g.c (((wb N r w : RamanujanSelberg.G k _) : Matrix _ _ (RamanujanSelberg.Ad k)) a b) = ((wb N r w : RamanujanSelberg.G k _) : Matrix _ _ (RamanujanSelberg.Ad k)) a b
    rw [stabiliserBlock_val hw, Matrix.map_apply, g.hc.2]
    congr 1
    exact hw.2.2 _ _

theorem adeleRing_nontrivial : Nontrivial (RamanujanSelberg.Ad k) :=
  ⟨⟨((0 : InfiniteAdeleRing k), (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)), (1, 1),
    fun h => (zero_ne_one : (0 : InfiniteAdeleRing k) ≠ 1) (congrArg Prod.fst h)⟩⟩

theorem stabiliserBlock_inj {w w' : Matrix (Fin N) (Fin N) k} (hw : IsInUnipotentStabiliser (cmComplexConjugation k) N r w) (hw' : IsInUnipotentStabiliser (cmComplexConjugation k) N r w')
    (h : wb N r w = wb N r w') : w = w' := by
  haveI := adeleRing_nontrivial (k := k)
  have h1 : (blk N r w).map (algebraMap k (RamanujanSelberg.Ad k)) = (blk N r w').map (algebraMap k (RamanujanSelberg.Ad k)) := by
    rw [← stabiliserBlock_val hw, ← stabiliserBlock_val hw', h]
  have h2 : blk N r w = blk N r w' := by
    refine Matrix.ext fun a b => ?_
    exact (algebraMap k (RamanujanSelberg.Ad k)).injective (congrFun (congrFun h1 a) b)
  rw [← St_iM hw, ← St_iM hw', h2]

theorem exists_wb_eq_of_mem_UF (g : GlobalChoices k) {γ : RamanujanSelberg.G k (N - 2 * r)} (hγ : γ ∈ FixedRationalUnipotent g (N - 2 * r)) :
    ∃ w : Matrix (Fin N) (Fin N) k, IsInUnipotentStabiliser (cmComplexConjugation k) N r w ∧ wb N r w = γ := by
  haveI := adeleRing_nontrivial (k := k)
  obtain ⟨⟨hU, ⟨a, ha⟩⟩, hfix⟩ := hγ
  have ht := blockTriangular_and_diag_eq_one_of_unipotent hU
  have inj := (algebraMap k (RamanujanSelberg.Ad k)).injective
  have hent : ∀ x y, algebraMap k (RamanujanSelberg.Ad k) (a.val x y) = γ.val x y :=
    fun x y => by rw [← ha]; rfl
  have hd : ∀ x, a.val x x = 1 := fun x => inj (by rw [hent, ht.2, map_one])
  have hl : ∀ x y, y < x → a.val x y = 0 := fun x y h => inj (by rw [hent, ht.1 h, map_zero])
  have hfe : ∀ x y, g.c (γ.val x y) = γ.val x y :=
    fun x y => congrArg (fun u : RamanujanSelberg.G k (N - 2 * r) => u.val x y) hfix
  have hs : ∀ x y, IsCMField.complexConj k (a.val x y) = a.val x y :=
    fun x y => inj (by rw [← g.hc.2, hent, hfe])
  have hSt : IsInUnipotentStabiliser (cmComplexConjugation k) N r (iM N r a.val) := by
    refine ⟨⟨⟨fun i => ?_, fun i j h => ?_⟩, fun i j e h => ?_, fun i j e h => ?_⟩, fun i j e h => ?_, fun i j => ?_⟩
    · simp only [iM, of_apply]
      split_ifs
      · exact hd _
      · rfl
    · simp only [iM, of_apply]
      split_ifs with h1
      · exact hl _ _ (show j.val - r < i.val - r by have : j.val < i.val := h; omega)
      · exact absurd h (by subst_vars; exact lt_irrefl _)
      · rfl
    · simp only [iM, of_apply]
      rw [dif_neg (by omega), if_neg e]
    · simp only [iM, of_apply]
      rw [dif_neg (by omega), if_neg e]
    · simp only [iM, of_apply]
      rw [dif_neg (by omega), if_neg e]
    · show IsCMField.complexConj k _ = _
      simp only [iM, of_apply]
      split_ifs
      · exact hs _ _
      · exact map_one _
      · exact map_zero _
  refine ⟨_, hSt, Units.ext ?_⟩
  rw [stabiliserBlock_val hSt, blk_iM]
  exact Matrix.ext fun x y => hent x y

theorem countable_k : Countable k :=
  Countable.of_equiv _ (Module.finBasis ℚ k).equivFun.toEquiv.symm

end ArtinGaloisProofs.UnipotentBlockFibration

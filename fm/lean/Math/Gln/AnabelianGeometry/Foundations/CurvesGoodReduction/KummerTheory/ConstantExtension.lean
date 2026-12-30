import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace V

section
variable {L Om FL F : Type} [Field L] [Field Om] [Field FL] [Field F] [Algebra L Om]
  [Algebra Om F] [Algebra L F] [IsScalarTower L Om F] [Algebra L FL] (φ : FL →ₐ[L] F)

theorem adjoin_le_restrictScalars_adjoin (T : Set F) :
    IntermediateField.adjoin L T ≤ (IntermediateField.adjoin Om T).restrictScalars L := by
  rw [IntermediateField.adjoin_le_iff]
  exact IntermediateField.subset_adjoin _ _

theorem map_mem_adjoin_image (T : Set FL) (a : FL) (ha : a ∈ IntermediateField.adjoin L T) :
    φ a ∈ IntermediateField.adjoin Om (φ '' T) := by
  have h1 : φ a ∈ (IntermediateField.adjoin L T).map φ := ⟨a, ha, rfl⟩
  rw [IntermediateField.adjoin_map] at h1
  have h2 : φ a ∈ (IntermediateField.adjoin Om (φ '' T)).restrictScalars L :=
    adjoin_le_restrictScalars_adjoin (Om := Om) (φ '' T) h1
  exact h2

theorem fg_top_of_adjoin_range_eq_top (hfg : (⊤ : IntermediateField L FL).FG)
    (hgen : IntermediateField.adjoin Om (Set.range φ) = ⊤) :
    (⊤ : IntermediateField Om F).FG := by
  classical
  obtain ⟨S, hS⟩ := hfg
  refine ⟨S.image φ, ?_⟩
  rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
  rintro _ ⟨a, rfl⟩
  have ha : a ∈ IntermediateField.adjoin L (S : Set FL) := by
    rw [hS]; exact IntermediateField.mem_top
  have := map_mem_adjoin_image (Om := Om) φ _ a ha
  rwa [Finset.coe_image]

theorem transcendental_map_of_linearIndependent (x0 : FL) (hx : Transcendental L x0)
    (hdisj : ∀ (n : ℕ) (a : Fin n → FL), LinearIndependent L a →
      LinearIndependent Om (fun i => φ (a i))) :
    Transcendental Om (φ x0) := by
  rintro ⟨P, hP0, hP⟩
  set n := P.natDegree + 1 with hn
  have hind : LinearIndependent L (fun i : Fin n => x0 ^ (i : ℕ)) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    set Q : L[X] := ∑ j : Fin n, monomial (j : ℕ) (g j) with hQdef
    have hQ : aeval x0 Q = 0 := by
      rw [← hg, hQdef, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [aeval_monomial, Algebra.smul_def]
    have hQ0 : Q = 0 := (transcendental_iff_injective.1 hx) (by rw [hQ, map_zero])
    have h3 := congrArg (fun q => q.coeff (i : ℕ)) hQ0
    simp only [hQdef, finset_sum_coeff, coeff_monomial, coeff_zero] at h3
    rw [Finset.sum_eq_single i] at h3
    · simpa using h3
    · intro j _ hj
      rw [if_neg]
      exact fun h => hj (Fin.ext h)
    · simp
  have h2 := hdisj n _ hind
  have hc : ∀ i : Fin n, P.coeff i = 0 := by
    have hsum : ∑ i : Fin n, P.coeff i • φ (x0 ^ (i : ℕ)) = 0 := by
      rw [← hP, aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • (φ x0) ^ i)]
      simp only [map_pow]
      rfl
    exact Fintype.linearIndependent_iff.1 h2 _ hsum
  apply hP0
  ext m
  rw [coeff_zero]
  by_cases hm : m < n
  · exact hc ⟨m, hm⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem isAlgebraic_adjoin_map_generator (x0 : FL) (halg : Algebra.IsAlgebraic (IntermediateField.adjoin L {x0}) FL)
    (hgen : IntermediateField.adjoin Om (Set.range φ) = ⊤) :
    Algebra.IsAlgebraic (IntermediateField.adjoin Om {φ x0}) F := by
  set K0 := IntermediateField.adjoin L {x0}
  set K' := IntermediateField.adjoin Om {φ x0}
  have hmem : ∀ z : K0, (φ : FL →+* F).comp (algebraMap K0 FL) z ∈ K'.toSubfield := fun z => by
    have := map_mem_adjoin_image (Om := Om) φ {x0} z z.2
    rw [Set.image_singleton] at this
    exact this
  let ψ : K0 →+* K' := ((φ : FL →+* F).comp (algebraMap K0 FL)).codRestrict K'.toSubfield hmem
  have hψ : Function.Injective ψ := ψ.injective
  have hcomp : (algebraMap K' F).comp ψ = (φ : FL →+* F).comp (algebraMap K0 FL) := by
    ext z; rfl
  have hint : ∀ y ∈ Set.range φ, IsIntegral K' y := by
    rintro _ ⟨a, rfl⟩
    exact ((Algebra.IsAlgebraic.isAlgebraic a).ringHom_of_comp_eq ψ φ hψ hcomp).isIntegral
  have htop : IntermediateField.adjoin K' (Set.range φ) = ⊤ := by
    rw [eq_top_iff]
    have h1 : IntermediateField.adjoin Om (Set.range φ) ≤
        (IntermediateField.adjoin K' (Set.range φ)).restrictScalars Om := by
      rw [IntermediateField.adjoin_le_iff]; exact IntermediateField.subset_adjoin _ _
    intro y _
    have hy : y ∈ IntermediateField.adjoin Om (Set.range φ) := by
      rw [hgen]; exact IntermediateField.mem_top
    exact h1 hy
  have hA := IntermediateField.isAlgebraic_adjoin hint
  rw [htop] at hA
  refine ⟨fun y => ?_⟩
  have h4 := hA.isAlgebraic (⟨y, IntermediateField.mem_top⟩ : (⊤ : IntermediateField K' F))
  exact IntermediateField.isAlgebraic_iff.1 h4

theorem mem_range_algebraMap_of_isAlgebraic₂ [IsAlgClosed Om] (a : F) (ha : IsAlgebraic Om a) :
    a ∈ Set.range (algebraMap Om F) := by
  obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.mp
    (IsAlgClosed.degree_eq_one_of_irreducible Om (minpoly.irreducible ha.isIntegral))
  exact ⟨c, hc⟩

end

theorem isFunField_tower_constantExtension {L FL F E : Type} [Field L] [Field FL] [Field F] [Field E]
    [Algebra L FL] [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E]
    (hT : TowHyp L FL F E) : B.IsFunField (AlgebraicClosure L) F := by
  letI : Algebra L F :=
    ((algebraMap (AlgebraicClosure L) F).comp (algebraMap L (AlgebraicClosure L))).toAlgebra
  haveI : IsScalarTower L (AlgebraicClosure L) F := IsScalarTower.of_algebraMap_eq fun c => rfl
  let φ : FL →ₐ[L] F := { algebraMap FL F with commutes' := fun c => hT.agree c }
  have hr : Set.range φ = Set.range (algebraMap FL F) := Set.ext fun _ => Iff.rfl
  obtain ⟨hfg, ⟨x0, hx0, hal⟩, -⟩ := hT.funField
  have hg : IntermediateField.adjoin (AlgebraicClosure L) (Set.range φ) = ⊤ := by
    rw [hr]; exact hT.gen
  exact ⟨fg_top_of_adjoin_range_eq_top φ hfg hg,
    ⟨φ x0, transcendental_map_of_linearIndependent φ x0 hx0 (fun n a ha => hT.disj n a ha), isAlgebraic_adjoin_map_generator φ x0 hal hg⟩,
    mem_range_algebraMap_of_isAlgebraic₂⟩

end V
end PadicSections

end

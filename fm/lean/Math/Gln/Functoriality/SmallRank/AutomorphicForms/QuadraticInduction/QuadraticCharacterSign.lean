import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.HeckeCharacterRestriction
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
open NumberField
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem conj_sq {K : Fld} {w : InfinitePlace K} {c : G} (h : IsConjAt K w c) : c * c = 1 := by
  obtain ⟨φ, -, hφ⟩ := h
  refine AlgEquiv.ext fun z => φ.injective ?_
  show φ (c (c z)) = φ z
  rw [hφ, hφ, Complex.conj_conj]
theorem conj_not_mem [IsTotallyComplex k'] {K : Fld} {w : InfinitePlace K} {c : G} (h : IsConjAt K w c) :
    c ∉ Gal k' := fun hc => by
  obtain ⟨φ, -, hφ⟩ := h
  have hr : ComplexEmbedding.IsReal (φ.comp (algebraMap k' Qb)) := ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => by
    show (starRingEnd ℂ) (φ x) = φ x
    rw [← hφ, mem_Gal.1 hc x x.2])
  exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) (InfinitePlace.isReal_mk_iff.2 hr)
theorem eta_re (C : CycExt k k' d s σ η) [IsTotallyComplex k'] (u : RP k) (y : ℝˣ) :
    (η.re u y : ℂ) = chR 1 0 y := by
  obtain ⟨χ, hker, ha⟩ := C.eta
  have hc : Continuous χ := cont_fin (N := k') inferInstance fun g hg => (hker g).2 hg
  obtain ⟨c, hcj⟩ := exists_conjAt k u.1
  have cm : c ∈ Gal k := conjAt_mem u.2 hcj
  have h1 := (ha.re ClassFieldsTheory.classFieldTheory_of_reciprocity hc u).1 ⟨c, cm⟩ hcj
  have h2 := (ha.re ClassFieldsTheory.classFieldTheory_of_reciprocity hc u).2
  have m1 : χ ⟨c, cm⟩ = -1 := by
    have sq : χ ⟨c, cm⟩ * χ ⟨c, cm⟩ = 1 := by
      rw [← map_mul]; convert map_one χ; exact Subtype.ext (conj_sq hcj)
    have ne : χ ⟨c, cm⟩ ≠ 1 := fun e => conj_not_mem (k' := k') hcj ((hker _).1 e)
    have : ((χ ⟨c, cm⟩ : ℂ) - 1) * ((χ ⟨c, cm⟩ : ℂ) + 1) = 0 := by
      have := congrArg Units.val sq; push_cast at this; linear_combination this
    rcases mul_eq_zero.1 this with e | e
    · exact absurd (Units.ext (sub_eq_zero.1 e)) ne
    · exact Units.ext (by push_cast; linear_combination e)
  rcases lt_or_gt_of_ne y.ne_zero with hy | hy
  · have e : y = -1 * (-y) := by ext; simp
    rw [e, map_mul, h1, m1, h2 (-y) (by simpa using hy)]
    simp [chR, sign_neg hy]
  · rw [h2 y hy]; simp [chR, sign_pos hy]
end BaseChangeAndInduction.QuadraticCharacterInduction

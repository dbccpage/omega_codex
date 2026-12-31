import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.ConstantFieldFinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.BivariatePolynomial
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.RootCounts

open Polynomial

noncomputable section

namespace PadicSections
namespace G
namespace ConstantEmbeddingCoefficients
open HE

variable {p l : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {D : Datum K} [CharP D.Om p]

def e1R (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) : LevelConstantsFiniteness.constantsSubfield p D →+* RatFuncZModClosure p where
  toFun c := e1 c
  map_one' := he1.2.2.1
  map_mul' x y := (he1.2.2.2 x x.2 y y.2).2
  map_zero' := by
    have h := (he1.2.2.2 0 (LevelConstantsFiniteness.constantsSubfield p D).zero_mem 0 (LevelConstantsFiniteness.constantsSubfield p D).zero_mem).1
    simp only [add_zero] at h
    show e1 0 = 0
    have : e1 0 + e1 0 - e1 0 = e1 0 - e1 0 := by rw [← h]
    simpa using this
  map_add' x y := (he1.2.2.2 x x.2 y y.2).1

theorem e1_zero (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) : e1 0 = 0 :=
  (e1R e1 he1).map_zero

theorem coeff_cMapE1 (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (f : Polynomial D.Om) (n : ℕ) :
    (cMapE1 p D e1 f).coeff n = e1 (f.coeff n) := by
  unfold cMapE1
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb; simp [hb]
  · intro hn
    rw [notMem_support_iff.mp hn, e1_zero e1 he1]; simp

theorem cMapE1_map_subtype (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1)
    (f : Polynomial (LevelConstantsFiniteness.constantsSubfield p D)) :
    cMapE1 p D e1 (f.map (LevelConstantsFiniteness.constantsSubfield p D).subtype) = f.map (e1R e1 he1) := by
  ext n
  rw [coeff_cMapE1 e1 he1, coeff_map, coeff_map]
  rfl

theorem lift_of (f : Polynomial D.Om) (hf : ∀ i, f.coeff i ∈ algebraicConstants p D) :
    ∃ f' : Polynomial (LevelConstantsFiniteness.constantsSubfield p D), f'.map (LevelConstantsFiniteness.constantsSubfield p D).subtype = f := by
  have h : f ∈ Polynomial.lifts (LevelConstantsFiniteness.constantsSubfield p D).subtype :=
    (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hf n⟩, rfl⟩
  exact h

theorem cMapE1_add (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (f g : Polynomial D.Om)
    (hf : ∀ i, f.coeff i ∈ algebraicConstants p D) (hg : ∀ i, g.coeff i ∈ algebraicConstants p D) :
    cMapE1 p D e1 (f + g) = cMapE1 p D e1 f + cMapE1 p D e1 g := by
  obtain ⟨f', rfl⟩ := lift_of f hf
  obtain ⟨g', rfl⟩ := lift_of g hg
  rw [← Polynomial.map_add, cMapE1_map_subtype e1 he1, cMapE1_map_subtype e1 he1, cMapE1_map_subtype e1 he1, Polynomial.map_add]

theorem cMapE1_mul_of_coeff_mem (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (f g : Polynomial D.Om)
    (hf : ∀ i, f.coeff i ∈ algebraicConstants p D) (hg : ∀ i, g.coeff i ∈ algebraicConstants p D) :
    cMapE1 p D e1 (f * g) = cMapE1 p D e1 f * cMapE1 p D e1 g := by
  obtain ⟨f', rfl⟩ := lift_of f hf
  obtain ⟨g', rfl⟩ := lift_of g hg
  rw [← Polynomial.map_mul, cMapE1_map_subtype e1 he1, cMapE1_map_subtype e1 he1, cMapE1_map_subtype e1 he1, Polynomial.map_mul]

theorem coeff_mul_mem (f g : Polynomial D.Om) (S : Subfield D.Om)
    (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) : ∀ i, (f * g).coeff i ∈ S := by
  intro i
  rw [coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hf _) (hg _)

end ConstantEmbeddingCoefficients
end G
end PadicSections

end

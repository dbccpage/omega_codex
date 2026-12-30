import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalRelation.Algebraic
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalRelation.Domain
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G

theorem coeff_coefficient_map {K : Type} [Field K] (D : HE.Datum K) (j : D.Om → HE.Cl K)
    (P : Polynomial D.Om) (n : ℕ) :
    (HE.mapCoefficients₂ D j P).coeff n = if n ∈ P.support then j (P.coeff n) else 0 := by
  classical
  unfold HE.mapCoefficients₂
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

theorem zero_mem_kSet₃ {K : Type} [Field K] {p : ℕ} (hp : p ≠ 0) :
    (0 : HE.Cl K) ∈ HE.kSet (K := K) p := ⟨1, le_rfl, by simp [hp]⟩

theorem autK_map_zero {K : Type} [Field K] {p : ℕ} (hp : p ≠ 0) {si si' : HE.Cl K → HE.Cl K}
    (hA : HE.IsInverseConstantAutPair (K := K) p si si') : si 0 = 0 := by
  have h0 := zero_mem_kSet₃ (K := K) hp
  have := (hA.2.2.2.2 0 h0 0 h0).1
  simp only [add_zero] at this
  have h2 : si 0 + si 0 - si 0 = si 0 - si 0 := by rw [← this]
  simpa using h2

theorem autK_map_ne_zero {K : Type} [Field K] {p : ℕ} (hp : p ≠ 0) {si si' : HE.Cl K → HE.Cl K}
    (hA : HE.IsInverseConstantAutPair (K := K) p si si') {z : HE.Cl K} (hz : z ∈ HE.kSet (K := K) p) (h0 : z ≠ 0) :
    si' z ≠ 0 := by
  intro h
  have := (hA.2.2.1 z hz).1
  rw [h, autK_map_zero hp hA] at this
  exact h0 this.symm

theorem constant_embedding_zero {K : Type} [Field K] {p : ℕ} (hp : p ≠ 0) (D : HE.Datum K)
    {io : D.Om → HE.Cl K} (hio : HE.IsEquivariantConstantEmbedding p D io) : io 0 = 0 := by
  have h0 : (0 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_rfl, by simp [hp]⟩
  have := (hio.2.2.2.1 0 h0 0 h0).1
  simp only [add_zero] at this
  have h2 : io 0 + io 0 - io 0 = io 0 - io 0 := by rw [← this]
  simpa using h2

theorem coefficient_map_coeff_mem_constants {K : Type} [Field K] {p : ℕ} (hp : p ≠ 0) (D : HE.Datum K)
    {io : D.Om → HE.Cl K} (hio : HE.IsEquivariantConstantEmbedding p D io) {si si' : HE.Cl K → HE.Cl K}
    (hA : HE.IsInverseConstantAutPair (K := K) p si si') (P : Polynomial D.Om) (hk : ∀ n, P.coeff n ∈ HE.algebraicConstants p D) :
    (∀ n, (HE.mapCoefficients₂ D (si' ∘ io) P).coeff n ∈ HE.kSet (K := K) p) := by
  intro n
  rw [coeff_coefficient_map]
  split_ifs
  · exact hA.2.1 (hio.2.1 (hk n))
  · exact zero_mem_kSet₃ hp

theorem coefficient_map_ne_zero {K : Type} [Field K] {p : ℕ} (hp : p ≠ 0) (D : HE.Datum K)
    {io : D.Om → HE.Cl K} (hio : HE.IsEquivariantConstantEmbedding p D io) {si si' : HE.Cl K → HE.Cl K}
    (hA : HE.IsInverseConstantAutPair (K := K) p si si') (P : Polynomial D.Om) (hk : ∀ n, P.coeff n ∈ HE.algebraicConstants p D)
    (hP : P ≠ 0) : HE.mapCoefficients₂ D (si' ∘ io) P ≠ 0 := by
  classical
  obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hP
  intro h
  have e := congrArg (fun R => Polynomial.coeff R n) h
  simp only [coeff_coefficient_map, if_pos hn, Polynomial.coeff_zero, Function.comp] at e
  have hn0 : P.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  have h0 : (0 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_rfl, by simp [hp]⟩
  have hio0 : io (P.coeff n) ≠ 0 := by
    intro h'
    rw [← constant_embedding_zero hp D hio] at h'
    exact hn0 (hio.1 (hk n) h0 h')
  exact autK_map_ne_zero hp hA (hio.2.1 (hk n)) hio0 e

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelLine
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.DiscRestriction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.EvaluationConstants
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.UnitSeries
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.SpanningRows
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.LevelBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.Injectivity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.OverSubring
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section Cm4
variable {l f r r' : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {S : Sv P r} {S' : Sv P r'} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S')
def SystemWithCoeffRows {I : Type} (E : Set (I → S.K)) (lf : ℤ → I → S.K) (n k' : ℕ) : Set (I → S.K) :=
  E ∪ lf '' {i : ℤ | -(n : ℤ) ≤ i ∧ i < -(n : ℤ) + k'}

theorem systemWithCoeffRows_mem {I : Type} (U : Subring S.K) {E : Set (I → S.K)} {lf : ℤ → I → S.K} (hE : ∀ e ∈ E, ∀ p, e p ∈ U) (hlf : ∀ i p, lf i p ∈ U)
    (n k' : ℕ) : ∀ e ∈ SystemWithCoeffRows E lf n k', ∀ p, e p ∈ U := by
  rintro e (he | ⟨i, -, rfl⟩) p
  · exact hE e he p
  · exact hlf i p

theorem systemWithCoeffRows_ker {q d : ℕ} {t : Fin (d + 1) → W.K} {u : W.K} (U : Subring S.K) (hU : U ≤ RationalSeriesSubring₂ S) {E : Set (PoleGeneratorIndex S'.D q → S.K)}
    {lf : ℤ → PoleGeneratorIndex S'.D q → S.K} (hE : ∀ e ∈ E, ∀ p, e p ∈ U) (hlf : ∀ i p, lf i p ∈ U) {n : ℕ}
    (hk : ∀ v : PoleGeneratorIndex S'.D q → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) → (IsTwistedSectionAtLevel W.C t u n (SeriesGeneratorCombination X' W q v) ↔ ∀ e ∈ E, ∑ p, e p * v p = 0))
    (hc : ∀ i (v : PoleGeneratorIndex S'.D q → S.K), (∀ p, v p ∈ RationalSeriesSubring₂ S) → W.C.co (SeriesGeneratorCombination X' W q v * u) 0 i = ∑ p, lf i p * v p)
    (k' : ℕ) (v : PoleGeneratorIndex S'.D q → U) :
    (∀ e ∈ SystemOverSubring U (SystemWithCoeffRows E lf n k'), ∑ p, e p * v p = 0) ↔
      IsTwistedSectionAtLevel W.C t u n (SeriesGeneratorCombination X' W q fun p => (v p : S.K)) ∧ ∀ i < -(n : ℤ) + k', W.C.co (SeriesGeneratorCombination X' W q (fun p => (v p : S.K)) * u) 0 i = 0 := by
  have hv : ∀ p, ((v p : U) : S.K) ∈ RationalSeriesSubring₂ S := fun p => hU (v p).2
  rw [systemOverSubring_solution_iff U _ (systemWithCoeffRows_mem U hE hlf n k') v]
  constructor
  · intro h
    have hS : IsTwistedSectionAtLevel W.C t u n (SeriesGeneratorCombination X' W q fun p => (v p : S.K)) := (hk _ hv).2 fun e he => h e (Or.inl he)
    refine ⟨hS, fun i hi => ?_⟩
    by_cases hi0 : i < -(n : ℤ)
    · exact coeff_section_mul_eq_zero_of_lt W.C hS 0 i hi0
    · rw [hc i _ hv]
      exact h _ (Or.inr ⟨i, ⟨by omega, hi⟩, rfl⟩)
  · rintro ⟨hS, hlow⟩ e (he | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
    · exact (hk _ hv).1 hS e he
    · rw [← hc i _ hv]; exact hlow i hi2

theorem systemWithCoeffRows_succ {I : Type} (U : Subring S.K) (E : Set (I → S.K)) (lf : ℤ → I → S.K) (hlf : ∀ i p, lf i p ∈ U) (n k' : ℕ) :
    SystemOverSubring U (SystemWithCoeffRows E lf n (k' + 1)) = insert (fun p => (⟨lf (-(n : ℤ) + k') p, hlf _ p⟩ : U)) (SystemOverSubring U (SystemWithCoeffRows E lf n k')) := by
  ext e
  simp only [SystemOverSubring, SystemWithCoeffRows, Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨i, ⟨hi1, hi2⟩, hi⟩)
    · exact Or.inr (Or.inl h)
    · by_cases hik : i = -(n : ℤ) + k'
      · left; funext p; apply Subtype.ext
        show (e p : S.K) = lf (-(n : ℤ) + k') p
        rw [← hik]; exact (congrFun hi p).symm
      · right; right; exact ⟨i, ⟨hi1, by push_cast at hi2; omega⟩, hi⟩
  · rintro (h | h | ⟨i, ⟨hi1, hi2⟩, hi⟩)
    · right; refine ⟨-(n : ℤ) + k', ⟨by omega, by push_cast; omega⟩, ?_⟩; rw [h]
    · exact Or.inl h
    · right; exact ⟨i, ⟨hi1, by push_cast; omega⟩, hi⟩

theorem systemOverSubring_solution_iff_inclusion {I : Type} [Fintype I] {Ph : Type} [Field Ph] (U V : Subring S.K) (hUV : U ≤ V) (φ : V →+* Ph) (E : Set (I → S.K))
    (hE : ∀ e ∈ E, ∀ p, e p ∈ U) (y : I → Ph) :
    (∀ e ∈ SystemOverSubring V E, ∑ p, φ (e p) * y p = 0) ↔ ∀ e ∈ SystemOverSubring U E, ∑ p, φ (Subring.inclusion hUV (e p)) * y p = 0 := by
  constructor
  · intro h e he
    exact h (fun p => Subring.inclusion hUV (e p)) he
  · intro h e he
    have := h (fun p => ⟨(e p : S.K), hE _ he p⟩) he
    convert this using 3
    rfl
end Cm4
end PadicSections.G.LocalCurveModels.Q

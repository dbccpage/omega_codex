import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.PoleOrders
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section G
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {Ω κ : Type} [Field Ω] [Field κ]
  {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S' : Sv P r'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)

theorem expansion_injective₂ : Function.Injective X'.ex := by
  have : Nontrivial S'.K := ⟨⟨0, 1, fun h => by
    have := congrArg (fun y => S'.C.co y 0 0) h
    simp only [map_zero, co_one_apply_eq_ite, if_true] at this
    exact zero_ne_one this⟩⟩
  exact X'.ex.injective

def NonGapIndexEmbedding (q : ℕ) (e : {e : Fin (r' + 1) × Fin q // ((e.1, (e.2 : ℕ)) : PolarIndex r') ∉ S'.D.Γ}) : PolarIndex r' := (e.1.1, (e.1.2 : ℕ))

theorem nonGapIndexEmbedding_inj (q : ℕ) : Function.Injective (NonGapIndexEmbedding (S' := S') q) := by
  intro e e' h
  simp only [NonGapIndexEmbedding, Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext h.1 (Fin.ext h.2))

theorem exists_rational_generatorCombination (m q : ℕ) (hm : m ≤ q) (x : F') (hx : ExpansionIsSectionAtLevel X' m x) (k₀ : FinitePadicSubfield l) (hk : ∀ j n, S'.C.co (X'.ex x) j n ∈ k₀.1) :
    ∃ v, (∀ o, b.j (v o) ∈ k₀.1) ∧ x = GeneratorCombination X' q v := by
  rw [poleBounded_iff_mem_A_and_coeff_eq_zero] at hx
  obtain ⟨hA, hpole⟩ := hx
  have hw : ∀ j n, ∃ w, b.j w = S'.C.co (X'.ex x) j n := fun j n => exists_embedding_eq_of_mem_finiteExtension b k₀ (hk j n)
  choose w hw using hw
  refine ⟨fun o => o.elim (w 0 0) (fun e => w e.1.1 (-(((e.1.2 : ℕ) : ℤ) + 1))), fun o => ?_, ?_⟩
  · cases o with
    | none => simp only [Option.elim]; rw [hw]; exact hk 0 0
    | some e => simp only [Option.elim]; rw [hw]; exact hk _ _
  apply expansion_injective₂ X'
  apply laurent_ext_coeff S'.C.toLr
  intro j n
  rw [coeff_ex_sv_eq_sum, Fintype.sum_option, coeff_expansion_poleGenerator_none]
  simp only [Option.elim, coeff_expansion_poleGenerator_some, hw]
  have hs := ((S'.C.ft (X'.ex x)).1.mp hA) j n
  rw [X'.pl.2.1] at hs
  have h2 : HasSum (fun p => po (S'.C.co (X'.ex x)) p * (IntegerSubring₃ k).subtype (S'.D.a p j n))
      (∑ p ∈ Finset.univ.image (NonGapIndexEmbedding (S' := S') q), po (S'.C.co (X'.ex x)) p * (IntegerSubring₃ k).subtype (S'.D.a p j n)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro p hp
    by_cases hΓ : p ∈ S'.D.Γ
    · simp [(S'.D.ec p).1 hΓ]
    · have hq : q ≤ p.2 := by
        by_contra hlt
        apply hp
        exact Finset.mem_image.mpr ⟨⟨(p.1, ⟨p.2, by omega⟩), hΓ⟩, Finset.mem_univ _, rfl⟩
      have := hpole p.1 (p.2 - m)
      have e2 : (-((p.2 - m + m + 1 : ℕ) : ℤ)) = -((p.2 : ℤ) + 1) := by
        have : p.2 - m + m = p.2 := by omega
        rw [this]; push_cast; ring
      rw [e2] at this
      simp only [po, this, zero_mul]
  rw [Finset.sum_image (fun e _ e' _ h => nonGapIndexEmbedding_inj q h)] at h2
  have h3 := hs.unique h2
  simp only [NonGapIndexEmbedding, po, Subring.coe_subtype] at h3
  rw [sub_eq_iff_eq_add] at h3
  rw [h3]
  split_ifs with hn
  · subst hn; simp only [mul_one]; ring
  · simp only [mul_zero, zero_add, add_zero]

theorem exists_generatorCombination_of_poleBounded (m q : ℕ) (hm : m ≤ q) (x : F') (hx : ExpansionIsSectionAtLevel X' m x) : ∃ v, x = GeneratorCombination X' q v := by
  obtain ⟨k', hk'⟩ := (X'.xp.2.2 x).2.1
  obtain ⟨v, -, hv⟩ := exists_rational_generatorCombination X' m q hm x hx k' hk'
  exact ⟨v, hv⟩
end G
end PadicSections.G.LocalCurveModels.Q

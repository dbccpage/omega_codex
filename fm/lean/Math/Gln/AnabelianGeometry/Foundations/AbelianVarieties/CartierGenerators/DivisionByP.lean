import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GenericPoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.SectionValues
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.GeneratorAtPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.G.SectionQuotientFieldDegree PadicSections.G.DegreeQuotientField IntermediateField

theorem fl_add_lattice {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p h : ℕ} {k : Type} [Field k]
    [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (X y : T.M)
    (hy : y ∈ T.Λ) : T.fl (X + y) = T.fl X := by
  apply le_antisymm
  · have h1 := hT.o5d X (-y)
    rw [sub_neg_eq_add, hT.o5c _ (T.Λ.neg_mem hy), sup_bot_eq] at h1
    exact h1
  · have h1 := hT.o5d (X + y) y
    rw [add_sub_cancel_right, hT.o5c _ hy, sup_bot_eq] at h1
    exact h1

theorem generic_add_lattice_iff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p h : ℕ} {k : Type} [Field k]
    [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (X y : T.M) (hy : y ∈ T.Λ) : T.Gen h L (X + y) ↔ T.Gen h L X := by
  unfold ThetaVarietyData.Gen
  rw [fl_add_lattice hT X y hy]

theorem gen_of_p (hPp : MultiplicationByIntegerProperty) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (X : T.M) (hX : T.Gen h (k0 K k Ω) (p • X)) :
    T.Gen h (k0 K k Ω) X := by
  have hc0 := Products₂.c0 p K k Ω hp hU
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hc0.1
  have htr1 : Algebra.trdeg K (k0 K k Ω) < Cardinal.aleph0 := hC.2
  have htr2 : Algebra.trdeg K (T.fl (p • X)) < Cardinal.aleph0 :=
    lt_of_le_of_lt (hT.o5b _) Cardinal.natCast_lt_aleph0
  obtain ⟨L, hL, hle, halg⟩ := hc0.2.2.1 (k0 K k Ω) (T.fl (p • X)) htr1 htr2
  have hflX : T.fl X ≤ L := (hPp p K k Ω hp hU h T hT).1 L X hL (le_sup_right.trans hle)
  have hsub : adjoin (k0 K k Ω) (T.fl (p • X) : Set Ω) ≤ adjoin (k0 K k Ω) (T.fl X : Set Ω) :=
    adjoin.mono _ _ _ (pointField_nsmul_le T hT X p)
  have hincl : ∀ x ∈ k0 K k Ω ⊔ T.fl (p • X), x ∈ adjoin (k0 K k Ω) (T.fl (p • X) : Set Ω) := by
    intro x hx
    have h2 : k0 K k Ω ⊔ T.fl (p • X) ≤
        (adjoin (k0 K k Ω) (T.fl (p • X) : Set Ω)).restrictScalars K := by
      refine sup_le ?_ ?_
      · intro c hc
        exact (adjoin (k0 K k Ω) (T.fl (p • X) : Set Ω)).algebraMap_mem ⟨c, hc⟩
      · intro c hc
        exact subset_adjoin (k0 K k Ω) _ hc
    exact h2 hx
  unfold ThetaVarietyData.Gen at hX ⊢
  apply le_antisymm
  · rw [← hX]
    apply trdeg_le_of_forall_isAlgebraic
    intro x hx
    have hS : adjoin (k0 K k Ω) (T.fl X : Set Ω) ≤
        (algebraicClosure (adjoin (k0 K k Ω) (T.fl (p • X) : Set Ω)) Ω).restrictScalars (k0 K k Ω) := by
      rw [adjoin_le_iff]
      intro z hz
      rw [SetLike.mem_coe, mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_of_intermediateField_subset (k0 K k Ω ⊔ T.fl (p • X)) (adjoin (k0 K k Ω) (T.fl (p • X) : Set Ω))
        hincl (halg z (hflX hz))
    have := hS hx
    rw [mem_restrictScalars, mem_algebraicClosure_iff] at this
    exact this
  · rw [← hX]
    apply trdeg_le_of_forall_isAlgebraic
    intro x hx
    exact isAlgebraic_algebraMap (⟨x, hsub hx⟩ : adjoin (k0 K k Ω) (T.fl X : Set Ω))

theorem exists_generic_prime_smul_sub_mem_lattice (hPp : MultiplicationByIntegerProperty) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (a : T.M)
    (ha : T.Gen h (k0 K k Ω) a) (hfa : T.IsFixedOverSubfield L a) :
    ∃ a' : T.M, p • a' - a ∈ T.Λ ∧ T.Gen h (k0 K k Ω) a' ∧ T.IsFixedOverSubfield L a' := by
  have hC := baseConstantField_closed_of_universal hU
  obtain ⟨X₀, hX₀⟩ := hT.o6c (k0 K k Ω) hC
  have hpX := PadicSections.G.DegreeGenericProof.degreeGenericPoint_of hPp p K k Ω hp hU h T hT X₀ hX₀
  obtain ⟨s, -, -, hG⟩ := (hT.o6d _ hC _ hpX).2 a
  obtain ⟨σ, -, hlam⟩ := hG ha
  have hpa : p • (σ • X₀) = σ • (p • X₀) := (map_nsmul (DistribSMul.toAddMonoidHom T.M σ) p X₀).symm
  have hlam' : p • (σ • X₀) - a ∈ T.Λ := by rw [hpa]; exact hlam
  have heq : p • (σ • X₀) = a + (p • (σ • X₀) - a) := by abel
  have hfl : T.fl (p • (σ • X₀)) ≤ L := by
    rw [heq, fl_add_lattice hT a _ hlam']
    exact PointFieldValueMembership.fieldOfDefinition_le_of_fixed₂ hp hU hT L hL a hfa
  have hfl2 : T.fl (σ • X₀) ≤ L := (hPp p K k Ω hp hU h T hT).1 L _ hL hfl
  obtain ⟨y, hy, hfx⟩ := hT.o6b L hL _ hfl2
  have hgen'' : T.Gen h (k0 K k Ω) (σ • X₀) := by
    apply gen_of_p hPp hp hU hT
    rw [heq, generic_add_lattice_iff hT _ a _ hlam']
    exact ha
  refine ⟨σ • X₀ + y, ?_, (generic_add_lattice_iff hT _ _ y hy).2 hgen'', hfx⟩
  have : p • (σ • X₀ + y) - a = (p • (σ • X₀) - a) + p • y := by rw [smul_add]; abel
  rw [this]
  exact T.Λ.add_mem hlam' (T.Λ.nsmul_mem hy p)

end PadicSections.G.Mv

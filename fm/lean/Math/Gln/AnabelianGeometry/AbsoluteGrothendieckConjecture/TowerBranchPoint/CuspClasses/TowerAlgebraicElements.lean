import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.CuspClassLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.SameClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PointsAgree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.LinearSystems

namespace AbsoluteGrothendieck.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem map_mem_of_isIntegral_of_integrallyClosed {E K Ω : Type} [Field E] [Field K] [Field Ω] [Algebra E K] (φ : K →+* Ω) (S : Subfield Ω)
    (hS : ∀ s, IsIntegral S s → s ∈ S) (h : ∀ e : E, φ (algebraMap E K e) ∈ S) {a : K} (ha : IsIntegral E a) :
    φ a ∈ S := by
  let ψ : E →+* S := (φ.comp (algebraMap E K)).codRestrict S h
  obtain ⟨q, q1, q2⟩ := ha
  refine hS _ ⟨q.map ψ, q1.map ψ, ?_⟩
  rw [Polynomial.eval₂_map]
  have := congrArg φ q2
  rw [Polynomial.hom_eval₂, map_zero] at this
  exact this

theorem map_mem_of_nonconstant_mem (h : In p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {Ω : Type} [Field Ω]
    (φ : T.KK →+* Ω) (S : Subfield Ω) (hS : ∀ s, IsIntegral S s → s ∈ S)
    (hk : ∀ c, φ (algebraMap (Qb p) T.KK c) ∈ S) {u : T.KK} (hu : u ∈ T.M V)
    (hc : ∀ c, u ≠ algebraMap (Qb p) T.KK c) (hus : φ u ∈ S) (a : T.KK) : φ a ∈ S := by
  obtain ⟨h1, h2, -⟩ := h.h.gal X A T V hV
  have ht : Transcendental (Qb p) (⟨u, hu⟩ : T.M V) := fun ha => by
    obtain ⟨c, h3⟩ := FunctionFieldAdelesRiemannRoch.const_of_algebraic ha
    exact hc c (congrArg Subtype.val h3)
  have h3 := (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds₂ _ ht).1
  have h4 : (Qb p)⟮(⟨u, hu⟩ : T.M V)⟯ ≤ (S.comap (φ.comp (algebraMap (T.M V) T.KK))).toIntermediateField hk :=
    IntermediateField.adjoin_simple_le_iff.mpr hus
  refine map_mem_of_isIntegral_of_integrallyClosed (E := T.M V) φ S hS (fun e => ?_) (Algebra.IsIntegral.isIntegral a)
  exact map_mem_of_isIntegral_of_integrallyClosed (E := (Qb p)⟮(⟨u, hu⟩ : T.M V)⟯) (φ.comp (algebraMap (T.M V) T.KK)) S hS (fun e => h4 e.2)
    (Algebra.IsIntegral.isIntegral e)

theorem algebraicClosure_closed_and_mem_iff {Ω : Type} [Field Ω] (K : Subfield Ω) :
    (∀ s, IsIntegral (algebraicClosure K Ω).toSubfield s → s ∈ (algebraicClosure K Ω).toSubfield) ∧
    ∀ s, s ∈ (algebraicClosure K Ω).toSubfield ↔ isAlgebraicOverSubfield K s := by
  refine ⟨fun s hs => mem_algebraicClosure_iff'.mpr (isIntegral_trans (A := algebraicClosure K Ω) _ hs), fun s => ?_⟩
  change s ∈ algebraicClosure K Ω ↔ _
  rw [mem_algebraicClosure_iff]
  constructor
  · rintro ⟨q, h0, h1⟩
    refine ⟨q.map K.subtype, by simpa using h0, fun n => by simp, ?_⟩
    rw [Polynomial.eval_map]
    exact h1
  · rintro ⟨q, h0, h1, h2⟩
    obtain ⟨q', rfl⟩ := (Polynomial.mem_lifts (f := K.subtype) q).mp
      ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, h1 n⟩, rfl⟩)
    exact ⟨q', fun h3 => h0 (by rw [h3, Polynomial.map_zero]), by rwa [Polynomial.eval_map] at h2⟩

theorem exists_isPt_along_common_subfield₂ (h : In p) (T T' : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {n0 n : ℕ} (G0 : GaussField₂ p n0)
    (G : GaussField₂ p n) (j : T.KK →+* G0.CC) (j' : T'.KK →+* G0.CC) (hj : IsEmbeddingOverAlgClosure₃ T G0 j) (hj' : IsEmbeddingOverAlgClosure₃ T' G0 j')
    {u : T.KK} {u' : T'.KK} (hu : u ∈ T.M V) (hu' : u' ∈ T'.M V) (hc : ∀ c, u ≠ algebraMap (Qb p) T.KK c)
    (he : j u = j' u') {τ : T.KK →+* G.CC} {q : G.De → X.F} (hτ : IsPt T V G τ q) :
    ∃ (io : T'.KK →+* G.CC) (q' : G.De → X.F), IsPt T' V G io q' ∧ ∀ a a', j a = j' a' → io a' = τ a := by
  have hc' : ∀ c, u' ≠ algebraMap (Qb p) T'.KK c := fun c h1 => hc c (j.injective (by rw [he, h1, hj, hj']))
  let K : Subfield T'.KK := j.fieldRange.comap j'
  let e := RingEquiv.ofBijective j.rangeRestrictField j.rangeRestrictField_bijective
  let ψ : K →+* G.CC := τ.comp ((e.symm : j.fieldRange →+* T.KK).comp
    ((j'.comp K.subtype).codRestrict j.fieldRange fun a => a.2))
  let : Algebra K G.CC := ψ.toAlgebra
  have hK : ∀ c, algebraMap (Qb p) T'.KK c ∈ K := fun c => ⟨algebraMap (Qb p) T.KK c, by rw [hj, hj']⟩
  have : Algebra.IsAlgebraic K T'.KK := ⟨fun a => mem_algebraicClosure_iff.mp (map_mem_of_nonconstant_mem h T' hV (RingHom.id _) _
    (algebraicClosure_closed_and_mem_iff K).1 (fun c => (algebraicClosure K T'.KK).algebraMap_mem ⟨_, hK c⟩) hu' hc'
    ((algebraicClosure K T'.KK).algebraMap_mem ⟨_, u, he⟩) a)⟩
  let i : T'.KK →ₐ[K] G.CC := IsAlgClosed.lift
  have hi : ∀ a a', j a = j' a' → (i : T'.KK →+* G.CC) a' = τ a := fun a a' h1 =>
    (i.commutes ⟨a', a, h1⟩).trans (congrArg τ (e.symm_apply_eq.mpr (Subtype.ext h1.symm)))
  have hO : IsEmbeddingOverAlgClosure₃ T' G i := fun s => (hi _ _ ((hj s).trans (hj' s).symm)).trans (hτ.1 s)
  have hC : ∀ s, G.io (algebraMap (Qb p) ℂ_[p] s) ∈ G.C' := fun s => (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
  have hx : ∀ T : Pre0 A, T.x ∈ T.M V := fun T => (T.M V).algebraMap_mem _
  have tr : ∀ S : Subfield G.CC, (∀ s, IsIntegral S s → s ∈ S) → G.C' ≤ S →
      ((i : T'.KK →+* G.CC) T'.x ∈ S ↔ τ T.x ∈ S) := fun S h1 h2 =>
    have k1 : ∀ c, τ (algebraMap (Qb p) T.KK c) ∈ S := fun c => h2 (hτ.1 c ▸ hC c)
    have k2 : ∀ c, (i : T'.KK →+* G.CC) (algebraMap (Qb p) T'.KK c) ∈ S := fun c => h2 (hO c ▸ hC c)
    ⟨fun h3 => map_mem_of_nonconstant_mem h T hV τ S h1 k1 hu hc
        (hi _ _ he ▸ map_mem_of_nonconstant_mem h T' hV i S h1 k2 (hx T') (coordinate_ne_algebraMap₂ T') h3 u') _,
      fun h3 => map_mem_of_nonconstant_mem h T' hV i S h1 k2 hu' hc'
        (by rw [hi _ _ he]; exact map_mem_of_nonconstant_mem h T hV τ S h1 k1 (hx T) (coordinate_ne_algebraMap₂ T) h3 u) _⟩
  have h1 : isAlgebraicOverSubfield G.FF ((i : T'.KK →+* G.CC) T'.x) := ((algebraicClosure_closed_and_mem_iff G.FF).2 _).mp ((tr _ (algebraicClosure_closed_and_mem_iff G.FF).1 fun c hc =>
    (algebraicClosure G.FF G.CC).algebraMap_mem ⟨c, by
      change c ∈ (G.FF : Set G.CC)
      rw [G.FF_eq]
      exact subset_closure (Subfield.subset_closure (Or.inl hc))⟩).mpr (((algebraicClosure_closed_and_mem_iff G.FF).2 _).mpr hτ.2.2.1))
  obtain ⟨q', hq'⟩ := (h.h.gal X A T' V hV).2.2.2.2.2.2.2 n G i hO h1
  refine ⟨i, q', ⟨hO, fun h2 => hτ.2.1 ((tr G.C' (fun s hs => ?_) le_rfl).mp h2), h1, hq'⟩, hi⟩
  have := G.C'_alg
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one G.C' s
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hs))
  exact hc ▸ c.2

end
end AbsoluteGrothendieck.W82.Eg

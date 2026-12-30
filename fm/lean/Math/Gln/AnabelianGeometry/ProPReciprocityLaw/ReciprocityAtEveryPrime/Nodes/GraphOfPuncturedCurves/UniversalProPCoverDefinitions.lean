import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Places
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedCurvesAndGraphsOfGroups

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Graph
open Filter Topology MulAction
open Forms.Rigidity (Place IsFunctionField)
open scoped Pointwise

variable {p : ℕ} {k M F Ω D J : Type} [Field k] [Field M] [Field F] [Field Ω] [Algebra M Ω] [Algebra F Ω] [Group D]
  [MulSemiringAction D F]

theorem smul_eq_iff {x : D} {V W : ValuationSubring F} : x • V = W ↔ ∀ y, y ∈ V ↔ x • y ∈ W := by
  simp [smul_eq_iff_eq_inv_smul, SetLike.ext_iff (p := V), ValuationSubring.mem_inv_pointwise_smul_iff]

variable [TopologicalSpace D] [IsTopologicalGroup D]

variable (p F) in
structure IsCover [Algebra k Ω] (z : J → D) (π : Gal(Ω/M) →* D) (O : J → Place k Ω) : Prop where
  continuous : Continuous π
  surjective : Function.Surjective π
  eq_one_iff : ∀ s, π s = 1 ↔ ∀ N : Subgroup Gal(Ω/M), N.Normal → IsOpen (N : Set Gal(Ω/M)) → (∃ n, N.index = p ^ n) →
    (∀ V : Place k Ω, (∀ j, (O j).ring.comap (algebraMap M Ω) ≠ V.ring.comap (algebraMap M Ω)) →
      stabilizer _ V.ring ≤ N) → s ∈ N
  map_stabilizer : ∀ j, (stabilizer _ (O j).ring).map π = procyclicSubgroup (z j)
  mem_range : ∀ x ∈ IntermediateField.fixedField π.ker, x ∈ Set.range (algebraMap F Ω)
  map_smul : ∀ s (y : F), algebraMap F Ω (π s • y) = s (algebraMap F Ω y)

def CoversAreCurves (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {M F Ω D E J : Type} [Field M] [Field F] [Field Ω] [Algebra (PadicAlgCl p) M] [Algebra (PadicAlgCl p) F]
    [Algebra (PadicAlgCl p) Ω] [Algebra M F] [Algebra M Ω] [Algebra F Ω] [IsScalarTower M F Ω]
    [IsScalarTower (PadicAlgCl p) M F] [IsScalarTower (PadicAlgCl p) M Ω] [IsFunctionField (PadicAlgCl p) M]
    [IsAlgClosure M Ω] [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    [TotallyDisconnectedSpace D] [MulSemiringAction D F] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [TotallyDisconnectedSpace E] {z : J → D} {π : Gal(Ω/M) →* D} {O : J → Place (PadicAlgCl p) Ω}
    (incl : D →* E) (proj : E →* Gal(PadicAlgCl p/ℚ_[p])) (lift : E →* F ≃+* F), IsCover p F z π O →
    IsPuncturedGroup p z → IsClosedEmbedding incl → Continuous proj →
    IsOpen (proj.range : Set Gal(PadicAlgCl p/ℚ_[p])) → proj.ker = incl.range → (∀ x y, lift (incl x) y = x • y) →
    (∀ e c, lift e (algebraMap _ F c) = algebraMap _ F (proj e c)) → (∀ y, ∀ᶠ e in 𝓝 1, lift e y = y) →
    (∀ e j a, algebraMap M Ω a ∈ (O j).ring ↔ algebraMap F Ω (lift e (algebraMap M F a)) ∈ (O j).ring) →
    ∃ (C : PuncturedCurve p z) (f : C.E →* E), Continuous f ∧ (∀ x, f (C.incl x) = incl x) ∧ ∀ e, proj (f e) = C.proj e

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Graph

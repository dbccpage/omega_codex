import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.TotallyRamified
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.GaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.ResidueField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Main

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (P : gaussFieldModel p d) (K : IntermediateField (completedMaxUnramified p) ℂ_[p])
  [FiniteDimensional (completedMaxUnramified p) K]

def imageField : Subfield P.Cl.F.Cp := K.toSubfield.map P.PadicComplexEmbeddingPart.io

def imageFieldFixer : Subgroup P.Cl.F.G :=
  (inertiaFixingSubgroup K).comap P.PadicComplexEmbeddingPart.res

theorem mem_fixingPreimageSubgroup_iff (σ : P.Cl.F.G) : σ ∈ imageFieldFixer P K ↔ ∀ x ∈ K, P.PadicComplexEmbeddingPart.res σ • x = x :=
  mem_fixH K _

theorem io_mem_imageField (x : ℂ_[p]) (hx : x ∈ K) : P.PadicComplexEmbeddingPart.io x ∈ imageField P K :=
  Subfield.mem_map.2 ⟨x, hx, rfl⟩

theorem K2_le_C : imageField P K ≤ embeddedPadicComplex P := by
  rintro x ⟨y, -, rfl⟩
  exact ⟨y, rfl⟩

theorem K_le_K2 : embeddedBaseField P ≤ imageField P K := by
  rintro x ⟨y, hy, rfl⟩
  exact io_mem_imageField P K y (mem_intermediateField_of_mem_completedMaxUnramified K hy)

theorem mem_fieldRange_of_isAlgebraic_imageField (y : P.Cl.F.Cp) (hy : IsAlgebraic (imageField P K) y) : y ∈ P.PadicComplexEmbeddingPart.io.fieldRange :=
  embeddedPadicComplex_alg P (isAlgebraic_subfield_mono (K2_le_C P K) hy)

theorem K2_closed : IsClosed (imageField P K : Set P.Cl.F.Cp) := by
  rw [imageField, Subfield.coe_map]
  exact (isometry_gaussPoint_io P).isClosedEmbedding.isClosedMap _ (isClosed_finite_intermediateField₂ K)

theorem K2_disc : ∃ π ∈ imageField P K, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧
    ∀ x ∈ imageField P K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  obtain ⟨π, hπ, h0, h1, h2⟩ := finiteExt_discretely_valued K
  refine ⟨P.PadicComplexEmbeddingPart.io π, io_mem_imageField P K π hπ, by rwa [P.PadicComplexEmbeddingPart.io_norm], by rwa [P.PadicComplexEmbeddingPart.io_norm], ?_⟩
  rintro x ⟨k, hk, rfl⟩ hx
  obtain ⟨n, hn⟩ := h2 k hk (fun h => hx (by simp [h]))
  exact ⟨n, by rw [P.PadicComplexEmbeddingPart.io_norm, P.PadicComplexEmbeddingPart.io_norm, hn]⟩

theorem smul_eq_of_mem_imageField (σ : P.Cl.F.G) (hσ : σ ∈ imageFieldFixer P K) (x : P.Cl.F.Cp)
    (hx : x ∈ imageField P K) : σ • x = x := by
  obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
  rw [P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant, (mem_fixingPreimageSubgroup_iff P K σ).1 hσ y hy]

def imageFieldEquiv : K ≃+* imageField P K :=
  RingEquiv.ofBijective
    ((P.PadicComplexEmbeddingPart.io.comp (algebraMap K ℂ_[p])).codRestrict (imageField P K)
      (fun k => io_mem_imageField P K k k.2))
    ⟨fun a b h => Subtype.ext (injective_gaussPoint_io P (congrArg Subtype.val h)),
     fun ⟨_, k, hk, rfl⟩ => ⟨⟨k, hk⟩, rfl⟩⟩

theorem imageFieldEquiv_apply (k : K) : (imageFieldEquiv P K k : P.Cl.F.Cp) = P.PadicComplexEmbeddingPart.io k := rfl

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

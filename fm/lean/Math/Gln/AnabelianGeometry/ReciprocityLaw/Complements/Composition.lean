import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Extension
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.SurfaceType
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open CategoryTheory AlgebraicGeometry NumberField Schemes

def CommonType : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (X : Extension K) (M : X.Model K) (C : SmoothCurve K)
    (P : C.Completion), GenericPoint C.X M.C → ∃ g n, X.HasType g n ∧ P.HasType g n

def NonzeroLayer : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime], X.IsHyperbolic →
    ∃ (Y : X.Level) (V : Y.Layer ℓ), V.N ≠ 0

variable {K : Type} [Field K] [NumberField K]

theorem exists_embedding (v : Place K) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (ι : AlgebraicClosure K →+* ℂ_[ℓ]),
      ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ ‖ι (algebraMap K _ (x : K))‖ < 1 := by
  obtain ⟨ℓ, hℓ, j, hj⟩ := Weights.Embedding.exists_of_place v
  obtain ⟨ι, hι⟩ := Weights.Embedding.exists_extension j
  refine ⟨ℓ, hℓ, (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι, fun x => ?_⟩
  have h (y : PadicAlgCl ℓ) : ‖algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] y‖ = ‖y‖ := PadicComplex.norm_extends ℓ y
  rw [RingHom.comp_apply, hι, h]
  exact Weights.Embedding.mem_iff_norm_lt_one hj x

theorem hasType_iff (type : CommonType) {X : Extension K} {C : SmoothCurve K}
    (I : X.Identification C) (P : C.Completion) (g n : ℕ) : X.HasType g n ↔ P.HasType g n := by
  obtain ⟨M, ⟨G⟩⟩ := exists_model I
  obtain ⟨g', n', hX, hP⟩ := type K X M C P G
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := h.unique hX
    exact hP
  · rwa [Nat.cast_injective (h.1.symm.trans hP.1), Nat.cast_injective (h.2.symm.trans hP.2)]

theorem lawComplements_of (curves : ∀ (k : Type) [Field k] [CharZero k], CurvesOver k)
    (type : CommonType) (unique : ModelUnique) (cover : CoverExists) (model : ModelOfCover)
    (jacobian : JacobianOfCurve) (homology : HomologyIsTate) (nonzero : NonzeroLayer)
    (tate : ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
      (A : AbelianCuspForms.AbelianVariety K), Nonempty (AbelianCuspForms.Tate ℓ A)) :
    LawComplements := fun K _ _ =>
  { isCurve_iff := isCurve_iff
    completion C := by
      obtain ⟨D, ⟨G⟩⟩ := fieldOfCurve K C.X C.isSmoothCurve
      obtain ⟨ξ⟩ := (comparisonExists K C.X D G C.isSmoothCurve).1
      obtain ⟨X, I, -⟩ := exists_identification C ξ
      obtain ⟨M, ⟨G⟩⟩ := exists_model I
      obtain ⟨P⟩ := (curves K).completion C
      obtain ⟨g, n, -, h⟩ := type K X M C P G
      exact ⟨⟨ξ⟩, P, g, n, h⟩
    extension := exists_identification
    type _ _ P g n I := hasType_iff type I P g n
    hyperbolic X C P g n I h := by
      rw [← hasType_iff type I] at h
      refine ⟨fun hX => ?_, fun hg => ⟨⟨g, n, hg, h⟩, conj_mem_cuspidal I⟩⟩
      obtain ⟨g', n', hg, h'⟩ := hX.type
      obtain ⟨rfl, rfl⟩ := h.unique h'
      exact hg
    unique X C C' hX I I' := by
      obtain ⟨M, ⟨G⟩⟩ := exists_model I
      obtain ⟨M', ⟨G'⟩⟩ := exists_model I'
      obtain ⟨e, he⟩ := unique K X hX M M'
      exact (curves K).iso C C' _ _ e G G' he
    cover := cover K
    jacobian C h := (jacobian K C h).imp fun J hJ => ⟨hJ, fun ℓ _ => tate K ℓ J⟩
    layerExists _ Y ℓ _ hX := hX.nonempty_layer Y ℓ
    layer X C I Y D P J hD hJ ℓ _ V T := by
      obtain ⟨M, ⟨G⟩⟩ := model K X C I Y D hD
      obtain ⟨G', -⟩ := (curves Y.L).generic D P M.C G
      have h := Reduction.isHomology_of_model V M
      exact homology Y.L P.curve M.C.complete J M.θ ℓ _ V.ρ T G' hJ M.θ_algebraMap h
    embedding := exists_embedding
    weights X v hX := by
      obtain ⟨ℓ, hℓ, ι, hι⟩ := exists_embedding v
      obtain ⟨Y, V, hV⟩ := nonzero K X ℓ hX
      refine ⟨ℓ, hℓ, Y, V, ι.comp Y.τ.toRingHom, fun x hx => ?_, hV⟩
      exact (congrArg (‖ι ·‖) (Y.τ.commutes _)).trans_lt ((hι x).1 hx) }

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements

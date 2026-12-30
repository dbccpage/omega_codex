import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CompositumGaloisClosure

open NumberField IntermediateField

noncomputable section

namespace GeneralLinearForms.Proofs₂.Closure₂

section gen
variable (L E : Type) [Field L] [NumberField L] [Field E] [NumberField E]

abbrev BaseAlgebraicClosure := AlgebraicClosure L

instance : Algebra.IsAlgebraic ℚ (BaseAlgebraicClosure L) := Algebra.IsAlgebraic.trans ℚ L (BaseAlgebraicClosure L)
instance : IsAlgClosure ℚ (BaseAlgebraicClosure L) := ⟨inferInstance, inferInstance⟩

def MM : IntermediateField ℚ (BaseAlgebraicClosure L) :=
  (IsScalarTower.toAlgHom ℚ L (BaseAlgebraicClosure L)).fieldRange ⊔ normalClosure ℚ E (BaseAlgebraicClosure L)

variable {L E}

theorem algebraMap_mem_compositum (x : L) : algebraMap L (BaseAlgebraicClosure L) x ∈ MM L E :=
  (le_sup_left : _ ≤ MM L E) ⟨x, rfl⟩

theorem algHom_apply_mem_compositum (j : E →ₐ[ℚ] BaseAlgebraicClosure L) (x : E) : j x ∈ MM L E :=
  (le_sup_right : _ ≤ MM L E) (j.fieldRange_le_normalClosure ⟨x, rfl⟩)

theorem ext2 {N : Type} [Field N] [Algebra ℚ N] (a b : MM L E →ₐ[ℚ] N)
    (hL : ∀ x : L, a ⟨_, algebraMap_mem_compositum x⟩ = b ⟨_, algebraMap_mem_compositum x⟩)
    (hE : ∀ (j : E →ₐ[ℚ] BaseAlgebraicClosure L) x, a ⟨_, algHom_apply_mem_compositum j x⟩ = b ⟨_, algHom_apply_mem_compositum j x⟩) : a = b := by
  let T : IntermediateField ℚ (MM L E) :=
    { AlgHom.equalizer a b with
      inv_mem' := fun x hx => by
        change a x⁻¹ = b x⁻¹
        rw [map_inv₀, map_inv₀, show a x = b x from hx] }
  have key : MM L E ≤ T.map (MM L E).val := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨⟨_, algebraMap_mem_compositum x⟩, hL x, rfl⟩
    · rw [normalClosure_def]
      refine iSup_le fun j => ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨_, algHom_apply_mem_compositum j x⟩, hE j x, rfl⟩
  ext y
  obtain ⟨z, hz, hzy⟩ := key y.2
  have : z = y := Subtype.ext hzy
  exact this ▸ hz

instance [IsGalois ℚ L] : Normal ℚ (MM L E) := by
  have h1 : Normal ℚ (IsScalarTower.toAlgHom ℚ L (BaseAlgebraicClosure L)).fieldRange :=
    Normal.of_algEquiv (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ L (BaseAlgebraicClosure L)))
  have : Normal ℚ (BaseAlgebraicClosure L) := IsAlgClosure.normal ℚ (BaseAlgebraicClosure L)
  have h2 : Normal ℚ (normalClosure ℚ E (BaseAlgebraicClosure L)) := normalClosure.normal ℚ E (BaseAlgebraicClosure L)
  exact @IntermediateField.normal_sup ℚ (BaseAlgebraicClosure L) _ _ _ _ _ h1 h2

instance : FiniteDimensional ℚ (MM L E) := by
  have : FiniteDimensional ℚ (IsScalarTower.toAlgHom ℚ L (BaseAlgebraicClosure L)).fieldRange :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ L (BaseAlgebraicClosure L))).toLinearEquiv.finiteDimensional
  unfold MM; infer_instance

instance : NumberField (MM L E) := ⟨⟩

def iL : L →+* MM L E := (algebraMap L (BaseAlgebraicClosure L)).codRestrict (MM L E).toSubfield algebraMap_mem_compositum

def iE (j : E →ₐ[ℚ] BaseAlgebraicClosure L) : E →+* MM L E := (j : E →+* BaseAlgebraicClosure L).codRestrict (MM L E).toSubfield (algHom_apply_mem_compositum j)

theorem isTotallyReal_compositum (hL : IsTotallyReal L) (hE : IsTotallyReal E) : IsTotallyReal (MM L E) := by
  refine ⟨fun v => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  set φ := v.embedding
  have h := ext2 (ComplexEmbedding.conjugate φ).toRatAlgHom φ.toRatAlgHom
    (fun x => ?_) (fun j x => ?_)
  · ext y; exact DFunLike.congr_fun h y
  · have := hL.isReal (InfinitePlace.mk (φ.comp iL))
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at this
    exact DFunLike.congr_fun this x
  · have := hE.isReal (InfinitePlace.mk (φ.comp (iE j)))
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at this
    exact DFunLike.congr_fun this x

end gen

theorem main : GeneralLinearForms.EisensteinSums.CompositumGaloisClosureExists := by
  intro k L E _ _ _ _ _ _ _ _ _
  let : Algebra k (BaseAlgebraicClosure L) := ((algebraMap L (BaseAlgebraicClosure L)).comp (algebraMap k L)).toAlgebra
  have : Algebra.IsAlgebraic k E := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let j0 : E →ₐ[k] BaseAlgebraicClosure L := IsAlgClosed.lift
  let j0' : E →ₐ[ℚ] BaseAlgebraicClosure L := (j0 : E →+* BaseAlgebraicClosure L).toRatAlgHom
  let aL : Algebra L (MM L E) := iL.toAlgebra
  refine ⟨MM L E, inferInstance, inferInstance, aL, (iE j0').toAlgebra, ⟨⟩, ?_, ?_, isTotallyReal_compositum⟩
  · ext x
    exact j0.commutes x
  · intro g hg
    have h := ext2 ((g : MM L E →+* MM L E).toRatAlgHom) (AlgHom.id ℚ _)
      (fun x => g.commutes x) (fun j x => hg (iE j) x)
    ext y
    exact congrArg Subtype.val (DFunLike.congr_fun h y)

end GeneralLinearForms.Proofs₂.Closure₂

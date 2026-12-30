import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.LocalFields.FixedFieldStatements

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Gam Geo)
open AbsoluteGrothendieck.L0 (Qb IsLine1)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ Fre IsMarkedExtension₂ chi InL Can CanI IsEmbeddingOverBase Out Iso IsMarkedExtensionIso IsMarkedMap)
open AbsoluteGrothendieck.ThricePuncturedLine (G1E IsProLTripodExtension ThricePuncturedLineConclusion CjP)
variable (l : ℕ) [Fact l.Prime]
variable {l}
theorem exists_lift_of_fixes_base {k : Type} [Field k] (ι : Kb k →+* Qb l) (τ : padicAbsGaloisGroup l)
    (h : ∀ c : k, τ (ι (algebraMap k (Kb k) c)) = ι (algebraMap k (Kb k) c)) : ∃ σ : AbsGaloisGroup₂ k, ∀ z, ι (σ z) = τ (ι z) := by
  letI : Algebra (Kb k) (Qb l) := ι.toAlgebra
  letI : Algebra k (Qb l) := (ι.comp (algebraMap k (Kb k))).toAlgebra
  haveI : IsScalarTower k (Kb k) (Qb l) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let t : Qb l ≃ₐ[k] Qb l := { τ.toRingEquiv with commutes' := h }
  exact ⟨t.restrictNormal (Kb k), fun z => t.restrictNormal_commutes (Kb k) z⟩

theorem mem_Dk_iff {k : Type} [Field k] (ι : Kb k →+* Qb l) (Γ : Subgroup (padicAbsGaloisGroup l)) (σ : AbsGaloisGroup₂ k) :
    σ ∈ Dk l ι Γ ↔ ∃ τ ∈ Γ, ∀ z, ι (σ z) = τ (ι z) :=
  ⟨fun ⟨g, ⟨a, b⟩, c⟩ => ⟨g.2, b, fun z => by rw [← c]; exact a z⟩, fun ⟨τ, a, b⟩ => ⟨(σ, τ), ⟨b, a⟩, rfl⟩⟩

variable (l) in
theorem local_field_fixed_field : ExistsLocalFixedField l := by
  intro k _ _ ι U hU
  let Γ : Subgroup (padicAbsGaloisGroup l) := ((Gam (MonoidHom.id (AbsGaloisGroup₂ k)) l ι) ⊓ U.comap (MonoidHom.fst _ _)).map (MonoidHom.snd _ _)
  have mem : ∀ τ, τ ∈ Γ ↔ ∃ σ ∈ U, ∀ z, ι (σ z) = τ (ι z) := fun τ =>
    ⟨fun ⟨g, ⟨a, b⟩, c⟩ => ⟨g.1, b, fun z => by rw [← c]; exact a z⟩, fun ⟨σ, a, b⟩ => ⟨(σ, τ), ⟨b, a⟩, rfl⟩⟩
  obtain ⟨F, hF, hFU⟩ := (krullTopology_mem_nhds_one_iff k (Kb k) _).1 (hU.mem_nhds U.one_mem)
  haveI : FiniteDimensional ℚ F := Module.Finite.trans k F
  let b := Module.finBasis ℚ F
  have op : IsOpen (Γ : Set (padicAbsGaloisGroup l)) := by
    refine Subgroup.isOpen_mono (H₁ := ⨅ i, MulAction.stabilizer (padicAbsGaloisGroup l) (ι (b i : Kb k))) (fun τ hτ => ?_) ?_
    · have h1 : ∀ z : F, τ (ι z) = ι z := fun z => by
        have e : ((τ.toRingEquiv.toRingHom.comp (ι.comp (algebraMap F (Kb k)))).toRatAlgHom.toLinearMap : F →ₗ[ℚ] Qb l) =
            (ι.comp (algebraMap F (Kb k))).toRatAlgHom.toLinearMap := b.ext fun i => Subgroup.mem_iInf.1 hτ i
        exact DFunLike.congr_fun e z
      obtain ⟨σ, hσ⟩ := exists_lift_of_fixes_base ι τ fun c => h1 (algebraMap k F c)
      exact (mem τ).2 ⟨σ, hFU ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz =>
        ι.injective ((hσ z).trans (h1 ⟨z, hz⟩))), hσ⟩
    · rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  let K := IntermediateField.fixedField Γ
  have fx : K.fixingSubgroup = Γ := InfiniteGalois.fixingSubgroup_fixedField ⟨Γ, Γ.isClosed_of_isOpen op⟩
  have hk : ∀ c : k, ι (algebraMap k (Kb k) c) ∈ K := fun c => (IntermediateField.mem_fixedField_iff _ _).2 fun τ hτ => by
    obtain ⟨σ, -, h⟩ := (mem τ).1 hτ
    rw [← h, σ.commutes]
  letI : Algebra k K := ((ι.comp (algebraMap k (Kb k))).codRestrict K hk).toAlgebra
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Γ, op, fun τ => ?_,
    fun c => rfl, fun τ => (mem τ).1, Subgroup.ext fun σ => ?_⟩
  · rw [← fx, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h c => h c c.2, fun h c hc => h ⟨c, hc⟩⟩
  · rw [Subgroup.mem_inf, mem_Dk_iff, mem_Dk_iff]
    refine ⟨fun ⟨τ, a, h⟩ => ⟨⟨τ, trivial, h⟩, ?_⟩, fun ⟨⟨τ, _, h⟩, a⟩ => ⟨τ, (mem τ).2 ⟨σ, a, h⟩, h⟩⟩
    obtain ⟨σ', a', h'⟩ := (mem τ).1 a
    rwa [show σ = σ' from AlgEquiv.ext fun z => ι.injective ((h z).trans (h' z).symm)]
end ProPGrothendieck.MeasureValuedCocycles

import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.Uniqueness
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Hermite
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
namespace ArtinAllFieldsLemmas.KatzArtinCharacters
open ArtinSoluble ArtinSoluble.Z

variable {K K₁ : IntermediateField ℚ Qb} [NumberField K] [NumberField K₁]

omit [NumberField K] in
theorem finiteIndex : (K₁.fixingSubgroup.subgroupOf K.fixingSubgroup).FiniteIndex := by
  have : Finite (GQ ⧸ K₁.fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen K₁)
  have : K₁.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  infer_instance

omit [NumberField K] [NumberField K₁] in
theorem isAbelian (h : K ≤ K₁)
    (hc : ∀ a ∈ K.fixingSubgroup, ∀ b ∈ K.fixingSubgroup, a * b * a⁻¹ * b⁻¹ ∈ K₁.fixingSubgroup) :
    letI : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsAbelianGalois K K₁ := by
  let _a : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K K₁ Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsGalois K Qb := IsGalois.tower_top_of_isGalois ℚ K Qb
  let L : IntermediateField K Qb := IntermediateField.extendScalars h
  have hn : Normal K L := IntermediateField.normal_iff_forall_map_le'.2 fun σ y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    let g : GQ := σ.restrictScalars ℚ
    have hg : g ∈ K.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2
      fun z hz => σ.commutes ⟨z, hz⟩
    have : g x ∈ IntermediateField.fixedField K₁.fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro t ht
      have htK : t ∈ K.fixingSubgroup := IntermediateField.fixingSubgroup_le h ht
      have h2 := mul_mem (hc g⁻¹ (inv_mem hg) t htK) ht
      rw [show g⁻¹ * t * g⁻¹⁻¹ * t⁻¹ * t = g⁻¹ * t * g by group] at h2
      have := congrArg g ((IntermediateField.mem_fixingSubgroup_iff _ _).1 h2 x hx)
      rw [← AlgEquiv.mul_apply, show g * (g⁻¹ * t * g) = t * g by group, AlgEquiv.mul_apply] at this
      exact this
    rw [InfiniteGalois.fixedField_fixingSubgroup] at this
    exact this
  have hK₁ : Normal K K₁ := Normal.of_algEquiv (E := L) (E' := K₁)
    (AlgEquiv.ofRingEquiv (f := RingEquiv.refl _) fun _ => rfl)
  refine { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
           to_normal := hK₁
           is_comm := ⟨fun a b => AlgEquiv.ext fun x => Subtype.ext ?_⟩ }
  let A : GQ := (a.liftNormal Qb).restrictScalars ℚ
  let B : GQ := (b.liftNormal Qb).restrictScalars ℚ
  have hA : A ∈ K.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2
    fun z hz => (a.liftNormal Qb).commutes ⟨z, hz⟩
  have hB : B ∈ K.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2
    fun z hz => (b.liftNormal Qb).commutes ⟨z, hz⟩
  have ea : ∀ y : K₁, A (y : Qb) = ((a y : K₁) : Qb) := fun y => a.liftNormal_commutes Qb y
  have eb : ∀ y : K₁, B (y : Qb) = ((b y : K₁) : Qb) := fun y => b.liftNormal_commutes Qb y
  have h2 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hc A hA B hB) (b (a x) : Qb) (b (a x)).2
  have e : A * B = A * B * A⁻¹ * B⁻¹ * (B * A) := by group
  have e2 : A (B (x : Qb)) = (A * B * A⁻¹ * B⁻¹) (B (A (x : Qb))) := by
    rw [← AlgEquiv.mul_apply A B, ← AlgEquiv.mul_apply B A, ← AlgEquiv.mul_apply (A * B * A⁻¹ * B⁻¹), ← e]
  rw [ea, eb, eb, ea] at e2
  exact e2.trans h2

theorem unram (h : K ≤ K₁) (S : Set QPlace)
    (hi : ∀ v ∉ S, ∀ g ∈ K.fixingSubgroup, g ∈ v.I → g ∈ K₁.fixingSubgroup) :
    letI : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ArtinAllFieldsProofs.Z.Unram K K₁ (ArtinAllFieldsProofs.Z.G.levelOf K S) := by
  let _a : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K K₁ Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 K) (𝓞 K₁) AlgebraicIntegers₃ :=
    IsScalarTower.of_algebraMap_eq fun _ => RingOfIntegers.ext rfl
  intro Q hQ
  have := Q.isMaximal
  obtain ⟨P, hP, e⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral Q.asIdeal (S := AlgebraicIntegers₃)
  have hv : (⟨P, hP⟩ : QPlace) ∉ S := fun hm => hQ ⟨ArtinSoluble.C.Zeta.pl K ⟨P, hP⟩, ⟨⟨P, hP⟩, hm, rfl⟩, by
    show Q.asIdeal.under (𝓞 K) = P.under (𝓞 K)
    rw [e.over, Ideal.under_under]⟩
  rw [e.over]
  refine (FrobeniusInertiaGalois₂.dict K K₁ P).1.2 fun g hg => ?_
  intro x
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1
    (hi _ hv g ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => hg.2 ⟨z, hz⟩) hg.1) x x.2

end ArtinAllFieldsLemmas.KatzArtinCharacters

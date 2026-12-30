import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.e_l1c
open ArtinGalois.BaseChangeIntermediate

def decSwap {F K₁ K₂ : Type} [Field F] [Field K₁] [Field K₂] [Algebra F K₁] [Algebra F K₂] (d : Dec F K₁ K₂) :
    Dec F K₂ K₁ where
  r := d.r
  M := d.M
  nf := d.nf
  a₁ := d.a₂
  a₂ := d.a₁
  comm := fun i x => (d.comm i x).symm
  univ := fun N _ σ₁ σ₂ h => by
    obtain ⟨p, hp, hu⟩ := d.univ N σ₂ σ₁ h.symm
    exact ⟨p, ⟨hp.2, hp.1⟩, fun q hq => hu q ⟨hq.2, hq.1⟩⟩

theorem dec_finrank₂ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (d : Dec F K K) (i : Fin d.r) : @Module.finrank K (d.M i) _ _ (@Algebra.toModule _ _ _ _ (d.a₂ i)) = 1 := by
  letI : NumberField (d.M i) := d.nf i
  letI iA : Algebra K (d.M i) := d.a₂ i
  letI : Algebra F (d.M i) := ((algebraMap K (d.M i)).comp (algebraMap F K)).toAlgebra
  haveI : IsScalarTower F K (d.M i) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f₂ : K →ₐ[F] (d.M i) := IsScalarTower.toAlgHom F K (d.M i)
  let f₁ : K →ₐ[F] (d.M i) :=
    { toRingHom := @algebraMap K (d.M i) _ _ (d.a₁ i), commutes' := fun z => d.comm i z }
  have key : ∀ z : K, ∃ y : K, f₁ z = f₂ y := by
    haveI : Normal F f₂.fieldRange := Normal.of_algEquiv f₂.equivFieldRange
    have h := AlgHom.fieldRange_of_normal (f₁.comp f₂.equivFieldRange.symm.toAlgHom)
    intro z
    have hz : f₁ z ∈ (f₁.comp f₂.equivFieldRange.symm.toAlgHom).fieldRange :=
      AlgHom.mem_fieldRange.2 ⟨f₂.equivFieldRange z, by simp⟩
    rw [h] at hz
    obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 hz
    exact ⟨y, hy.symm⟩
  haveI : IsScalarTower ℚ K (d.M i) := IsScalarTower.of_algebraMap_eq (fun q => by simp)
  haveI : FiniteDimensional K (d.M i) := Module.Finite.of_restrictScalars_finite ℚ K (d.M i)
  by_contra hne
  have hpos : 0 < Module.finrank K (d.M i) := Module.finrank_pos
  have h2 : 1 < Module.finrank K (d.M i) := by omega
  have hcard := AlgHom.card K (d.M i) (AlgebraicClosure (d.M i))
  obtain ⟨φ₁, φ₂, hφ⟩ : ∃ φ₁ φ₂ : (d.M i) →ₐ[K] AlgebraicClosure (d.M i), φ₁ ≠ φ₂ := by
    rw [← Fintype.one_lt_card_iff, hcard]; exact h2
  have hcomp : (φ₁.toRingHom.comp (@algebraMap K (d.M i) _ _ (d.a₁ i))).comp (algebraMap F K) =
      ((algebraMap (d.M i) (AlgebraicClosure (d.M i))).comp (algebraMap K (d.M i))).comp (algebraMap F K) := by
    ext z
    have h1 := d.comm i z
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [h1, φ₁.commutes, IsScalarTower.algebraMap_apply K (d.M i) (AlgebraicClosure (d.M i))]
  obtain ⟨p, -, hu⟩ := d.univ (AlgebraicClosure (d.M i)) (φ₁.toRingHom.comp (@algebraMap K (d.M i) _ _ (d.a₁ i)))
    ((algebraMap (d.M i) (AlgebraicClosure (d.M i))).comp (algebraMap K (d.M i))) hcomp
  have hφa : ∀ φ : (d.M i) →ₐ[K] AlgebraicClosure (d.M i),
      φ.toRingHom.comp (algebraMap K (d.M i)) =
        (algebraMap (d.M i) (AlgebraicClosure (d.M i))).comp (algebraMap K (d.M i)) := by
    intro φ; ext z
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [φ.commutes, IsScalarTower.algebraMap_apply K (d.M i) (AlgebraicClosure (d.M i))]
  have e1 := hu ⟨i, φ₁.toRingHom⟩ ⟨rfl, hφa φ₁⟩
  have e2 := hu ⟨i, φ₂.toRingHom⟩ ⟨?_, hφa φ₂⟩
  · have := e1.trans e2.symm
    rw [Sigma.mk.inj_iff] at this
    apply hφ
    have h3 := eq_of_heq this.2
    ext z
    exact congrArg (fun g : (d.M i) →+* AlgebraicClosure (d.M i) => g z) h3
  · ext z
    obtain ⟨y, hy⟩ := key z
    have hy' : (@algebraMap K (d.M i) _ _ (d.a₁ i)) z = algebraMap K (d.M i) y := hy
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [hy', φ₁.commutes, φ₂.commutes]

theorem dec_finrank₁ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (d : Dec F K K) (i : Fin d.r) : @Module.finrank K (d.M i) _ _ (@Algebra.toModule _ _ _ _ (d.a₁ i)) = 1 :=
  dec_finrank₂ (decSwap d) i
end ArtinGaloisProofs.e_l1c

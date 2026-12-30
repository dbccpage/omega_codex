import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.CochainOperator
set_option autoImplicit false
open NumberField CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.PairwiseShapiroOperator
def PairCc : Prop := ∃ e : ℕ → ℕ → ℤˣ, ∀ (Γ Γ' V V' R M M' : Type) [Group Γ] [Group Γ'] [MulAction Γ V] [MulAction Γ' V']
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (D : ArtinGalois.RelativeCocycleSlantOperator.Dat Γ Γ' V V' R M M'),
  ∃ Φ : groupCohomology.inhomogeneousCochains (Rep.of D.ρ') ⟶ groupCohomology.inhomogeneousCochains (Rep.of D.ρ),
    ∀ i (f : (Fin i → Γ') → M'), (Φ.f i).hom f = (e D.d i : ℤ) • ArtinGalois.TwoLevelCochainOperator.ofHom (D.Z i (ArtinGalois.TwoLevelCochainOperator.toHom D.ρ' f))
def PairCcJ : Prop := ArtinGalois.RelativeCocycleSlantOperator.OpChain → PairCc
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def ArithmeticSubgroupAt (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K N)) (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K N) : Subgroup (GL (Fin N) K) :=
  (U.map (MulAut.conj a).toMonoidHom).comap (ArtinGalois.Z.iK K N)
def ρa {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K N))
    (ρ : Representation R U M) (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K N) : Representation R (ArithmeticSubgroupAt U a) M :=
  ρ.comp
    { toFun := fun γ => ⟨a⁻¹ * ArtinGalois.Z.iK K N γ.1 * a, by
        obtain ⟨u, hu, e⟩ := γ.2; simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at e
        rw [← e]; simpa [mul_assoc] using hu⟩
      map_one' := by ext1; simp
      map_mul' := fun x y => by ext1; simp [mul_assoc] }
def restrictCochainToComponent {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K N)} {ρ : Representation R U M}
    (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K N) {i : ℕ} (f : (Fin i → GL (Fin N) K) → ArtinGalois.Z.EquivariantFunctions₃ U ρ) : (Fin i → ArithmeticSubgroupAt U a) → M :=
  fun γ => (f fun j => (γ j).1).1 a
def ShapiroLift : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (R M : Type) [CommRing R] [AddCommGroup M]
  [Module R M] (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K N)) (ρ : Representation R U M) (A : Set (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K N)),
  (∀ x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K N, ∃! a, a ∈ A ∧ ∃ (γ : GL (Fin N) K) (u : U), x = ArtinGalois.Z.iK K N γ * a * u) →
  ∃ res : ∀ a ∈ A, ArtinGalois.Z.LevelCochainComplex₄ U ρ ⟶ groupCohomology.inhomogeneousCochains (Rep.of (ρa U ρ a)),
    (∀ a ha i f, ((res a ha).f i).hom f = restrictCochainToComponent a f) ∧
    ∀ (C : CochainComplex (ModuleCat R) ℕ) (Ψ : ∀ a ∈ A, C ⟶ groupCohomology.inhomogeneousCochains (Rep.of (ρa U ρ a))),
      (∃ Φ : C ⟶ ArtinGalois.Z.LevelCochainComplex₄ U ρ, ∀ a ha, Nonempty (Homotopy (Φ ≫ res a ha) (Ψ a ha))) ∧
      ∀ Φ Φ' : C ⟶ ArtinGalois.Z.LevelCochainComplex₄ U ρ, (∀ a ha, Nonempty (Homotopy (Φ ≫ res a ha) (Φ' ≫ res a ha))) → Nonempty (Homotopy Φ Φ')
end ArtinGalois.PairwiseShapiroOperator

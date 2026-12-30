import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.Results.Clauses.AbelianVarieties.Statements.Hypotheses

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac.Local
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MainClauses.AbelianCuspForms Filter Topology

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem specAut_one : specAut (1 : Gal(Ω/K)) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  exact Spec.map_id _

theorem specAut_mul (σ τ : Gal(Ω/K)) : specAut (σ * τ) = specAut σ ≫ specAut τ := by
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  rfl

theorem stabiliser_nhds [Algebra.IsIntegral K Ω] (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] (y : specOver K Ω ⟶ X) :
    ∀ᶠ σ : Gal(Ω/K) in 𝓝 1, specAut σ ≫ y = y := by
  let y₀ : Spec (.of Ω) ⟶ X.left := y.left
  obtain ⟨i, x, hx⟩ := X.left.affineOpenCover.openCover.exists_eq (y₀ (IsLocalRing.closedPoint _))
  let R : CommRingCat := X.left.affineOpenCover.X i
  let j : Spec R ⟶ X.left := X.left.affineOpenCover.f i
  have : IsOpenImmersion j := X.left.affineOpenCover.map_prop i
  have hr : Set.range y₀ ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    exact ⟨x, by rw [Subsingleton.elim t (IsLocalRing.closedPoint _)]; exact hx⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift j y₀ hr)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (j ≫ X.hom)
  have hy : Spec.map φ ≫ j = y₀ := by rw [hφ, IsOpenImmersion.lift_fac]
  have hft : ψ.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hψ]
    infer_instance
  have hc : ψ ≫ φ = CommRingCat.ofHom (algebraMap K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, ← Category.assoc, hy]
    exact Over.w y
  let : Algebra K R := ψ.hom.toAlgebra
  let φ' : R →ₐ[K] Ω := ⟨φ.hom, fun a => congrArg (fun f => f.hom a) hc⟩
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType K R from hft).out
  have hopen : ∀ᶠ σ : Gal(Ω/K) in 𝓝 1, ∀ r ∈ s, σ (φ' r) = φ' r :=
    (eventually_all_finset s).2 fun r _ => (stabilizer_isOpen_of_isIntegral (K := K) (φ' r)).mem_nhds (Subgroup.one_mem _)
  filter_upwards [hopen] with σ hσ
  have he : (σ : Ω →ₐ[K] Ω).comp φ' = φ' := AlgHom.ext_of_adjoin_eq_top hs fun r hr => hσ r hr
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ y₀ = y₀
  rw [← hy, ← Category.assoc, ← Spec.map_comp]
  congr 2
  ext r
  exact DFunLike.congr_fun he r

variable (Ω) (A : AbelianVariety K) (n : ℕ)

def torsionFixingSubgroup₂ : Subgroup Gal(Ω/K) where
  carrier := {σ | ∀ y : specOver K Ω ⟶ A.X, y ^ n = 1 → specAut σ ≫ y = y}
  one_mem' y _ := by rw [specAut_one, Category.id_comp]
  mul_mem' {σ τ} hσ hτ y hy := by rw [specAut_mul, Category.assoc, hτ y hy, hσ y hy]
  inv_mem' {σ} hσ y hy := by
    conv_lhs => rw [← hσ y hy]
    rw [← Category.assoc, ← specAut_mul, inv_mul_cancel, specAut_one, Category.id_comp]

theorem fixer_normal : (torsionFixingSubgroup₂ Ω A n).Normal := ⟨fun σ hσ τ y hy => by
  rw [specAut_mul, specAut_mul, Category.assoc, Category.assoc, hσ (specAut τ⁻¹ ≫ y) (by rw [← MonObj.comp_pow, hy, MonObj.comp_one]),
    ← Category.assoc, ← specAut_mul, mul_inv_cancel, specAut_one, Category.id_comp]⟩

theorem isBaseChange_id : IsBaseChange (algebraMap K K) A.X A.X (𝟙 _) := by
  have e : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _ := Spec.map_id _
  refine ⟨by rw [e]; exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩, fun T x y x' y' hx hy => ?_⟩
  let u : Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K K))) ⟶ T := Over.homMk (𝟙 T.left) (by
    change 𝟙 _ ≫ T.hom = T.hom ≫ _
    rw [e]; exact (Category.id_comp _).trans (Category.comp_id _).symm)
  have h (z : T ⟶ A.X) : (u ≫ z).left = z.left ≫ 𝟙 _ := (Category.id_comp _).trans (Category.comp_id _).symm
  rw [← h] at hx hy ⊢
  rw [Over.OverMorphism.ext hx, Over.OverMorphism.ext hy, MonObj.comp_mul]

end SectionsAndComplements.Jac.Local

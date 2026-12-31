import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.CochainsMatrixModel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.CochainMatrixModelNaturality
open IntegralDuality IntegralDuality.IntegralCochainIdentification ArtinGalois.Fam ArtinGaloisProofs.HomComplexMatrixModel ArtinGaloisProofs.NaturalModelCochainIso ArtinGaloisProofs.MatrixComplexDirectSum

local instance (priority := high) repModZ6 {Γ : Type} [Group Γ] (P : Rep.{0} ℤ Γ) : Module ℤ P.V := P.hV2

section rel
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)} {A N R M : Type} [CommRing A] [IsLocalRing A] [AddCommGroup N]
  [Module A N] [CommRing R] [AddCommGroup M] [Module R M] {σ : Representation A U N} {ρ : Representation R U M}
  (β : N →+ M) (hβ : ∀ u x, β (σ u x) = ρ u (β x)) {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D) {dd : ℕ}
  (Fr : ∀ i, FiniteFreeGroupRingResolution (arithmeticStabiliser D U (g i)) PUnit) (nn : Fin r → ℕ)
  (hex : ∀ i, ∃ Y : Matrix (Fin ((Fr i).m (nn i))) (Fin ((Fr i).m (nn i + 1))) (MonoidAlgebra ℤ (arithmeticStabiliser D U (g i))),
    (Fr i).d (nn i) * Y * (Fr i).d (nn i) = (Fr i).d (nn i))
  (ρA : ∀ i, arithmeticStabiliser D U (g i) →* Matrix (Fin dd) (Fin dd) A) (φ : A →+* R)
  (eA : N ≃ₗ[A] (Fin dd → A)) (heA : ∀ i γ x, eA (stabRep D U σ (g i) γ x) = matRep (ρA i) (RingHom.id A) γ (eA x))
  (eR : M ≃ₗ[R] (Fin dd → R)) (heR : ∀ i γ x, eR (stabRep D U ρ (g i) γ x) = matRep (ρA i) φ γ (eR x))
  (hb : ∀ x, eR (β x) = fun k => φ (eA x k))

include hβ hb

theorem isCoeffMapRelated_stabilizer_homotopyEquiv (i : Fin r) (q : ℕ) :
    (∀ f' f, IsCoeffMapRelated β (stab_eq β hβ g i) f' f →
      ((heI ρ g Fr nn hex ρA φ eR heR i).hom.f q).hom f' =
        fun k => φ (((heI σ g Fr nn hex ρA (RingHom.id A) eA heA i).hom.f q).hom f k)) ∧
    (∀ v : Fin (partRank g Fr nn hex ρA i q) → A,
      IsCoeffMapRelated β (stab_eq β hβ g i) (((heI ρ g Fr nn hex ρA φ eR heR i).inv.f q).hom fun k => φ (v k))
        (((heI σ g Fr nn hex ρA (RingHom.id A) eA heA i).inv.f q).hom v)) := by
  let E := ProjectiveResolution.homotopyEquiv (resT (Fr i) (nn i) (hex i)) (StabiliserBarResolution (U := U) g i)
  refine ⟨fun f' f h => ?_, fun v => ?_⟩
  · have h1 := (isCoeffMapRelated_homComplexHomotopyEquiv β (stab_eq β hβ g i) E q).1 f' f h
    refine (isCoeffMapRelated_matrixModelIso (Fr i) (nn i) (hex i) (ρA i) φ q).1 _ (postEq eA (heA i) _
      (((homComplexHomotopyEquiv (stabRep D U σ (g i)) E).hom.f q).hom f)) ?_
    change postEq eR (heR i) _ (((homComplexHomotopyEquiv (stabRep D U ρ (g i)) E).hom.f q).hom f') = _
    rw [h1]
    exact hom_ext' fun x => hb _
  · have h1 := (isCoeffMapRelated_matrixModelIso (Fr i) (nn i) (hex i) (ρA i) φ q).2 v
    refine (isCoeffMapRelated_homComplexHomotopyEquiv β (stab_eq β hβ g i) E q).2
      ((postEq eR (heR i) _).symm (((truncatedCochainsIsoMatrixComplex (Fr i) (nn i) (hex i) (ρA i) φ).inv.f q).hom fun k => φ (v k)))
      ((postEq eA (heA i) _).symm (((truncatedCochainsIsoMatrixComplex (Fr i) (nn i) (hex i) (ρA i) (RingHom.id A)).inv.f q).hom v)) ?_
    rw [IsCoeffMapRelated, h1]
    refine hom_ext' fun x => eR.injective ?_
    refine (eR.apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (hb _).symm
    funext k
    exact congrArg φ (congrFun (eA.apply_symm_apply _) k).symm

theorem bC_map_of_related (q : ℕ) (y' : (Fin q → GL (Fin D.N) D.K) → Fu D U ρ) (y : (Fin q → GL (Fin D.N) D.K) → Fu D U σ)
    (h : ∀ s z, (y' s).1 z = β ((y s).1 z)) :
    ((bC ρ g Fr nn hex ρA φ eR heR).f q).hom y' =
      fun k => φ (((bC σ g Fr nn hex ρA (RingHom.id A) eA heA).f q).hom y k) := by
  refine prL_ext fun i => ?_
  have hy := (isCoeffMapRelated_barIso (functionsMapAddHom β hβ) (functionsMapAddHom_equivariant β hβ) q).1 y' y fun s => Subtype.ext (funext (h s))
  have h1 : ((bC ρ g Fr nn hex ρA φ eR heR ≫ prZ φ (dI g Fr nn hex ρA) (matrixModel_differential_mul_self g Fr nn hex ρA) i).f q).hom y' =
      fun k => φ (((bC σ g Fr nn hex ρA (RingHom.id A) eA heA ≫
        prZ (RingHom.id A) (dI g Fr nn hex ρA) (matrixModel_differential_mul_self g Fr nn hex ρA) i).f q).hom y k) := by
    rw [bC_comp_prZ_eq, bC_comp_prZ_eq]
    exact (isCoeffMapRelated_stabilizer_homotopyEquiv β hβ g Fr nn hex ρA φ eA heA eR heR hb i q).1 _ _ (isCoeffMapRelated_evaluation β hβ g i hy)
  exact h1

variable (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
  (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)

theorem aC_rel (q : ℕ) (v : Fin (rkS (partRank g Fr nn hex ρA) q) → A) (s : Fin q → GL (Fin D.N) D.K) (z : FiniteAdelicGL₁₁ D) :
    (((((aC ρ g hcov hdis Fr nn hex ρA φ eR heR).f q).hom fun k => φ (v k)) :
      (Fin q → GL (Fin D.N) D.K) → Fu D U ρ) s).1 z =
      β ((((((aC σ g hcov hdis Fr nn hex ρA (RingHom.id A) eA heA).f q).hom v) :
        (Fin q → GL (Fin D.N) D.K) → Fu D U σ) s).1 z) := by
  have h1 : IsCoeffMapRelated (functionsMapAddHom β hβ) (functionsMapAddHom_equivariant β hβ)
      (((∑ i, prZ φ (dI g Fr nn hex ρA) (matrixModel_differential_mul_self g Fr nn hex ρA) i ≫ (heI ρ g Fr nn hex ρA φ eR heR i).inv ≫
        extendByZeroCochainMap ρ g hcov hdis i).f q).hom fun k => φ (v k))
      (((∑ i, prZ (RingHom.id A) (dI g Fr nn hex ρA) (matrixModel_differential_mul_self g Fr nn hex ρA) i ≫
        (heI σ g Fr nn hex ρA (RingHom.id A) eA heA i).inv ≫ extendByZeroCochainMap σ g hcov hdis i).f q).hom v) := by
    unfold IsCoeffMapRelated
    refine (sum_apply _ q _).trans ?_
    rw [sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Preadditive.sum_comp _ _ _).symm
    exact isCoeffMapRelated_extensionByZero β hβ g hcov hdis i
      ((isCoeffMapRelated_stabilizer_homotopyEquiv β hβ g Fr nn hex ρA φ eA heA eR heR hb i q).2 (prL (R := A) (partRank g Fr nn hex ρA) i q v))
  exact congrArg (fun y : Fu D U ρ => y.1 z) ((isCoeffMapRelated_barIso (functionsMapAddHom β hβ) (functionsMapAddHom_equivariant β hβ) q).2 _ _ h1 s)

end rel
end ArtinGaloisProofs.CochainMatrixModelNaturality

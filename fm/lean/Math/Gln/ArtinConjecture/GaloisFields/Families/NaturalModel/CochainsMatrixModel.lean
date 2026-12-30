import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.StabiliserMaps
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.DirectSum
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.CochainMatrixModelNaturality
open IntegralDuality IntegralDuality.IntegralCochainIdentification ArtinGalois.Fam ArtinGaloisProofs.HomComplexMatrixModel ArtinGaloisProofs.NaturalModelCochainIso ArtinGaloisProofs.MatrixComplexDirectSum

local instance (priority := high) repModZ5 {Γ : Type} [Group Γ] (P : Rep.{0} ℤ Γ) : Module ℤ P.V := P.hV2

section gen
variable {R : Type} [CommRing R]

theorem htpy_sum {K L : CochainComplex (ModuleCat R) ℕ} {r : ℕ} {X : Fin r → CochainComplex (ModuleCat R) ℕ}
    (x : ∀ i, K ⟶ X i) (y : ∀ i, X i ⟶ L) (p : ∀ i, X i ⟶ X i) (hp : ∀ i, Nonempty (Homotopy (p i) (𝟙 (X i)))) :
    Nonempty (Homotopy (∑ i, x i ≫ p i ≫ y i) (∑ i, x i ≫ y i)) := by
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  rw [Functor.map_sum, Functor.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Functor.map_comp, Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ (hp i).some, CategoryTheory.Functor.map_id,
    Category.id_comp, ← Functor.map_comp]

theorem sum_apply {K L : CochainComplex (ModuleCat R) ℕ} {r : ℕ} (X : Fin r → (K ⟶ L)) (q : ℕ) (v : K.X q) :
    ((∑ i, X i).f q).hom v = ∑ i, ((X i).f q).hom v :=
  map_sum (AddMonoidHom.mk' (fun Y : K ⟶ L => (Y.f q).hom v) fun _ _ => rfl) X Finset.univ

end gen

section sums
variable {A R : Type} [CommRing A] [CommRing R] (φ : A →+* R) {r : ℕ} {rk : Fin r → ℕ → ℕ}
  (d : ∀ j i, Matrix (Fin (rk j (i + 1))) (Fin (rk j i)) A) (hd : ∀ j i, d j (i + 1) * d j i = 0)

def inZ (j : Fin r) : BaseChangedMatrixComplex (d j) (hd j) φ ⟶ BaseChangedMatrixComplex (dS d) (dS_mul_dS_eq_zero d hd) φ :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (inL rk j i)) fun i => by
    simp only [BaseChangedMatrixComplex, ArtinGalois.Fam.toCC, CochainComplex.of_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    show (dS d i).map φ *ᵥ inL rk j i v = inL rk j (i + 1) ((d j i).map φ *ᵥ v)
    rw [directSumDifferential_map]
    exact dS_mulVec_inL (fun j i => (d j i).map φ) j i v

def prZ (j : Fin r) : BaseChangedMatrixComplex (dS d) (dS_mul_dS_eq_zero d hd) φ ⟶ BaseChangedMatrixComplex (d j) (hd j) φ :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (prL rk j i)) fun i => by
    simp only [BaseChangedMatrixComplex, ArtinGalois.Fam.toCC, CochainComplex.of_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    show (d j i).map φ *ᵥ prL rk j i v = prL rk j (i + 1) ((dS d i).map φ *ᵥ v)
    rw [directSumDifferential_map]
    exact (prL_dS_mulVec (fun j i => (d j i).map φ) j i v).symm

theorem summand_inclusion_comp_projection (j : Fin r) : inZ φ d hd j ≫ prZ φ d hd j = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  exact (prL_inL j j i v).trans (Pi.single_eq_same (M := fun l => Fin (rk l i) → R) j v)

theorem summand_inclusion_comp_projection_of_ne {j k : Fin r} (h : j ≠ k) : inZ φ d hd j ≫ prZ φ d hd k = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  exact (prL_inL j k i v).trans (Pi.single_eq_of_ne (M := fun l => Fin (rk l i) → R) (Ne.symm h) v)

theorem totalZ : ∑ j, prZ φ d hd j ≫ inZ φ d hd j = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rw [sum_apply]
  refine prL_ext fun k => ?_
  change prL rk k i (∑ j, inL rk j i (prL rk j i x)) = prL rk k i x
  simp only [map_sum, prL_inL]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

end sums

section cmp
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (ρ : Representation R U M) {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D)

abbrev StabiliserBarResolution (i : Fin r) := (Rep.resFunctor (arithmeticStabiliser D U (g i)).subtype).mapProjectiveResolution
  (Rep.barResolution ℤ (GL (Fin D.N) D.K))

abbrev cxB : CochainComplex (ModuleCat R) ℕ := homCochainComplex (EquivariantFunctionsRep D U ρ) (Rep.barComplex ℤ (GL (Fin D.N) D.K))

abbrev cxR (i : Fin r) : CochainComplex (ModuleCat R) ℕ := homCochainComplex (stabRep D U ρ (g i)) (StabiliserBarResolution (U := U) g i).complex

def evC (i : Fin r) : cxB ρ ⟶ cxR ρ g i where
  f q := ModuleCat.ofHom (stabiliserEvaluationMap ρ g i ((Rep.barComplex ℤ (GL (Fin D.N) D.K)).X q))
  comm' := by
    rintro a b (rfl : a + 1 = b)
    exact ModuleCat.hom_ext (LinearMap.ext fun f => hom_ext' fun x => rfl)

variable (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
  (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)

theorem hom_ext_of_evaluation_at_representatives {P : Rep.{0} ℤ (GL (Fin D.N) D.K)} {h h' : P ⟶ intRep₂ (EquivariantFunctionsRep D U ρ)}
    (e : ∀ i, stabiliserEvaluationMap ρ g i P h = stabiliserEvaluationMap ρ g i P h') (hc : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
    (hd : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j) : h = h' := by
  rw [← sum_eta_ev ρ g hc hd h, ← sum_eta_ev ρ g hc hd h']
  exact Finset.sum_congr rfl fun i _ => by rw [e i]

def extendByZeroCochainMap (i : Fin r) : cxR ρ g i ⟶ cxB ρ where
  f q := ModuleCat.ofHom (eta ρ g hcov hdis i ((Rep.barComplex ℤ (GL (Fin D.N) D.K)).X q))
  comm' := by
    rintro a b (rfl : a + 1 = b)
    refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
    refine hom_ext_of_evaluation_at_representatives ρ g (fun j => ?_) hcov hdis
    have n : ∀ h, stabiliserEvaluationMap ρ g j _ (((cxB ρ).d a (a + 1)).hom h) = ((cxR ρ g j).d a (a + 1)).hom (stabiliserEvaluationMap ρ g j _ h) :=
      fun h => hom_ext' fun x => rfl
    refine (n (eta ρ g hcov hdis i _ f)).trans ?_
    by_cases hij : i = j
    · subst hij
      exact (congrArg ((cxR ρ g i).d a (a + 1)).hom (ev_eta ρ g hcov hdis i i f).2).trans
        (ev_eta ρ g hcov hdis i i (((cxR ρ g i).d a (a + 1)).hom f)).2.symm
    · exact ((congrArg ((cxR ρ g j).d a (a + 1)).hom ((ev_eta ρ g hcov hdis i j f).1 hij)).trans (map_zero _)).trans
        ((ev_eta ρ g hcov hdis i j (((cxR ρ g i).d a (a + 1)).hom f)).1 hij).symm

theorem extendByZeroCochainMap_comp_evaluation (i : Fin r) : extendByZeroCochainMap ρ g hcov hdis i ≫ evC ρ g i = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun f => (ev_eta ρ g hcov hdis i i f).2)

theorem extendByZeroCochainMap_comp_evaluation_of_ne {i j : Fin r} (h : i ≠ j) : extendByZeroCochainMap ρ g hcov hdis i ≫ evC ρ g j = 0 :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun f => (ev_eta ρ g hcov hdis i j f).1 h)

theorem totalC : ∑ i, evC ρ g i ≫ extendByZeroCochainMap ρ g hcov hdis i = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun f =>
    (sum_apply _ q f).trans (sum_eta_ev ρ g hcov hdis f))

variable {A : Type} [CommRing A] [IsLocalRing A] {dd : ℕ} (Fr : ∀ i, FiniteFreeGroupRingResolution (arithmeticStabiliser D U (g i)) PUnit) (nn : Fin r → ℕ)
  (hex : ∀ i, ∃ Y : Matrix (Fin ((Fr i).m (nn i))) (Fin ((Fr i).m (nn i + 1))) (MonoidAlgebra ℤ (arithmeticStabiliser D U (g i))),
    (Fr i).d (nn i) * Y * (Fr i).d (nn i) = (Fr i).d (nn i))
  (ρA : ∀ i, arithmeticStabiliser D U (g i) →* Matrix (Fin dd) (Fin dd) A) (φ : A →+* R) (e : M ≃ₗ[R] (Fin dd → R))
  (he : ∀ i γ x, e (stabRep D U ρ (g i) γ x) = matRep (ρA i) φ γ (e x))

abbrev partRank (i : Fin r) : ℕ → ℕ := rk (Fr i) (nn i) (hex i) (ρA i)

abbrev dI (i : Fin r) (q : ℕ) : Matrix (Fin (partRank g Fr nn hex ρA i (q + 1))) (Fin (partRank g Fr nn hex ρA i q)) A :=
  ArtinGaloisProofs.NaturalModelCochainIso.dZ (Fr i) (nn i) (hex i) (ρA i) q

theorem matrixModel_differential_mul_self (i : Fin r) (q : ℕ) : dI g Fr nn hex ρA i (q + 1) * dI g Fr nn hex ρA i q = 0 :=
  ArtinGaloisProofs.NaturalModelCochainIso.modelDifferential_mul_eq_zero (Fr i) (nn i) (hex i) (ρA i) q

abbrev MatrixModelComplex : CochainComplex (ModuleCat R) ℕ := BaseChangedMatrixComplex (dS (dI g Fr nn hex ρA)) (dS_mul_dS_eq_zero _ (matrixModel_differential_mul_self g Fr nn hex ρA)) φ

def heI (i : Fin r) : HomotopyEquiv (cxR ρ g i) (BaseChangedMatrixComplex (dI g Fr nn hex ρA i) (matrixModel_differential_mul_self g Fr nn hex ρA i) φ) :=
  (homComplexHomotopyEquiv (stabRep D U ρ (g i)) (ProjectiveResolution.homotopyEquiv (resT (Fr i) (nn i) (hex i)) (StabiliserBarResolution (U := U) g i))).trans
    ((HomotopyEquiv.ofIso (postIso e (he i) (truncatedComplex (Fr i) (nn i)))).trans
      (HomotopyEquiv.ofIso (truncatedCochainsIsoMatrixComplex (Fr i) (nn i) (hex i) (ρA i) φ)))

def bC : groupCohomology.inhomogeneousCochains (Rep.of (EquivariantFunctionsRep D U ρ)) ⟶ MatrixModelComplex g Fr nn hex ρA φ :=
  (isoBar (EquivariantFunctionsRep D U ρ)).hom ≫
    ∑ i, evC ρ g i ≫ (heI ρ g Fr nn hex ρA φ e he i).hom ≫ inZ φ (dI g Fr nn hex ρA) (matrixModel_differential_mul_self g Fr nn hex ρA) i

def aC : MatrixModelComplex g Fr nn hex ρA φ ⟶ groupCohomology.inhomogeneousCochains (Rep.of (EquivariantFunctionsRep D U ρ)) :=
  (∑ i, prZ φ (dI g Fr nn hex ρA) (matrixModel_differential_mul_self g Fr nn hex ρA) i ≫ (heI ρ g Fr nn hex ρA φ e he i).inv ≫
    extendByZeroCochainMap ρ g hcov hdis i) ≫ (isoBar (EquivariantFunctionsRep D U ρ)).inv

theorem matrixModel_comparison_comp_homotopic_id : Nonempty (Homotopy (aC ρ g hcov hdis Fr nn hex ρA φ e he ≫ bC ρ g Fr nn hex ρA φ e he) (𝟙 _)) := by
  obtain ⟨h⟩ := htpy_sum (prZ φ (dI g Fr nn hex ρA) (matrixModel_differential_mul_self g Fr nn hex ρA))
    (inZ φ (dI g Fr nn hex ρA) (matrixModel_differential_mul_self g Fr nn hex ρA))
    (fun i => (heI ρ g Fr nn hex ρA φ e he i).inv ≫ (heI ρ g Fr nn hex ρA φ e he i).hom)
    (fun i => ⟨(heI ρ g Fr nn hex ρA φ e he i).homotopyInvHomId⟩)
  refine ⟨(Homotopy.ofEq ?_).trans (h.trans (Homotopy.ofEq (totalZ φ _ _)))⟩
  simp only [aC, bC, Category.assoc, Iso.inv_hom_id_assoc, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [← Category.assoc (extendByZeroCochainMap ρ g hcov hdis i), extendByZeroCochainMap_comp_evaluation, Category.id_comp]
  · intro j _ hji
    rw [← Category.assoc (extendByZeroCochainMap ρ g hcov hdis j), extendByZeroCochainMap_comp_evaluation_of_ne ρ g hcov hdis hji]
    simp
  · simp

theorem nonempty_homotopy_bC_comp_aC_id : Nonempty (Homotopy (bC ρ g Fr nn hex ρA φ e he ≫ aC ρ g hcov hdis Fr nn hex ρA φ e he) (𝟙 _)) := by
  obtain ⟨h⟩ := htpy_sum (evC ρ g) (extendByZeroCochainMap ρ g hcov hdis)
    (fun i => (heI ρ g Fr nn hex ρA φ e he i).hom ≫ (heI ρ g Fr nn hex ρA φ e he i).inv)
    (fun i => ⟨(heI ρ g Fr nn hex ρA φ e he i).homotopyHomInvId⟩)
  refine ⟨(Homotopy.ofEq ?_).trans ((((h.trans (Homotopy.ofEq (totalC ρ g hcov hdis))).compLeft
    (isoBar (EquivariantFunctionsRep D U ρ)).hom).compRight (isoBar (EquivariantFunctionsRep D U ρ)).inv).trans
      (Homotopy.ofEq (by rw [Category.comp_id, Iso.hom_inv_id])))⟩
  simp only [aC, bC, Category.assoc, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [← Category.assoc (inZ φ _ _ i), summand_inclusion_comp_projection, Category.id_comp]
  · intro j _ hji
    rw [← Category.assoc (inZ φ _ _ j), summand_inclusion_comp_projection_of_ne φ _ _ hji]
    simp
  · simp

theorem bC_comp_prZ_eq (k : Fin r) : bC ρ g Fr nn hex ρA φ e he ≫ prZ φ (dI g Fr nn hex ρA) (matrixModel_differential_mul_self g Fr nn hex ρA) k =
    (isoBar (EquivariantFunctionsRep D U ρ)).hom ≫ evC ρ g k ≫ (heI ρ g Fr nn hex ρA φ e he k).hom := by
  simp only [bC, Category.assoc, Preadditive.sum_comp]
  congr 1
  rw [Finset.sum_eq_single k]
  · rw [summand_inclusion_comp_projection, Category.comp_id]
  · intro j _ hj
    rw [summand_inclusion_comp_projection_of_ne φ _ _ hj]
    simp
  · simp

end cmp
end ArtinGaloisProofs.CochainMatrixModelNaturality

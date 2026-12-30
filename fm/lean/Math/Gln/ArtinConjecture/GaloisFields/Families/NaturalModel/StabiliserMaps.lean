import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.HomComplexes
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.CochainMatrixModelNaturality
open IntegralDuality IntegralDuality.IntegralCochainIdentification ArtinGalois.Fam ArtinGaloisProofs.HomComplexMatrixModel

local instance (priority := high) repModZ3 {Γ : Type} [Group Γ] (P : Rep.{0} ℤ Γ) : Module ℤ P.V := P.hV2

section shap
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (ρ : Representation R U M) {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D)

abbrev rs (i : Fin r) (P : Rep.{0} ℤ (GL (Fin D.N) D.K)) : Rep.{0} ℤ (arithmeticStabiliser D U (g i)) := Rep.res (arithmeticStabiliser D U (g i)).subtype P

def stabiliserEvaluationMap (i : Fin r) (P : Rep.{0} ℤ (GL (Fin D.N) D.K)) :
    (P ⟶ intRep₂ (EquivariantFunctionsRep D U ρ)) →ₗ[R] (rs g i P ⟶ intRep₂ (stabRep D U ρ (g i))) where
  toFun h := Rep.ofHom ⟨
    { toFun := fun x : P.V => (h.hom x : Fu D U ρ).1 (g i)
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun k x => congrArg (fun z : Fu D U ρ => z.1 (g i)) (h.hom.toLinearMap.map_smul k x) },
    fun s => LinearMap.ext fun x => by
      have e1 : (h.hom (P.ρ (s : GL (Fin D.N) D.K) x) : Fu D U ρ) =
          EquivariantFunctionsRep D U ρ (s : GL (Fin D.N) D.K) (h.hom x : Fu D U ρ) := Rep.hom_comm_apply h _ x
      show (h.hom (P.ρ (s : GL (Fin D.N) D.K) x) : Fu D U ρ).1 (g i) =
        ρ (stabMap D U (g i) s) ((h.hom x : Fu D U ρ).1 (g i))
      rw [e1]
      show (h.hom x : Fu D U ρ).1 ((iK D (s : GL (Fin D.N) D.K))⁻¹ * g i) = _
      have e2 := ArtinGaloisProofs.ShapiroCochainLevel.key D U (g i) s 1
      rw [mul_one, map_one, inv_one, one_mul] at e2
      rw [e2, (h.hom x : Fu D U ρ).2, inv_inv]⟩
  map_add' h h' := hom_ext' fun x => rfl
  map_smul' c h := hom_ext' fun x => rfl

variable (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
  (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)

def psiOf (i : Fin r) {P : Rep.{0} ℤ (GL (Fin D.N) D.K)} (h : rs g i P ⟶ intRep₂ (stabRep D U ρ (g i))) (x : P.V) :
    Representation.coindV (arithmeticStabiliser D U (g i)).subtype (stabRep D U ρ (g i)) :=
  ⟨fun γ => h.hom (P.ρ γ x), fun s γ => by
    show (h.hom (P.ρ ((s : GL (Fin D.N) D.K) * γ) x) : M) = stabRep D U ρ (g i) s (h.hom (P.ρ γ x))
    rw [map_mul]
    exact Rep.hom_comm_apply h s (P.ρ γ x)⟩

theorem psiOf_add (i : Fin r) {P : Rep.{0} ℤ (GL (Fin D.N) D.K)} (h : rs g i P ⟶ intRep₂ (stabRep D U ρ (g i))) (x y : P.V) :
    psiOf ρ g i h (x + y) = psiOf ρ g i h x + psiOf ρ g i h y :=
  Subtype.ext (funext fun γ => (congrArg (fun z => h.hom z) (map_add (P.ρ γ) x y)).trans (map_add h.hom _ _))

def eta (i : Fin r) (P : Rep.{0} ℤ (GL (Fin D.N) D.K)) :
    (rs g i P ⟶ intRep₂ (stabRep D U ρ (g i))) →ₗ[R] (P ⟶ intRep₂ (EquivariantFunctionsRep D U ρ)) where
  toFun h := Rep.ofHom ⟨
    { toFun := fun x : P.V => ArtinGaloisProofs.ShapiroCochainLevel.iotaLin ρ g hcov hdis i (psiOf ρ g i h x)
      map_add' := fun x y => (congrArg _ (psiOf_add ρ g i h x y)).trans (map_add _ _ _)
      map_smul' := fun k x => (congrArg (fun z : P.V => ArtinGaloisProofs.ShapiroCochainLevel.iotaLin ρ g hcov hdis i (psiOf ρ g i h z))
        (int_smul_eq_zsmul P.hV2 k x)).trans
        (map_zsmul (AddMonoidHom.mk' (fun x : P.V => ArtinGaloisProofs.ShapiroCochainLevel.iotaLin ρ g hcov hdis i (psiOf ρ g i h x))
          (fun x y => (congrArg _ (psiOf_add ρ g i h x y)).trans (map_add _ _ _))) k x) },
    fun γ => LinearMap.ext fun x => by
      have e1 : psiOf ρ g i h (P.ρ γ x) =
          Representation.coind (arithmeticStabiliser D U (g i)).subtype (stabRep D U ρ (g i)) γ (psiOf ρ g i h x) :=
        Subtype.ext (funext fun δ => by
          show (h.hom (P.ρ δ (P.ρ γ x)) : M) = h.hom (P.ρ (δ * γ) x)
          rw [map_mul]
          rfl)
      show ArtinGaloisProofs.ShapiroCochainLevel.iotaLin ρ g hcov hdis i (psiOf ρ g i h (P.ρ γ x)) =
        EquivariantFunctionsRep D U ρ γ (ArtinGaloisProofs.ShapiroCochainLevel.iotaLin ρ g hcov hdis i (psiOf ρ g i h x))
      rw [e1]
      exact Rep.hom_comm_apply (ArtinGaloisProofs.ShapiroCochainLevel.iotaMap ρ g hcov hdis i) γ (psiOf ρ g i h x)⟩
  map_add' h h' := hom_ext' fun x =>
    (congrArg _ (show psiOf ρ g i (h + h') x = psiOf ρ g i h x + psiOf ρ g i h' x from rfl)).trans
      (map_add (ArtinGaloisProofs.ShapiroCochainLevel.iotaLin ρ g hcov hdis i) _ _)
  map_smul' c h := hom_ext' fun x =>
    (congrArg _ (show psiOf ρ g i (c • h) x = c • psiOf ρ g i h x from rfl)).trans
      (map_smul (ArtinGaloisProofs.ShapiroCochainLevel.iotaLin ρ g hcov hdis i) _ _)

theorem eta_apply (i : Fin r) {P : Rep.{0} ℤ (GL (Fin D.N) D.K)} (h : rs g i P ⟶ intRep₂ (stabRep D U ρ (g i))) (x : P.V)
    (z : FiniteAdelicGL₁₁ D) : ((eta ρ g hcov hdis i P h).hom x : Fu D U ρ).1 z =
      ArtinGaloisProofs.ShapiroCochainLevel.iotaFun ρ g hcov i (psiOf ρ g i h x) z := rfl

theorem ev_eta (i j : Fin r) {P : Rep.{0} ℤ (GL (Fin D.N) D.K)} (h : rs g i P ⟶ intRep₂ (stabRep D U ρ (g i))) :
    (i ≠ j → stabiliserEvaluationMap ρ g j P (eta ρ g hcov hdis i P h) = 0) ∧ stabiliserEvaluationMap ρ g i P (eta ρ g hcov hdis i P h) = h := by
  have e : ∀ a, ((g a : FiniteAdelicGL₁₁ D)) = iK D 1 * g a * ((1 : U) : FiniteAdelicGL₁₁ D) := fun a => by simp
  refine ⟨fun hij => hom_ext' fun x => ?_, hom_ext' fun x => ?_⟩
  · show ArtinGaloisProofs.ShapiroCochainLevel.iotaFun ρ g hcov i (psiOf ρ g i h x) (g j) = 0
    rw [e j, ArtinGaloisProofs.ShapiroCochainLevel.iota_eval ρ g hcov hdis, if_neg (Ne.symm hij)]
  · show ArtinGaloisProofs.ShapiroCochainLevel.iotaFun ρ g hcov i (psiOf ρ g i h x) (g i) = h.hom x
    refine (congrArg (ArtinGaloisProofs.ShapiroCochainLevel.iotaFun ρ g hcov i (psiOf ρ g i h x)) (e i)).trans ?_
    rw [ArtinGaloisProofs.ShapiroCochainLevel.iota_eval ρ g hcov hdis, if_pos rfl, inv_one, map_one, inv_one]
    show h.hom (P.ρ 1 x) = _
    rw [map_one]
    rfl

theorem sum_eta_ev {P : Rep.{0} ℤ (GL (Fin D.N) D.K)} (h : P ⟶ intRep₂ (EquivariantFunctionsRep D U ρ)) :
    ∑ i, eta ρ g hcov hdis i P (stabiliserEvaluationMap ρ g i P h) = h := by
  refine hom_ext' fun x => Subtype.ext (funext fun z => ?_)
  have e1 : (((∑ i, eta ρ g hcov hdis i P (stabiliserEvaluationMap ρ g i P h)).hom x) : Fu D U ρ).1 z =
      ∑ i, ArtinGaloisProofs.ShapiroCochainLevel.iotaFun ρ g hcov i (psiOf ρ g i (stabiliserEvaluationMap ρ g i P h) x) z := by
    rw [Rep.sum_hom, Representation.IntertwiningMap.sum_apply]
    erw [Submodule.coe_sum]
    rw [Finset.sum_apply]
    rfl
  refine e1.trans ?_
  obtain ⟨a, γ, u, hu, rfl⟩ := hcov z
  rw [show iK D γ * g a * u = iK D γ * g a * ((⟨u, hu⟩ : U) : FiniteAdelicGL₁₁ D) from rfl,
    Finset.sum_congr rfl (fun i _ => ArtinGaloisProofs.ShapiroCochainLevel.iota_eval ρ g hcov hdis i (psiOf ρ g i (stabiliserEvaluationMap ρ g i P h) x) a γ ⟨u, hu⟩),
    Finset.sum_ite_eq, if_pos (Finset.mem_univ _), (h.hom x : Fu D U ρ).2]
  congr 1
  show (h.hom (P.ρ γ⁻¹ x) : Fu D U ρ).1 (g a) = _
  have e2 : (h.hom (P.ρ γ⁻¹ x) : Fu D U ρ) = EquivariantFunctionsRep D U ρ γ⁻¹ (h.hom x : Fu D U ρ) := Rep.hom_comm_apply h _ x
  rw [e2]
  show (h.hom x : Fu D U ρ).1 ((iK D γ⁻¹)⁻¹ * g a) = _
  rw [map_inv, inv_inv]

end shap

section nat
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)} {A N R M : Type} [CommRing A] [AddCommGroup N] [Module A N]
  [CommRing R] [AddCommGroup M] [Module R M] {σ : Representation A U N} {ρ : Representation R U M}
  (β : N →+ M) (hβ : ∀ u x, β (σ u x) = ρ u (β x)) {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D)

include hβ in
theorem coeffMap_comp_mem_adelicFunctions (y : Fu D U σ) : (fun z => β (y.1 z)) ∈ Fu D U ρ := fun v z => by
  show β (y.1 (z * v)) = ρ v⁻¹ (β (y.1 z))
  rw [y.2, hβ]

def functionsMapAddHom : Fu D U σ →+ Fu D U ρ where
  toFun y := ⟨fun z => β (y.1 z), coeffMap_comp_mem_adelicFunctions β hβ y⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero β)
  map_add' y y' := Subtype.ext (funext fun z => map_add β (y.1 z) (y'.1 z))

theorem functionsMapAddHom_equivariant (γ : GL (Fin D.N) D.K) (y : Fu D U σ) : functionsMapAddHom β hβ (EquivariantFunctionsRep D U σ γ y) = EquivariantFunctionsRep D U ρ γ (functionsMapAddHom β hβ y) :=
  Subtype.ext (funext fun _ => rfl)

include hβ in
theorem stab_eq (i : Fin r) (s : arithmeticStabiliser D U (g i)) (x : N) :
    β (stabRep D U σ (g i) s x) = stabRep D U ρ (g i) s (β x) := hβ _ _

theorem isCoeffMapRelated_evaluation (i : Fin r) {P : Rep.{0} ℤ (GL (Fin D.N) D.K)} {f' : P ⟶ intRep₂ (EquivariantFunctionsRep D U ρ)}
    {f : P ⟶ intRep₂ (EquivariantFunctionsRep D U σ)} (h : IsCoeffMapRelated (functionsMapAddHom β hβ) (functionsMapAddHom_equivariant β hβ) f' f) :
    IsCoeffMapRelated β (stab_eq β hβ g i) (stabiliserEvaluationMap ρ g i P f') (stabiliserEvaluationMap σ g i P f) := by
  cases h
  exact hom_ext' fun x => rfl

theorem isCoeffMapRelated_extensionByZero (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
    (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j) (i : Fin r) {P : Rep.{0} ℤ (GL (Fin D.N) D.K)}
    {f' : rs g i P ⟶ intRep₂ (stabRep D U ρ (g i))} {f : rs g i P ⟶ intRep₂ (stabRep D U σ (g i))}
    (h : IsCoeffMapRelated β (stab_eq β hβ g i) f' f) :
    IsCoeffMapRelated (functionsMapAddHom β hβ) (functionsMapAddHom_equivariant β hβ) (eta ρ g hcov hdis i P f') (eta σ g hcov hdis i P f) := by
  cases h
  refine hom_ext' fun x => Subtype.ext (funext fun z => ?_)
  show ArtinGaloisProofs.ShapiroCochainLevel.iotaFun ρ g hcov i _ z = β (ArtinGaloisProofs.ShapiroCochainLevel.iotaFun σ g hcov i (psiOf σ g i f x) z)
  unfold ArtinGaloisProofs.ShapiroCochainLevel.iotaFun
  split_ifs
  · rw [hβ]; rfl
  · exact (map_zero β).symm

end nat
end ArtinGaloisProofs.CochainMatrixModelNaturality

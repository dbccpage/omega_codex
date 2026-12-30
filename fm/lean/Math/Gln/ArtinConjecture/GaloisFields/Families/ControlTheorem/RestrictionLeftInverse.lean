import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.ClassicalCoefficientSystem
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ControlRestrictionClassicalLevel
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {k M : Type} [Field k] [AddCommGroup M] [Module k M]
  {U U' : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation k U M} {ρ' : Representation k U' M}

def incl (hle : U' ≤ U) (he : ∀ u : U', ρ' u = ρ ⟨u.1, hle u.2⟩) : FuR D U ρ ⟶ FuR D U' ρ' :=
  Rep.ofHom
    { toLinearMap :=
        { toFun := fun f => ⟨f.1, fun u g => by
            rw [he u⁻¹]
            exact f.2 ⟨u.1, hle u.2⟩ g⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      isIntertwining' := fun γ => by
        apply LinearMap.ext; intro f; apply Subtype.ext; funext g; rfl }

lemma incl_apply (hle : U' ≤ U) (he : ∀ u : U', ρ' u = ρ ⟨u.1, hle u.2⟩) (f) (g : FiniteAdelicGL₁₁ D) :
    ((incl hle he).hom.toLinearMap f).1 g = f.1 g := rfl

section cores
variable (hle : U' ≤ U) (he : ∀ u : U', ρ' u = ρ ⟨u.1, hle u.2⟩)

def term (f : Fu D U' ρ') (g : FiniteAdelicGL₁₁ D) : U ⧸ U'.subgroupOf U → M :=
  Quotient.lift (fun u : U => ρ u (f.1 (g * u.1))) fun a b h => by
    replace h := QuotientGroup.leftRel_apply.1 h
    have h' : ((a⁻¹ * b : U) : FiniteAdelicGL₁₁ D) ∈ U' := h
    have e : b = a * (a⁻¹ * b) := by group
    have e2 : g * b.1 = g * a.1 * ((a⁻¹ * b : U) : FiniteAdelicGL₁₁ D) := by simp [mul_assoc]
    show ρ a (f.1 (g * a.1)) = ρ b (f.1 (g * b.1))
    rw [e2, f.2 ⟨_, h'⟩ (g * a.1), he, ← Module.End.mul_apply, ← map_mul]
    have e3 : b * ⟨((⟨_, h'⟩ : U')⁻¹).1, hle ((⟨_, h'⟩ : U')⁻¹).2⟩ = a := by
      apply Subtype.ext; simp [mul_assoc]
    rw [e3]

lemma term_mk (f : Fu D U' ρ') (g : FiniteAdelicGL₁₁ D) (u : U) : term hle he f g (u : U ⧸ U'.subgroupOf U) = ρ u (f.1 (g * u.1)) := rfl

variable [Fintype (U ⧸ U'.subgroupOf U)]

def trL : Fu D U' ρ' →ₗ[k] Fu D U ρ where
  toFun f := ⟨fun g => ∑ q, term hle he f g q, fun v g => by
    show ∑ q, term hle he f (g * v) q = ρ v⁻¹ (∑ q, term hle he f g q)
    rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm v) _ _ fun q => ?_
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    show ρ u (f.1 (g * v.1 * u.1)) = ρ v⁻¹ (term hle he f g ((v * u : U) : U ⧸ U'.subgroupOf U))
    rw [term_mk, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left, Subgroup.coe_mul, mul_assoc]⟩
  map_add' f f' := by
    apply Subtype.ext; funext g
    show ∑ q, term hle he (f + f') g q = (∑ q, term hle he f g q) + ∑ q, term hle he f' g q
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    exact map_add (ρ u) _ _
  map_smul' r f := by
    apply Subtype.ext; funext g
    show ∑ q, term hle he (r • f) g q = r • ∑ q, term hle he f g q
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    exact map_smul (ρ u) r _

def tr : FuR D U' ρ' ⟶ FuR D U ρ :=
  Rep.ofHom
    { toLinearMap := (Fintype.card (U ⧸ U'.subgroupOf U) : k)⁻¹ • trL hle he
      isIntertwining' := fun γ => by
        apply LinearMap.ext; intro f; apply Subtype.ext; funext g
        show (Fintype.card (U ⧸ U'.subgroupOf U) : k)⁻¹ • (∑ q, term hle he (EquivariantFunctionsRep D U' ρ' γ f) g q) =
          (Fintype.card (U ⧸ U'.subgroupOf U) : k)⁻¹ • (∑ q, term hle he f ((iK D γ)⁻¹ * g) q)
        refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        show ρ u (f.1 ((iK D γ)⁻¹ * (g * u.1))) = ρ u (f.1 ((iK D γ)⁻¹ * g * u.1))
        rw [mul_assoc] }

lemma incl_tr [CharZero k] : incl hle he ≫ tr hle he = 𝟙 (FuR D U ρ) := by
  apply Rep.hom_ext
  ext f g
  show (Fintype.card (U ⧸ U'.subgroupOf U) : k)⁻¹ •
    (∑ q, term hle he ((incl hle he).hom.toLinearMap f) g q) = f.1 g
  have e : ∀ q, term hle he ((incl hle he).hom.toLinearMap f) g q = f.1 g := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    show ρ u (f.1 (g * u.1)) = f.1 g
    rw [f.2 u g, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [Finset.sum_congr rfl fun q _ => e q, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

end cores

def hMap {U U' : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation k U M} {ρ' : Representation k U' M}
    (φ : FuR D U ρ ⟶ FuR D U' ρ') (i : ℕ) : HUc D U ρ i →ₗ[k] HUc D U' ρ' i :=
  (HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor k (GL (Fin D.N) D.K)).map φ) i).hom

theorem hMap_inj [CharZero k] (hle : U' ≤ U) (he : ∀ u : U', ρ' u = ρ ⟨u.1, hle u.2⟩)
    [Finite (U ⧸ U'.subgroupOf U)] (i : ℕ) : Function.Injective (hMap (incl hle he) i) := by
  have := Fintype.ofFinite (U ⧸ U'.subgroupOf U)
  have h : HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor k (GL (Fin D.N) D.K)).map (incl hle he)) i ≫
      HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor k (GL (Fin D.N) D.K)).map (tr hle he)) i = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, incl_tr, CategoryTheory.Functor.map_id,
      HomologicalComplex.homologyMap_id]
  exact Function.LeftInverse.injective fun x => LinearMap.congr_fun (congrArg (fun f => f.hom) h) x

theorem hMap_comm {φ : FuR D U ρ ⟶ FuR D U' ρ'} {T : FuR D U ρ ⟶ FuR D U ρ} {T' : FuR D U' ρ' ⟶ FuR D U' ρ'}
    (h : T ≫ φ = φ ≫ T') (i : ℕ) (x : HUc D U ρ i) : hMap φ i (cohomologyEndOfEnd D T i x) = cohomologyEndOfEnd D T' i (hMap φ i x) := by
  have e : HomologicalComplex.homologyMap (cochainMapOfHom D T) i ≫
      HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor k (GL (Fin D.N) D.K)).map φ) i =
      HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor k (GL (Fin D.N) D.K)).map φ) i ≫
        HomologicalComplex.homologyMap (cochainMapOfHom D T') i := by
    refine (HomologicalComplex.homologyMap_comp _ _ i).symm.trans ((congrArg
      (fun f => HomologicalComplex.homologyMap f i) ?_).trans (HomologicalComplex.homologyMap_comp _ _ i))
    exact ((Functor.map_comp _ T φ).symm.trans (congrArg _ h)).trans (Functor.map_comp _ φ T')
  exact LinearMap.congr_fun (congrArg (fun f => f.hom) e) x

end ArtinGaloisProofs.ControlRestrictionClassicalLevel

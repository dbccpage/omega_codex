import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.IntegralFormControl
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ControlPPartTwist
open ArtinGalois.Fam

variable {B : Base} (D : Datum B) {k : Type} [CommRing k]
  {M V : Type} [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]

structure TwistIntertwiner (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρM : Representation k U M) (a : FiniteAdelicGL₁₁ D → V →ₗ[k] V) (ψ : M ≃ₗ[k] V) : Prop where
  one : a 1 = LinearMap.id
  mul : ∀ g h, a (g * h) = a g ∘ₗ a h
  u : ∀ (u : U) m, ψ (ρM u m) = a u (ψ m)

variable {D} {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρM : Representation k U M} {a : FiniteAdelicGL₁₁ D → V →ₗ[k] V} {ψ : M ≃ₗ[k] V}

theorem TwistIntertwiner.app (hT : TwistIntertwiner D U ρM a ψ) (g h : FiniteAdelicGL₁₁ D) (v : V) : a (g * h) v = a g (a h v) := by
  rw [hT.mul]; rfl

theorem TwistIntertwiner.inv_l (hT : TwistIntertwiner D U ρM a ψ) (g : FiniteAdelicGL₁₁ D) (v : V) : a g⁻¹ (a g v) = v := by
  rw [← hT.app, inv_mul_cancel, hT.one]; rfl

theorem TwistIntertwiner.inv_r (hT : TwistIntertwiner D U ρM a ψ) (g : FiniteAdelicGL₁₁ D) (v : V) : a g (a g⁻¹ v) = v := by
  rw [← hT.app, mul_inv_cancel, hT.one]; rfl

variable (D) in
def rhoOf (a : FiniteAdelicGL₁₁ D → V →ₗ[k] V) (h1 : a 1 = LinearMap.id) (hm : ∀ g h, a (g * h) = a g ∘ₗ a h) :
    Representation k (GL (Fin D.N) D.K) V where
  toFun γ := a (iK D γ)
  map_one' := by rw [map_one]; exact h1
  map_mul' γ γ' := by rw [map_mul]; exact hm _ _

def twistFunction (hT : TwistIntertwiner D U ρM a ψ) (f : Fu D U ρM) : LevelInvariantFunctions₂ D (R := k) (M := V) U :=
  ⟨fun g => a g (ψ ((f : FiniteAdelicGL₁₁ D → M) g)), fun u hu g => by
    show a (g * u) (ψ ((f : FiniteAdelicGL₁₁ D → M) (g * u))) = a g (ψ ((f : FiniteAdelicGL₁₁ D → M) g))
    have e := f.2 ⟨u, hu⟩ g
    simp only at e
    rw [e, hT.u, hT.app]
    congr 1
    exact hT.inv_r u _⟩

def untwistFunction (hT : TwistIntertwiner D U ρM a ψ) (F : LevelInvariantFunctions₂ D (R := k) (M := V) U) : Fu D U ρM :=
  ⟨fun g => ψ.symm (a g⁻¹ ((F : FiniteAdelicGL₁₁ D → V) g)), fun u g => by
    show ψ.symm (a (g * u)⁻¹ ((F : FiniteAdelicGL₁₁ D → V) (g * u))) = ρM u⁻¹ (ψ.symm (a g⁻¹ ((F : FiniteAdelicGL₁₁ D → V) g)))
    rw [F.2 u u.2 g, mul_inv_rev, hT.app]
    apply ψ.injective
    rw [hT.u, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl⟩

def twistLinearEquiv (hT : TwistIntertwiner D U ρM a ψ) : Fu D U ρM ≃ₗ[k] LevelInvariantFunctions₂ D (R := k) (M := V) U where
  toFun := twistFunction hT
  invFun := untwistFunction hT
  map_add' f f' := Subtype.ext (funext fun g => by
    show a g (ψ ((f : FiniteAdelicGL₁₁ D → M) g + (f' : FiniteAdelicGL₁₁ D → M) g)) = a g (ψ ((f : FiniteAdelicGL₁₁ D → M) g)) + a g (ψ ((f' : FiniteAdelicGL₁₁ D → M) g))
    rw [map_add, map_add])
  map_smul' r f := Subtype.ext (funext fun g => by
    show a g (ψ (r • (f : FiniteAdelicGL₁₁ D → M) g)) = r • a g (ψ ((f : FiniteAdelicGL₁₁ D → M) g))
    rw [map_smul, map_smul])
  left_inv f := Subtype.ext (funext fun g => by
    show ψ.symm (a g⁻¹ (a g (ψ ((f : FiniteAdelicGL₁₁ D → M) g)))) = (f : FiniteAdelicGL₁₁ D → M) g
    rw [hT.inv_l, LinearEquiv.symm_apply_apply])
  right_inv F := Subtype.ext (funext fun g => by
    show a g (ψ (ψ.symm (a g⁻¹ ((F : FiniteAdelicGL₁₁ D → V) g)))) = (F : FiniteAdelicGL₁₁ D → V) g
    rw [LinearEquiv.apply_symm_apply, hT.inv_r])

theorem twistLinearEquiv_apply (hT : TwistIntertwiner D U ρM a ψ) (f : Fu D U ρM) (g : FiniteAdelicGL₁₁ D) :
    ((twistLinearEquiv hT f : LevelInvariantFunctions₂ D (R := k) (M := V) U) : FiniteAdelicGL₁₁ D → V) g = a g (ψ ((f : FiniteAdelicGL₁₁ D → M) g)) := rfl

def twistRepIso (hT : TwistIntertwiner D U ρM a ψ) :
    Rep.of (EquivariantFunctionsRep D U ρM) ≅ Rep.of (DiagonalInvariantFunctionsRep D U (rhoOf D a hT.one hT.mul)) :=
  Rep.mkIso (Representation.Equiv.mk (twistLinearEquiv hT) fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show a g (ψ ((f : FiniteAdelicGL₁₁ D → M) ((iK D γ)⁻¹ * g))) = a (iK D γ) (a ((iK D γ)⁻¹ * g) (ψ ((f : FiniteAdelicGL₁₁ D → M) ((iK D γ)⁻¹ * g))))
    rw [← hT.app, mul_inv_cancel_left]))

theorem twistRepIso_hom_apply (hT : TwistIntertwiner D U ρM a ψ) (f : Fu D U ρM) (g : FiniteAdelicGL₁₁ D) :
    (((twistRepIso hT).hom.hom f : LevelInvariantFunctions₂ D (R := k) (M := V) U) : FiniteAdelicGL₁₁ D → V) g = a g (ψ ((f : FiniteAdelicGL₁₁ D → M) g)) := rfl

def hI (hT : TwistIntertwiner D U ρM a ψ) (i : ℕ) : HUc D U ρM i →ₗ[k] HcV D U (rhoOf D a hT.one hT.mul) i :=
  ((groupCohomology.functor k (GL (Fin D.N) D.K) i).map (twistRepIso hT).hom).hom

theorem hI_inj (hT : TwistIntertwiner D U ρM a ψ) (i : ℕ) : Function.Injective (hI hT i) :=
  (((groupCohomology.functor k (GL (Fin D.N) D.K) i).mapIso (twistRepIso hT)).toLinearEquiv).injective

theorem hI_comm (hT : TwistIntertwiner D U ρM a ψ) (i : ℕ) (T : FuR D U ρM ⟶ FuR D U ρM)
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U (rhoOf D a hT.one hT.mul)) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U (rhoOf D a hT.one hT.mul)))
    (hc : T ≫ (twistRepIso hT).hom = (twistRepIso hT).hom ≫ φ) (x : HUc D U ρM i) :
    hI hT i (cohomologyEndOfEnd D T i x) = EndHRc D U (rhoOf D a hT.one hT.mul) φ i (hI hT i x) := by
  have e := congrArg (fun q => ((groupCohomology.functor k (GL (Fin D.N) D.K) i).map q).hom x) hc
  simp only [Functor.map_comp, ModuleCat.hom_comp] at e
  exact e

end ArtinGaloisProofs.ControlPPartTwist

import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.WeightZeroTorus
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.cba
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B)

theorem coe_galoisRestrictionToField {g : DworkFamily.St.AbsGaloisRat} (h : GalK D g) (x : D.K) :
    ((galoisRestrictionToField D g x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb) := by
  have hex : ∃ gK : D.K →+* D.K, ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb) :=
    ⟨{ toFun := fun x => ⟨g x, h.2 x x.2⟩
       map_one' := Subtype.ext (by simp)
       map_mul' := fun a b => Subtype.ext (by simp)
       map_zero' := Subtype.ext (by simp)
       map_add' := fun a b => Subtype.ext (by simp) }, fun x => rfl⟩
  exact Classical.epsilon_spec hex x

theorem galoisRestrictionToField_eq_of_coe {g : DworkFamily.St.AbsGaloisRat} (h : GalK D g) {f : D.K →+* D.K}
    (hf : ∀ x : D.K, ((f x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb)) : galoisRestrictionToField D g = f :=
  RingHom.ext fun x => Subtype.ext (by rw [coe_galoisRestrictionToField D h, hf])

theorem PT_apply (f : D.K →+* D.K) (t : T0 D) (ι : D.K →+* ℂ) :
    (GaloisActionOnTorusAlgebra D f t : (D.K →+* ℂ) → Fin D.N → ℂ) ι = (t : (D.K →+* ℂ) → Fin D.N → ℂ) (ι.comp f) := rfl

theorem mem_T0 {t : (D.K →+* ℂ) → Fin D.N → ℂ} :
    t ∈ T0 D ↔ ∀ ι : D.K →+* ℂ, t ((starRingEnd ℂ).comp ι) = - t ι := by
  simp only [T0, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.proj_apply,
    Pi.zero_apply, Pi.add_apply, Pi.neg_apply, ArtinGalois.HarmonicFormComparison.cj, add_eq_zero_iff_eq_neg]

theorem rho_mul (g h : DworkFamily.St.AbsGaloisRat) (hg : GalK D g) (hh : GalK D h) :
    torusDualRightAction D (g * h) = torusDualRightAction D h ∘ₗ torusDualRightAction D g := by
  have hgh : GalK D (g * h) := ⟨mul_mem hg.1 hh.1, fun x hx => hg.2 _ (hh.2 x hx)⟩
  have e : galoisRestrictionToField D (g * h) = (galoisRestrictionToField D g).comp (galoisRestrictionToField D h) :=
    galoisRestrictionToField_eq_of_coe D hgh fun x => by simp [coe_galoisRestrictionToField D hg, coe_galoisRestrictionToField D hh]
  have e2 : GaloisActionOnTorusAlgebra D (galoisRestrictionToField D (g * h)) = GaloisActionOnTorusAlgebra D (galoisRestrictionToField D g) ∘ₗ GaloisActionOnTorusAlgebra D (galoisRestrictionToField D h) := by
    rw [e]; exact LinearMap.ext fun t => rfl
  rw [torusDualRightAction, e2]
  exact LinearMap.ext fun v => rfl

theorem rho_one (g : DworkFamily.St.AbsGaloisRat) (hg : g ∈ DworkFamily.St.Gal D.K) : torusDualRightAction D g = LinearMap.id := by
  have hfix : ∀ x ∈ D.K, g x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg
  have hG : GalK D g :=
    ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hfix x (D.hFK hx),
      fun x hx => by rw [hfix x hx]; exact hx⟩
  have e : galoisRestrictionToField D g = RingHom.id D.K := galoisRestrictionToField_eq_of_coe D hG fun x => (hfix x x.2).symm
  have e2 : GaloisActionOnTorusAlgebra D (RingHom.id D.K) = LinearMap.id := LinearMap.ext fun t => rfl
  rw [torusDualRightAction, e, e2]
  rfl

theorem lift_gal (γ : D.K ≃ₐ[D.F] D.K) :
    ∃ g, GalK D g ∧ galoisRestrictionToField D g = (γ.toRingHom : D.K →+* D.K) := by
  let c : D.K ≃ₐ[ℚ] D.K := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) (fun q => map_ratCast γ q)
  let g : DworkFamily.St.AbsGaloisRat := c.liftNormal DworkFamily.St.Qb
  have hg : ∀ x : D.K, g (x : DworkFamily.St.Qb) = ((γ x : D.K) : DworkFamily.St.Qb) :=
    fun x => c.liftNormal_commutes DworkFamily.St.Qb x
  have hG : GalK D g := by
    refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_, fun x hx => ?_⟩
    · rw [show g x = ((γ (⟨x, D.hFK hx⟩ : D.K) : D.K) : DworkFamily.St.Qb) from hg ⟨x, D.hFK hx⟩]
      exact congrArg Subtype.val (γ.commutes ⟨x, hx⟩)
    · rw [show g x = ((γ (⟨x, hx⟩ : D.K) : D.K) : DworkFamily.St.Qb) from hg ⟨x, hx⟩]
      exact SetLike.coe_mem _
  exact ⟨g, hG, galoisRestrictionToField_eq_of_coe D hG fun x => (hg x).symm⟩

theorem fin_gal : Finite (D.K ≃ₐ[D.F] D.K) := by
  haveI : IsScalarTower ℚ D.F D.K := IsScalarTower.of_algebraMap_eq fun q => (map_ratCast (algebraMap D.F D.K) q).symm
  haveI : FiniteDimensional D.F D.K := Module.Finite.of_restrictScalars_finite ℚ D.F D.K
  infer_instance

theorem no_inv (hS : ArtinGalois.TorusSignCoordinates.SignT0) (hGal : IsGalois D.F D.K) (v : WeightZeroTorusDual D)
    (hv : ∀ g, GalK D g → torusDualRightAction D g v = v) : v = 0 := by
  haveI := fin_gal D
  haveI : Fintype (D.K ≃ₐ[D.F] D.K) := Fintype.ofFinite _
  refine LinearMap.ext fun t => ?_
  let s : T0 D := ∑ γ : D.K ≃ₐ[D.F] D.K, GaloisActionOnTorusAlgebra D γ.toRingHom t
  have hs : (s : (D.K →+* ℂ) → Fin D.N → ℂ) = 0 := by
    refine hS D.F D.K inferInstance hGal D.N _ ((mem_T0 D).1 s.2) fun δ ι => ?_
    simp only [s, Submodule.coe_sum, Finset.sum_apply, PT_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft δ) _ _ fun γ => rfl
  have hsum : ∀ γ : D.K ≃ₐ[D.F] D.K, v (GaloisActionOnTorusAlgebra D γ.toRingHom t) = v t := by
    intro γ
    obtain ⟨g, hG, e⟩ := lift_gal D γ
    have := LinearMap.congr_fun (hv g hG) t
    rwa [torusDualRightAction, Module.Dual.transpose_apply, LinearMap.comp_apply, e] at this
  have h0 : v s = 0 := by
    have : s = 0 := Subtype.ext hs
    rw [this, map_zero]
  simp only [s, map_sum, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_eq_zero] at h0
  simpa using h0.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end ArtinGaloisProofs.cba

theorem ArtinGalois.HarmonicFormComparison.cBa_holds : ArtinGalois.HarmonicFormComparison.CBa := by
  unfold ArtinGalois.HarmonicFormComparison.CBa
  intro hS B D hGal
  exact ⟨ArtinGaloisProofs.cba.rho_mul D, ArtinGaloisProofs.cba.rho_one D, ArtinGaloisProofs.cba.no_inv D hS hGal⟩

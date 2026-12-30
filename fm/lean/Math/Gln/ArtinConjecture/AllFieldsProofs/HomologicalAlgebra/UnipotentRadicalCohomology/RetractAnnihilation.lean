import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.ProductAnnihilationStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory groupCohomology
open AutomorphicCohomology.CochainPullbackContraction AutomorphicCohomology.CocycleAdditiveEquivalence

namespace ArtinAllFieldsLemmas.RetractAnnihilation

def piRho {T G : Type} [CommRing T] [Group G] (B : Rep T G) (J : Type) : Representation T G (J → B.V) where
  toFun g := LinearMap.pi fun j => (B.ρ g).comp (LinearMap.proj j)
  map_one' := by
    refine LinearMap.ext fun x => funext fun j => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun x => funext fun j => ?_
    simp

theorem pi_kill {T G : Type} [CommRing T] [Group G] (B : Rep T G) (J : Type) (t : T) (k : ℕ)
    (hk : ∀ x : groupCohomology B k, t • x = 0) (x : groupCohomology (Rep.of (piRho B J)) k) : t • x = 0 :=
  kill_family (Rep.of (piRho B J)) B (MulEquiv.refl G) (fun j => Pi.evalAddMonoidHom (fun _ : J => B.V) j)
    (fun _ _ _ => rfl) ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ t t (fun _ _ => rfl) k hk x

end ArtinAllFieldsLemmas.RetractAnnihilation

open ArtinAllFieldsLemmas.RetractAnnihilation in
theorem ArtinAllFieldsProofs.P3_11.retKill_holds : ArtinAllFieldsProofs.P3_11.RetKill := by
  unfold ArtinAllFieldsProofs.P3_11.RetKill
  intro T T' G G' J _ _ _ _ e A B i r f t k he hri hi hr hf hk x
  let P : Rep T G := Rep.of (piRho B J)
  let s : G ≃* G' := MulEquiv.ofBijective e he
  have hi' : ∀ g x, i (A.ρ (e g) x) = P.ρ g (i x) := fun g x => hi g x
  have hr' : ∀ g' (y : P.V), r (P.ρ (s.symm.toMonoidHom g') y) = A.ρ g' (r y) := fun g' y => by
    have h := hr (s.symm g') y
    rw [show e (s.symm g') = g' from s.apply_symm_apply g'] at h
    exact h
  obtain ⟨z, rfl⟩ := pi_surj A k x
  rw [← pi_smul]
  have hI : pullbackCocycle A P e i hi' k (f • z) = t • pullbackCocycle A P e i hi' k z := cocycles_ext_iCocycles P k fun y => by
    rw [iCocycles_smul_apply, pullbackCocycle_val, pullbackCocycle_val, iCocycles_smul_apply]
    exact hf _
  have hR : pullbackCocycle P A s.symm.toMonoidHom r hr' k (pullbackCocycle A P e i hi' k (f • z)) = f • z :=
    cocycles_ext_iCocycles A k fun y => by
      rw [pullbackCocycle_val, pullbackCocycle_val, hri]
      rw [show (fun m => e (s.symm.toMonoidHom (y m))) = y from funext fun m => s.apply_symm_apply (y m)]
  rw [← hR, ← cohAdd_pi, hI, pi_smul, pi_kill B J t k hk, map_zero]

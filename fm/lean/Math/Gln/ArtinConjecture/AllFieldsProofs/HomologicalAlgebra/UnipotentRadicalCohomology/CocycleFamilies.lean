import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory groupCohomology
noncomputable section
namespace ArtinAllFieldsLemmas.CocycleFamilies
open AutomorphicCohomology.CochainPullbackContraction AutomorphicCohomology.CocycleAdditiveEquivalence
variable {R R' G H J : Type} [CommRing R] [CommRing R'] [Group G] [Group H]

theorem coh_family_bij (A : Rep R' H) (B : Rep R G) (e : G ≃* H) (P : J → A.V →+ B.V)
    (hP : ∀ j g x, P j (A.ρ (e.toMonoidHom g) x) = B.ρ g (P j x))
    (hb : Function.Bijective fun x j => P j x) (n : ℕ) :
    Function.Bijective fun y j => cohAdd A B e.toMonoidHom (P j) (hP j) n y := by
  have hx : ∀ {m : ℕ} (x : Fin m → H), (fun i => e.toMonoidHom (e.symm (x i))) = x :=
    fun x => funext fun i => e.apply_symm_apply _
  have hpull : ∀ {m : ℕ} (b : J → (Fin m → G) → B.V),
      ∃ c : (Fin m → H) → A.V, ∀ j, pull e.toMonoidHom (P j) c = b j := by
    intro m b
    refine ⟨fun x => Function.surjInv hb.2 fun j => b j fun i => e.symm (x i), fun j => funext fun x => ?_⟩
    refine (congrFun (Function.surjInv_eq hb.2 _) j).trans ?_
    exact congrArg (b j) (funext fun i => e.symm_apply_apply _)
  constructor
  · refine fun y y' h => sub_eq_zero.1 ?_
    have h' : ∀ j, cohAdd A B e.toMonoidHom (P j) (hP j) n (y - y') = 0 := fun j => by
      rw [map_sub, sub_eq_zero]; exact congrFun h j
    clear h
    generalize y - y' = w at h' ⊢
    obtain ⟨z, rfl⟩ := pi_surj A n w
    simp only [cohAdd_pi] at h'
    cases n with
    | zero =>
      have : z = 0 := cocycles_ext_iCocycles A 0 fun x => hb.1 (funext fun j => by
        have h1 := pullbackCocycle_val A B e.toMonoidHom (P j) (hP j) 0 z fun i => e.symm (x i)
        rw [zero_of_pi B _ (h' j), iCocycles_zero, hx] at h1
        show P j _ = P j _
        rw [iCocycles_zero, ← h1]
        exact (map_zero (P j)).symm)
      rw [this, map_zero]
    | succ n =>
      choose b hbz using fun j => cob_of_pi B n _ (h' j)
      obtain ⟨c, hc⟩ := hpull b
      refine pi_zero_succ A n _ c ?_
      funext x
      refine hb.1 (funext fun j => ?_)
      have h1 := congrFun (d_pull A B e.toMonoidHom (P j) (hP j) n c) fun i => e.symm (x i)
      rw [hc, hbz, pullbackCocycle_val, hx] at h1
      simp only [pull] at h1
      rw [hx] at h1
      exact h1.symm
  · intro w
    choose z hz using fun j => pi_surj B n (w j)
    obtain ⟨c, hc⟩ := hpull fun j => (iCocycles B n (z j) : (Fin n → G) → B.V)
    have hd : inhomogeneousCochains.d A n c = 0 := by
      funext x
      refine hb.1 (funext fun j => ?_)
      have h1 := congrFun (d_pull A B e.toMonoidHom (P j) (hP j) n c) fun i => e.symm (x i)
      rw [hc, d_iCocycles_eq_zero₂] at h1
      simp only [pull] at h1
      rw [hx] at h1
      show P j _ = P j _
      rw [← h1]
      exact (map_zero (P j)).symm
    refine ⟨π A n (cocyclesMk c hd), funext fun j => ?_⟩
    show cohAdd A B e.toMonoidHom (P j) (hP j) n _ = w j
    rw [cohAdd_pi, ← hz j]
    congr 1
    refine cocycles_ext_iCocycles B n fun x => ?_
    rw [pullbackCocycle_val, ← congrFun (hc j) x]
    simp only [pull]
    exact congrArg (P j) (congrFun (iCocycles_mk c hd) _)

theorem iCocycles_sum_apply {ι : Type} (A : Rep R G) (n : ℕ) (s : Finset ι) (z : ι → cocycles A n) (x : Fin n → G) :
    (iCocycles A n (∑ i ∈ s, z i) : (Fin n → G) → A.V) x =
      ∑ i ∈ s, (iCocycles A n (z i) : (Fin n → G) → A.V) x :=
  (congrFun (map_sum (iCocycles A n).hom z s) x).trans (Finset.sum_apply _ _ _)

end ArtinAllFieldsLemmas.CocycleFamilies

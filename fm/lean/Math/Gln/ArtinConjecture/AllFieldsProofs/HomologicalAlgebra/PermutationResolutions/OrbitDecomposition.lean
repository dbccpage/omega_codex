import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.PermutationResolutions.Defs

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ArtinAllFieldsLemmas.PermutationOrbitDecomposition

open CategoryTheory Limits TensorProduct ArtinAllFieldsProofs.Dim

attribute [local instance 2000] Rep.hV2

variable {Γ X A : Type} [Group Γ] [AddCommGroup A]

def orbRel (ρX : Γ →* Equiv.Perm X) : Setoid X where
  r x y := ∃ g : Γ, ρX g x = y
  iseqv :=
    ⟨fun x => ⟨1, by rw [map_one, Equiv.Perm.one_apply]⟩,
     fun {x y} ⟨g, hg⟩ => ⟨g⁻¹, by rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hg]⟩,
     fun {x y z} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [map_mul, Equiv.Perm.mul_apply, hg, hh]⟩⟩

abbrev Orb (ρX : Γ →* Equiv.Perm X) : Type := Quotient (orbRel ρX)

def orb (ρX : Γ →* Equiv.Perm X) (x : X) : Orb ρX := Quotient.mk (orbRel ρX) x

theorem orb_act (ρX : Γ →* Equiv.Perm X) (g : Γ) (x : X) : orb ρX (ρX g x) = orb ρX x :=
  (Quotient.sound (s := orbRel ρX) ⟨g, rfl⟩).symm

abbrev Fib (ρX : Γ →* Equiv.Perm X) (o : Orb ρX) : Type := {x : X // orb ρX x = o}

def orbAct (ρX : Γ →* Equiv.Perm X) (o : Orb ρX) : Γ →* Equiv.Perm (Fib ρX o) where
  toFun g := (ρX g).subtypePerm (fun x => by rw [orb_act])
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    rw [Equiv.Perm.mul_apply]
    simp

theorem orbAct_coe (ρX : Γ →* Equiv.Perm X) (o : Orb ρX) (g : Γ) (x : Fib ρX o) :
    ((orbAct ρX o g x : Fib ρX o) : X) = ρX g x.1 := rfl

theorem orbAct_trans (ρX : Γ →* Equiv.Perm X) (o : Orb ρX) (x y : Fib ρX o) :
    ∃ g : Γ, orbAct ρX o g x = y := by
  obtain ⟨g, hg⟩ := Quotient.exact (x.2.trans y.2.symm)
  exact ⟨g, Subtype.ext hg⟩

theorem stabOf_orbAct (ρX : Γ →* Equiv.Perm X) (o : Orb ρX) (x : Fib ρX o) :
    stabOf (orbAct ρX o) x = stabOf ρX x.1 := by
  ext g
  exact Subtype.ext_iff

theorem permRep_single {Y : Type} (σ : Γ →* Equiv.Perm Y) (g : Γ) (y : Y) (n : ℤ) :
    permRep σ g (Finsupp.single y n) = Finsupp.single (σ g y) n :=
  Finsupp.mapDomain_single

theorem ext_single {Y : Type} {W : Type} [AddCommGroup W] [Module ℤ W]
    (f f' : (Y →₀ ℤ) ⊗[ℤ] A →ₗ[ℤ] W)
    (h : ∀ (y : Y) (a : A), f (Finsupp.single y (1 : ℤ) ⊗ₜ[ℤ] a) =
      f' (Finsupp.single y (1 : ℤ) ⊗ₜ[ℤ] a)) : f = f' := by
  apply TensorProduct.ext'
  intro v a
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [TensorProduct.zero_tmul]
    exact (LinearMap.map_zero f).trans (LinearMap.map_zero f').symm
  | add u w hu hw =>
    rw [TensorProduct.add_tmul]
    exact (LinearMap.map_add f _ _).trans ((congrArg₂ (· + ·) hu hw).trans (LinearMap.map_add f' _ _).symm)
  | single y n =>
    rw [← Finsupp.smul_single_one, TensorProduct.smul_tmul]
    exact h y (n • a)

theorem hom_ext_tmul {Y : Type} {σ : Representation ℤ Γ (Y →₀ ℤ)} {τ : Representation ℤ Γ A}
    {W : Rep ℤ Γ} (f f' : Rep.of (σ.tprod τ) ⟶ W)
    (h : ∀ (y : Y) (a : A), f.hom (Finsupp.single y (1 : ℤ) ⊗ₜ[ℤ] a) =
      f'.hom (Finsupp.single y (1 : ℤ) ⊗ₜ[ℤ] a)) : f = f' := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  exact ext_single _ _ h

variable (ρX : Γ →* Equiv.Perm X) (ρ : Representation ℤ Γ A)

noncomputable abbrev T : Rep ℤ Γ := Rep.of ((permRep ρX).tprod ρ)

noncomputable abbrev F (o : Orb ρX) : Rep ℤ Γ := Rep.of ((permRep (orbAct ρX o)).tprod ρ)

noncomputable def incl (o : Orb ρX) : F ρX ρ o ⟶ T ρX ρ :=
  Rep.ofHom
    { toLinearMap := LinearMap.rTensor A (Finsupp.lmapDomain ℤ ℤ (Subtype.val : Fib ρX o → X))
      isIntertwining' := by
        intro g
        ext x a
        simp [Representation.tprod_apply, permRep_single, orbAct_coe] }

theorem incl_tmul (o : Orb ρX) (x : Fib ρX o) (a : A) :
    (incl ρX ρ o).hom (Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] a) = Finsupp.single x.1 (1 : ℤ) ⊗ₜ[ℤ] a := by
  simp [incl]

noncomputable def comp (s : Cofan (F ρX ρ)) (x : X) : A →ₗ[ℤ] s.pt.V :=
  (s.inj (orb ρX x)).hom.toLinearMap ∘ₗ
    TensorProduct.mk ℤ (Fib ρX (orb ρX x) →₀ ℤ) A (Finsupp.single ⟨x, rfl⟩ 1)

theorem comp_eq (s : Cofan (F ρX ρ)) (o : Orb ρX) (x : X) (h : orb ρX x = o) (a : A) :
    comp ρX ρ s x a = (s.inj o).hom (Finsupp.single (⟨x, h⟩ : Fib ρX o) (1 : ℤ) ⊗ₜ[ℤ] a) := by
  subst h
  rfl

open scoped Classical in
noncomputable def descLin (s : Cofan (F ρX ρ)) : (X →₀ ℤ) ⊗[ℤ] A →ₗ[ℤ] s.pt.V :=
  (Finsupp.lsum ℕ (comp ρX ρ s)) ∘ₗ (TensorProduct.finsuppScalarLeft ℤ A X).toLinearMap

theorem descLin_tmul (s : Cofan (F ρX ρ)) (x : X) (a : A) :
    descLin ρX ρ s (Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] a) = comp ρX ρ s x a := by
  classical
  change Finsupp.lsum ℕ (comp ρX ρ s)
    (TensorProduct.finsuppScalarLeft ℤ A X (Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] a)) = _
  rw [TensorProduct.finsuppScalarLeft_apply_tmul, Finsupp.sum_single_index (by simp), one_smul]
  exact Finsupp.lsum_single _ _ _ _

theorem descLin_comm (s : Cofan (F ρX ρ)) (g : Γ) (x : X) (a : A) :
    descLin ρX ρ s ((permRep ρX).tprod ρ g (Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] a)) =
      s.pt.ρ g (descLin ρX ρ s (Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] a)) := by
  rw [Representation.tprod_apply, TensorProduct.map_tmul, permRep_single, descLin_tmul,
    descLin_tmul, comp_eq ρX ρ s (orb ρX x) (ρX g x) (orb_act ρX g x) (ρ g a),
    comp_eq ρX ρ s (orb ρX x) x rfl a, ← Rep.hom_comm_apply]
  congr 1
  rw [Representation.tprod_apply, TensorProduct.map_tmul, permRep_single]
  rfl

noncomputable def desc (s : Cofan (F ρX ρ)) : T ρX ρ ⟶ s.pt :=
  Rep.ofHom
    { toLinearMap := descLin ρX ρ s
      isIntertwining' := by
        intro g
        exact ext_single _ _ fun x a => descLin_comm ρX ρ s g x a }

theorem desc_tmul (s : Cofan (F ρX ρ)) (x : X) (a : A) :
    (desc ρX ρ s).hom (Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] a) = comp ρX ρ s x a :=
  descLin_tmul ρX ρ s x a

noncomputable def isColimit : IsColimit (Cofan.mk (T ρX ρ) (incl ρX ρ)) :=
  Cofan.IsColimit.mk _ (fun s => desc ρX ρ s)
    (fun s o => by
      refine hom_ext_tmul _ _ fun x a => ?_
      change (desc ρX ρ s).hom ((incl ρX ρ o).hom (Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] a)) =
        (s.inj o).hom (Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] a)
      rw [incl_tmul, desc_tmul, comp_eq ρX ρ s o x.1 x.2 a])
    (fun s m hm => by
      refine hom_ext_tmul _ _ fun x a => ?_
      change m.hom (Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] a) =
        (desc ρX ρ s).hom (Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] a)
      rw [desc_tmul, comp_eq ρX ρ s (orb ρX x) x rfl a, ← hm (orb ρX x)]
      change _ = m.hom ((incl ρX ρ (orb ρX x)).hom _)
      rw [incl_tmul])

end ArtinAllFieldsLemmas.PermutationOrbitDecomposition

open CategoryTheory Limits ArtinAllFieldsLemmas.PermutationOrbitDecomposition in
theorem ArtinAllFieldsProofs.Dim.permJoin_holds : ArtinAllFieldsProofs.Dim.PermJoin := by
  unfold ArtinAllFieldsProofs.Dim.PermJoin ArtinAllFieldsProofs.Dim.PermutationModuleBound
  intro hsum horb Γ X A _ _ ρX ρ b hb j hj
  have hF : ∀ (o : Orb ρX) (i : ℕ), b < i → IsZero (groupHomology (F ρX ρ o) i) := by
    intro o
    obtain ⟨x, rfl⟩ := Quotient.exists_rep o
    refine horb Γ (Fib ρX (orb ρX x)) A (orbAct ρX (orb ρX x)) ρ b ⟨x, rfl⟩
      (orbAct_trans ρX _ ⟨x, rfl⟩) ?_
    rw [stabOf_orbAct]
    exact hb x
  have e : (∐ F ρX ρ) ≅ T ρX ρ :=
    (coproductIsCoproduct (F ρX ρ)).coconePointUniqueUpToIso (isColimit ρX ρ)
  exact IsZero.of_iso (hsum Γ (Orb ρX) (F ρX ρ) b hF j hj)
    ((groupHomology.functor ℤ Γ j).mapIso e).symm

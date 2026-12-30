import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.LinearDisjointness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate

open DworkFamily.St (Fld)
open scoped TensorProduct

section dec
variable (K₀ k' : Fld) [NumberField K₀] [NumberField k'] [NumberField ↥(K₀ ⊔ k')]

theorem mem_sup_iff (x : DworkFamily.St.Qb) : x ∈ K₀ ⊔ k' ↔
    x ∈ k'.toSubalgebra ⊔ (IsScalarTower.toAlgHom ℚ ↥K₀ DworkFamily.St.Qb).range := by
  haveI : @FiniteDimensional ℚ k' _ _ (@Algebra.toModule _ _ _ _ k'.algebra') := by
    convert (inferInstance : FiniteDimensional ℚ k')
  have e1 : (IsScalarTower.toAlgHom ℚ ↥K₀ DworkFamily.St.Qb).range = K₀.toSubalgebra := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact z.2
    · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
  rw [e1, sup_comm, ← IntermediateField.sup_toSubalgebra_of_left]
  rfl

def ιS : ↥k'.toSubalgebra →+* ↥k' where
  toFun x := ⟨x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def ιT : ↥(K₀ ⊔ k') →+* ↥(k'.toSubalgebra ⊔ (IsScalarTower.toAlgHom ℚ ↥K₀ DworkFamily.St.Qb).range) where
  toFun x := ⟨x.1, (mem_sup_iff K₀ k' x.1).1 x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem exists_lift (H : k'.LinearDisjoint K₀) (N : Type) [Field N] (σ₁ : ↥k' →+* N) (σ₂ : ↥K₀ →+* N)
    (hσ : σ₁.comp (algebraMap ℚ k') = σ₂.comp (algebraMap ℚ K₀)) :
    ∃ p : ↥(K₀ ⊔ k') →+* N, (∀ y : k', p ⟨y.1, le_sup_right (α := Fld) y.2⟩ = σ₁ y) ∧
      ∀ z : K₀, p ⟨z.1, le_sup_left (α := Fld) z.2⟩ = σ₂ z := by
  letI : Algebra ℚ N := (σ₂.comp (algebraMap ℚ K₀)).toAlgebra
  let R := (IsScalarTower.toAlgHom ℚ ↥K₀ DworkFamily.St.Qb).range
  let e := Subalgebra.LinearDisjoint.mulMap H
  let f : ↥k'.toSubalgebra →ₐ[ℚ] N :=
    { toRingHom := σ₁.comp (ιS k')
      commutes' := fun q => by
        have := congrArg (fun φ : ℚ →+* N => φ q) hσ
        simp only [RingHom.coe_comp, Function.comp_apply] at this
        change σ₁ (ιS k' (algebraMap ℚ _ q)) = σ₂ (algebraMap ℚ K₀ q)
        rw [← this]
        congr 1 }
  have hinj : Function.Injective (IsScalarTower.toAlgHom ℚ ↥K₀ DworkFamily.St.Qb) := Subtype.val_injective
  let eR := AlgEquiv.ofInjective _ hinj
  let σ₂' : ↥K₀ →ₐ[ℚ] N := { toRingHom := σ₂, commutes' := fun _ => rfl }
  let g : ↥R →ₐ[ℚ] N := σ₂'.comp eR.symm.toAlgHom
  let L := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  refine ⟨L.toRingHom.comp ((e.symm.toRingEquiv.toRingHom).comp (ιT K₀ k')), fun y => ?_, fun z => ?_⟩
  · have he : e.symm (ιT K₀ k' ⟨y.1, le_sup_right (α := Fld) y.2⟩) = (⟨y.1, y.2⟩ ⊗ₜ[ℚ] (1 : ↥R)) := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      change (y : DworkFamily.St.Qb) = (y : DworkFamily.St.Qb) * ((1 : ↥R) : DworkFamily.St.Qb)
      simp
    change L (e.symm (ιT K₀ k' ⟨y.1, le_sup_right (α := Fld) y.2⟩)) = σ₁ y
    rw [he]
    simp [L, f, ιS]
  · have he : e.symm (ιT K₀ k' ⟨z.1, le_sup_left (α := Fld) z.2⟩) = ((1 : ↥k'.toSubalgebra) ⊗ₜ[ℚ] eR z) := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      change (z : DworkFamily.St.Qb) = ((1 : ↥k'.toSubalgebra) : DworkFamily.St.Qb) * ((eR z : ↥R) : DworkFamily.St.Qb)
      simp [eR]
    change L (e.symm (ιT K₀ k' ⟨z.1, le_sup_left (α := Fld) z.2⟩)) = σ₂ z
    rw [he]
    simp [L, g, σ₂']

theorem lift_unique (H : k'.LinearDisjoint K₀) (N : Type) [Field N] (p p' : ↥(K₀ ⊔ k') →+* N)
    (h1 : ∀ y : k', p ⟨y.1, le_sup_right (α := Fld) y.2⟩ = p' ⟨y.1, le_sup_right (α := Fld) y.2⟩)
    (h2 : ∀ z : K₀, p ⟨z.1, le_sup_left (α := Fld) z.2⟩ = p' ⟨z.1, le_sup_left (α := Fld) z.2⟩) : p = p' := by
  let e := Subalgebra.LinearDisjoint.mulMap H
  let j : ↥(k'.toSubalgebra ⊔ (IsScalarTower.toAlgHom ℚ ↥K₀ DworkFamily.St.Qb).range) → ↥(K₀ ⊔ k') :=
    fun y => ⟨y.1, (mem_sup_iff K₀ k' y.1).2 y.2⟩
  have key : ∀ t, p (j (e t)) = p' (j (e t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      have : j (e 0) = 0 := Subtype.ext (by simp [j])
      rw [this, map_zero, map_zero]
    | tmul a b =>
      obtain ⟨z, hz⟩ := b.2
      have : j (e (a ⊗ₜ[ℚ] b)) = (⟨a.1, le_sup_right (α := Fld) a.2⟩ : ↥(K₀ ⊔ k')) *
          ⟨z.1, le_sup_left (α := Fld) z.2⟩ := by
        apply Subtype.ext
        change (a : DworkFamily.St.Qb) * (b : DworkFamily.St.Qb) = (a : DworkFamily.St.Qb) * (z : DworkFamily.St.Qb)
        rw [← hz]; rfl
      rw [this, map_mul, map_mul, h1 ⟨a.1, a.2⟩, h2 z]
    | add s t hs ht =>
      have : j (e (s + t)) = j (e s) + j (e t) := Subtype.ext (by simp [j])
      rw [this, map_add, map_add, hs, ht]
  ext x
  obtain ⟨t, ht⟩ := e.surjective (ιT K₀ k' x)
  have : x = j (e t) := Subtype.ext (by rw [ht]; rfl)
  rw [this]
  exact key t

def linearDisjointDecomposition (H : k'.LinearDisjoint K₀) : Dec ℚ k' K₀ where
  r := 1
  M := fun _ => K₀ ⊔ k'
  nf := fun _ => inferInstance
  a₁ := fun _ => ArtinGalois.alg (le_sup_right : k' ≤ K₀ ⊔ k')
  a₂ := fun _ => ArtinGalois.alg (le_sup_left : K₀ ≤ K₀ ⊔ k')
  comm := fun _ _ => Subtype.ext rfl
  univ := fun N _ σ₁ σ₂ hσ => by
    obtain ⟨p, hp1, hp2⟩ := exists_lift K₀ k' H N σ₁ σ₂ hσ
    refine ⟨⟨0, p⟩, ⟨RingHom.ext hp1, RingHom.ext hp2⟩, ?_⟩
    rintro ⟨i, p'⟩ ⟨h1, h2⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have e := lift_unique K₀ k' H N p' p (fun y => (DFunLike.congr_fun h1 y).trans (hp1 y).symm)
      (fun z => (DFunLike.congr_fun h2 z).trans (hp2 z).symm)
    rw [e]

theorem mackey_one (hMk : Mackey) (H : k'.LinearDisjoint K₀) (b : Dat k') :
    EqAtAlmostAllPlaces (res K₀ (ind ℚ b)) (letI := ArtinGalois.alg (le_sup_right : k' ≤ K₀ ⊔ k')
      letI := ArtinGalois.alg (le_sup_left : K₀ ≤ K₀ ⊔ k'); ind K₀ (res ↥(K₀ ⊔ k') b)) := by
  have := (hMk ℚ k' K₀).2 (linearDisjointDecomposition K₀ k' H) b
  convert this using 1
  exact (Fin.sum_univ_one (fun _ : Fin 1 => _)).symm

end dec
end ArtinGaloisProofs.WeakInductionTransitivity

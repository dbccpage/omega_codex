import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.AdelicRingHomUniqueness
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FactorPermutationIntertwines
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

lemma thetaGL_apply_thetaGL {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (X : GL n R) : inverseTransposeHom₄ (inverseTransposeHom₄ X) = X :=
  Units.ext (Matrix.transpose_transpose _)

lemma map_thetaGL {n : Type} [Fintype n] [DecidableEq n] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (X : GL n R) :
    Matrix.GeneralLinearGroup.map f (inverseTransposeHom₄ X) = inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map f X) := by
  apply Units.ext
  show (Matrix.transpose (X⁻¹).val).map f = ((Matrix.GeneralLinearGroup.map f X)⁻¹).val.transpose
  rw [← map_inv, Matrix.transpose_map]
  rfl

lemma map_map' {n : Type} [Fintype n] [DecidableEq n] {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : S →+* T) (g : R →+* S) (X : GL n R) :
    Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.map g X) = Matrix.GeneralLinearGroup.map (f.comp g) X := by
  apply Units.ext
  show (X.val.map g).map f = X.val.map (f.comp g)
  rw [Matrix.map_map]; rfl

lemma three {B : Base} (σ1 σ2 σ3 : B.E →+* Ql B.p) (h12 : σ1 ≠ σ2) : σ3 = σ1 ∨ σ3 = σ2 := by
  have hc : Fintype.card (B.E →ₐ[ℚ] Ql B.p) = 2 := by rw [AlgHom.card]; exact B.dE
  have inj : ∀ σ τ : B.E →+* Ql B.p, σ.toRatAlgHom = τ.toRatAlgHom → σ = τ := fun σ τ h => by
    ext x; exact DFunLike.congr_fun h x
  by_contra h
  rw [not_or] at h
  let f : Fin 3 → (B.E →ₐ[ℚ] Ql B.p) := ![σ1.toRatAlgHom, σ2.toRatAlgHom, σ3.toRatAlgHom]
  have hf : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp only [f] at hxy <;> first
      | rfl
      | exact absurd (inj _ _ hxy) h12
      | exact absurd (inj _ _ hxy).symm h12
      | exact absurd (inj _ _ hxy) h.1
      | exact absurd (inj _ _ hxy).symm h.1
      | exact absurd (inj _ _ hxy) h.2
      | exact absurd (inj _ _ hxy).symm h.2
  have := Fintype.card_le_of_injective f hf
  rw [hc] at this
  simp at this

def AdExtP {B : Base} (D : Datum B) (γ : AbsGaloisRat) (hγ : GalK D γ) (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) : Prop :=
  (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) ∧ Continuous a

variable {B : Base} {D : Datum B}

lemma up_iff' (k : Fac D) : k.Up ↔ rs D.hEK k.res = B.jp.comp (algebraMap B.E Qb) :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

lemma up_iff (γ : AbsGaloisRat) (hγ : GalK D γ) (i j : Fac D) (hij : j.res = i.res.comp (gRes D γ hγ)) :
    j.Up ↔ (i.Up ↔ FixesBaseFieldPointwise (B := B) γ) := by
  rw [up_iff' j, up_iff' i]
  have hj : ∀ x : B.E, rs D.hEK j.res x = i.res ⟨γ (x : Qb), hγ.2 _ (D.hEK x.2)⟩ := fun x => by rw [hij]; rfl
  have hi : ∀ x : B.E, rs D.hEK i.res x = i.res ⟨(x : Qb), D.hEK x.2⟩ := fun x => rfl
  by_cases hT : FixesBaseFieldPointwise (B := B) γ
  · have : rs D.hEK j.res = rs D.hEK i.res := by
      ext x; rw [hj, hi]; congr 1; exact Subtype.ext (hT _ x.2)
    rw [this]; simp [hT]
  · have hne : rs D.hEK j.res ≠ rs D.hEK i.res := by
      intro h
      apply hT
      intro x hx
      have h1 := DFunLike.congr_fun h ⟨x, hx⟩
      rw [hj, hi] at h1
      exact congrArg Subtype.val (i.res.injective h1)
    rcases three (rs D.hEK j.res) (rs D.hEK i.res) (B.jp.comp (algebraMap B.E Qb)) hne with h | h
    · rw [← h]; simp [hT]; rw [h]; exact fun e => hne e.symm
    · rw [← h]; simp [hT]; rw [h]; exact hne

def Phi (i : Fac D) : FiniteAdeleRing (𝓞 D.K) D.K →+* Ql B.p :=
  i.2.1.comp (RestrictedProduct.evalRingHom _ i.1.1)

lemma factorComponent_pPart (i : Fac D) (u : FiniteAdelicGL₁₁ D) :
    embeddingFactorHom D i (pPart D u) = if i.Up then Matrix.GeneralLinearGroup.map (Phi i) u
      else inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (Phi i) u) := by
  unfold embeddingFactorHom
  split_ifs
  · exact map_map' _ _ u
  · exact congrArg inverseTransposeHom₄ (map_map' _ _ u)

lemma gA_eq_ite (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (γ : AbsGaloisRat) (v : FiniteAdelicGL₁₁ D) :
    gA D a γ v = if FixesBaseFieldPointwise (B := B) γ then Matrix.GeneralLinearGroup.map (a : _ →+* _) v
      else inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (a : _ →+* _) v) := by
  unfold gA
  split_ifs <;> rfl

lemma Phi_comp (γ : AbsGaloisRat) (hγ : GalK D γ) (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (ha : AdExtP D γ hγ a) (i j : Fac D) (hij : j.res = i.res.comp (gRes D γ hγ)) :
    (Phi i).comp (a : _ →+* _) = Phi j := by
  apply ringHom_eq
  · exact (i.2.2.comp (RestrictedProduct.continuous_eval _)).comp ha.2
  · exact j.2.2.comp (RestrictedProduct.continuous_eval _)
  · intro x
    show i.2.1 ((a (algebraMap D.K (FiniteAdeleRing (𝓞 D.K) D.K) x)) i.1.1) = j.2.1 ((algebraMap D.K (FiniteAdeleRing (𝓞 D.K) D.K) x) j.1.1)
    rw [ha.1 x]
    exact (DFunLike.congr_fun hij x).symm

lemma fac_eq (γ : AbsGaloisRat) (hγ : GalK D γ) (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (ha : AdExtP D γ hγ a) (i j : Fac D) (hij : j.res = i.res.comp (gRes D γ hγ)) (v : FiniteAdelicGL₁₁ D) :
    embeddingFactorHom D j (pPart D v) = embeddingFactorHom D i (pPart D (gA D a γ v)) := by
  have hup := up_iff γ hγ i j hij
  have hc := Phi_comp γ hγ a ha i j hij
  rw [factorComponent_pPart, factorComponent_pPart, gA_eq_ite]
  by_cases hT : FixesBaseFieldPointwise (B := B) γ <;> by_cases hi : i.Up <;>
    simp [hup, hT, hi, map_thetaGL, thetaGL_apply_thetaGL, map_map', hc]

end ArtinGaloisProofs.FactorPermutationIntertwines

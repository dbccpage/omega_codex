import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperators
set_option autoImplicit false
open NumberField IsDedekindDomain ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.GaloisActionFiniteOrder

theorem gRes_finOrder {B : Base} (D : Datum B) (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : D.K, (gRes D γ hγ)^[k] x = x := by
  let f : D.K →ₐ[ℚ] D.K := (gRes D γ hγ).toRatAlgHom
  let e : D.K ≃ₐ[ℚ] D.K := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  have he : ∀ x, e x = gRes D γ hγ x := fun x => rfl
  have hfin : IsOfFinOrder e := isOfFinOrder_of_finite e
  refine ⟨orderOf e, hfin.orderOf_pos, fun x => ?_⟩
  have key : ∀ n : ℕ, (e ^ n) x = (gRes D γ hγ)^[n] x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, Function.iterate_succ_apply', he]
  rw [← key, pow_orderOf_eq_one]
  rfl

theorem ad_finOrder {B : Base} (D : Datum B) (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ)
    (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (ha : AdExt D γ hγ a) :
    ∃ k : ℕ, 0 < k ∧ (⇑a)^[k] = id := by
  obtain ⟨k, hk, hx⟩ := gRes_finOrder D γ hγ
  refine ⟨k, hk, ?_⟩
  have step : ∀ n : ℕ, ∀ x : D.K, (⇑a)^[n] (algebraMap D.K _ x) = algebraMap D.K _ ((gRes D γ hγ)^[n] x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply', ih, ha.1, ← Function.iterate_succ_apply' (gRes D γ hγ)]
  refine (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := D.K)).equalizer (ha.2.iterate k) continuous_id (funext fun x => ?_)
  simp only [Function.comp_apply, id]
  rw [step, hx]

theorem thetaGL_thetaGL {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (X : GL n R) :
    inverseTransposeHom₄ (inverseTransposeHom₄ X) = X := by
  exact Units.ext rfl

theorem thetaGL_map {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (f : R →+* R) (X : GL n R) :
    inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map f X) = Matrix.GeneralLinearGroup.map f (inverseTransposeHom₄ X) := by
  refine Units.ext ?_
  show ((Matrix.GeneralLinearGroup.map f X)⁻¹).val.transpose = _
  rw [← map_inv]
  rfl

theorem gA_gA_val_apply {B : Base} (D : Datum B) (γ : DworkFamily.St.AbsGaloisRat)
    (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (u : FiniteAdelicGL₁₁ D) (i j : Fin D.N) :
    (gA D a γ (gA D a γ u)).val i j = a (a (u.val i j)) := by
  unfold gA
  split_ifs with h
  · rfl
  · simp only [MonoidHom.coe_comp, Function.comp_apply]
    rw [← thetaGL_map, thetaGL_thetaGL]
    rfl

theorem gA_iterate_two_iterate_val_apply {B : Base} (D : Datum B) (γ : DworkFamily.St.AbsGaloisRat)
    (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (n : ℕ) (u : FiniteAdelicGL₁₁ D) (i j : Fin D.N) :
    (((⇑(gA D a γ))^[2])^[n] u).val i j = ((⇑a)^[2])^[n] (u.val i j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' ((⇑a)^[2])]
    show (gA D a γ (gA D a γ _)).val i j = a (a _)
    rw [gA_gA_val_apply, ih]

end ArtinGaloisProofs.GaloisActionFiniteOrder

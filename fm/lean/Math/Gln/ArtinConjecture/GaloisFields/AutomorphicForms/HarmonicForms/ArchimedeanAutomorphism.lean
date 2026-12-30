import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicForms.AdeleCoordinate
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
namespace ArtinGaloisProofs.ArchimedeanAutomorphism
variable {B : Base} (D : Datum B)

theorem thGL_thGL {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (X : GL n R) : inverseTransposeHom₄ (inverseTransposeHom₄ X) = X := by
  refine Units.ext ?_
  show Matrix.transpose (Matrix.transpose X.val) = X.val
  exact Matrix.transpose_transpose _

open Matrix in
theorem thGL_neg_one {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] : inverseTransposeHom₄ (-1 : GL n R) = -1 := by
  refine Units.ext ?_
  show Matrix.transpose ((-1 : GL n R)⁻¹).val = _
  simp

theorem a_idem (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K) (Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D)
    (af : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (hAh : ∀ u, Ah u = if g ∈ DworkFamily.St.Gal B.E then Matrix.GeneralLinearGroup.map (af : _ →+* _) u
      else inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (af : _ →+* _) u))
    (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K)
    (hga : IsGamA D g gK Ah a) : a (e0 D) = e0 D := by
  let s : AdeleRing (𝓞 D.K) D.K := (1, -1)
  have hs : s * s = 1 := Prod.ext (one_mul 1) (by show (-1 : FiniteAdeleRing (𝓞 D.K) D.K) * -1 = 1; simp)
  let su : (AdeleRing (𝓞 D.K) D.K)ˣ := ⟨s, s, hs, hs⟩
  let h : RamanujanSelberg.G D.K D.N := Units.map (Matrix.scalar (Fin D.N)).toMonoidHom su
  have hv : ∀ i k, h.val i k = if i = k then s else 0 := fun i k => Matrix.diagonal_apply (fun _ => s) i k
  have hu : IsFinPartA D (-1) h := fun i k => by
    rw [hv, Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply]
    by_cases hik : i = k
    · rw [if_pos hik, if_pos hik, if_pos hik]
      exact ⟨rfl, rfl⟩
    · rw [if_neg hik, if_neg hik, if_neg hik, neg_zero]
      exact ⟨rfl, rfl⟩
  have hAh1 : Ah (-1) = -1 := by
    have : Matrix.GeneralLinearGroup.map (af : FiniteAdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K) (-1 : FiniteAdelicGL₁₁ D) = -1 := by
      ext i k : 2
      simp [Matrix.one_apply, apply_ite af]
    rw [hAh, this, thGL_neg_one, ite_self]
  have H := hga.2.2.2 _ _ hu
  rw [hAh1] at H
  have hp : 0 < D.N := by have := B.h7; show 0 < B.p; omega
  have H0 := H ⟨0, hp⟩ ⟨0, hp⟩
  have hval : (AhA D g a h).val ⟨0, hp⟩ ⟨0, hp⟩ = a s := by
    unfold ArtinGalois.HarmonicFormComparison.AhA
    split_ifs
    · show a (h.val _ _) = _
      rw [hv, if_pos rfl]
    · show a ((h⁻¹).val _ _) = _
      show a (Matrix.diagonal (fun _ => s) (⟨0, hp⟩ : Fin D.N) ⟨0, hp⟩) = _
      rw [Matrix.diagonal_apply_eq]
  rw [hval, Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq, if_pos rfl] at H0
  have has : a s = s := Prod.ext H0.1 H0.2
  have e2 : e0 D + e0 D = s + 1 :=
    Prod.ext rfl (show (0 : FiniteAdeleRing (𝓞 D.K) D.K) + 0 = -1 + 1 by simp)
  have e3 : a (e0 D) + a (e0 D) = e0 D + e0 D := by
    rw [← map_add, e2, map_add, map_one, has]
  have h2 : IsUnit (2 : AdeleRing (𝓞 D.K) D.K) := by
    have := (IsUnit.mk0 (2 : D.K) two_ne_zero).map (algebraMap D.K (AdeleRing (𝓞 D.K) D.K))
    rwa [map_ofNat] at this
  rw [← two_mul, ← two_mul] at e3
  exact h2.mul_left_cancel e3

theorem fin_one (g : DworkFamily.St.AbsGaloisRat) (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K)
    (he : a (e0 D) = e0 D) (h : RamanujanSelberg.G D.K D.N) (hh : ∀ i k, (h.val i k).2 = if i = k then 1 else 0)
    (i k : Fin D.N) : ((AhA D g a h).val i k).2 = if i = k then 1 else 0 := by
  let p2 : AdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K := RingHom.snd _ _
  have h0 : ∀ z : AdeleRing (𝓞 D.K) D.K, z.2 = 0 → (a z).2 = 0 := by
    intro z hz
    have e : z * e0 D = z := Prod.ext (mul_one z.1) ((mul_zero z.2).trans hz.symm)
    rw [← e, map_mul, he]
    exact mul_zero (a z).2
  have hm : Matrix.GeneralLinearGroup.map p2 (Matrix.GeneralLinearGroup.map (a : _ →+* _) h) = 1 := by
    ext i k : 2
    show (a (h.val i k)).2 = (1 : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) i k
    rw [Matrix.one_apply]
    by_cases hik : i = k
    · rw [if_pos hik]
      have : (h.val i k - 1).2 = 0 := by
        show (h.val i k).2 - 1 = 0
        rw [hh, if_pos hik, sub_self]
      have := h0 _ this
      rw [map_sub, map_one] at this
      exact sub_eq_zero.1 this
    · rw [if_neg hik]
      exact h0 _ (by rw [hh, if_neg hik])
  have key : Matrix.GeneralLinearGroup.map p2 (AhA D g a h) = 1 := by
    unfold ArtinGalois.HarmonicFormComparison.AhA
    split_ifs
    · exact hm
    · show Matrix.GeneralLinearGroup.map p2 (inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (a : _ →+* _) h)) = 1
      rw [← ArtinGaloisProofs.AdelicGaloisAction.thGL_map, hm, map_one]
  exact (congrArg (fun M : GL (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) => M.val i k) key).trans Matrix.one_apply

end ArtinGaloisProofs.ArchimedeanAutomorphism

open ArtinGaloisProofs.ArchimedeanAutomorphism in
theorem ArtinGalois.HarmonicFormComparison.infGam_holds : ArtinGalois.HarmonicFormComparison.InfGam := by
  unfold ArtinGalois.HarmonicFormComparison.InfGam
  intro B D j U V _ _ σ g α Ah J ψ hgd gK a hga k h hk
  obtain ⟨-, ⟨gK', af, -, -, -, hAh⟩, -⟩ := hgd
  have he := a_idem D g gK Ah af hAh a hga
  refine ⟨fin_one D g a he h hk.1, fun ι => ?_⟩
  have hm : Matrix.GeneralLinearGroup.map (co D ι) (Matrix.GeneralLinearGroup.map (a : _ →+* _) h) =
      Matrix.GeneralLinearGroup.map (co D (ι.comp gK)) h := by
    ext i k : 2
    exact co_trans D gK a hga.2.1 hga.2.2.1 he ι _
  have hP := phi_comp D j g gK hga.1 ι
  show twistedInfiniteCoordinate D j ι (AhA D g a h) = k (ι.comp gK)
  rw [← hk.2 (ι.comp gK)]
  unfold ArtinGalois.HarmonicFormComparison.twistedInfiniteCoordinate ArtinGalois.HarmonicFormComparison.AhA
  by_cases h1 : Phi D j ι <;> by_cases h2 : g ∈ DworkFamily.St.Gal B.E
  · rw [if_pos h1, if_pos h2, if_pos (hP.2 (iff_of_true h1 h2))]
    exact hm
  · rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 ((hP.1 hc).1 h1))]
    rw [MonoidHom.comp_apply, ← ArtinGaloisProofs.AdelicGaloisAction.thGL_map]
    exact congrArg _ hm
  · rw [if_neg h1, if_pos h2, if_neg (fun hc => h1 ((hP.1 hc).2 h2))]
    exact congrArg _ hm
  · rw [if_neg h1, if_neg h2, if_pos (hP.2 (iff_of_false h1 h2))]
    rw [MonoidHom.comp_apply, ← ArtinGaloisProofs.AdelicGaloisAction.thGL_map, thGL_thGL]
    exact hm

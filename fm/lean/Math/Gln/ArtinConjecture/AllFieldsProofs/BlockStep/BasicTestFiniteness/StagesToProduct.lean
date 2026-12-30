import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.BasicTestFiniteness
open CategoryTheory ArtinAllFields.OperatorCalculus

theorem rankAt_one_pi {I R : Type} {Λ : I → Type} [∀ i, CommRing (Λ i)] [CommRing R] (y : (∀ i, Λ i) →+* R)
    (Y : ∀ i, Cx (Λ i)) (u d : ∀ i, Λ i) (hu : IsUnit (y u)) (hd : IsUnit (y d)) {𝔞 : Ideal (∀ i, Λ i)} (fg : 𝔞.FG)
    (le : 𝔞 ≤ RingHom.ker y) {j : ℤ} {r : ℕ}
    (h : ∀ i, u i ≠ 0 → RankAt (Ideal.Quotient.mk (𝔞.map (Pi.evalRingHom Λ i))) (d i • 𝟙 (Y i)) j r) :
    RankAt y (𝟙 (pi Y)) j r := by
  obtain ⟨c, hc, a, b, s, t, m⟩ := rankAt_piMap (f := fun i => d i • 𝟙 (Y i)) hu fg le h
  refine ⟨c * d, by rw [map_mul]; exact hc.mul hd, a, b, s, t, ?_⟩
  have e : (piMap fun i => d i • 𝟙 (Y i)) = d • 𝟙 (pi Y) := by
    rw [piMap_smul, piMap_id]
  rw [e] at m
  convert m using 3
  rw [HomologicalComplex.smul_f_apply, mul_smul]

theorem ind_eq_one {I Λ : Type} {A : I → Type} [∀ i, CommRing (A i)] [CommRing Λ] [IsLocalRing Λ] {𝒰 : Ultrafilter I}
    {x : (∀ i, A i) →+* Λ} (hx : ArtinAllFields.Pat.IsLim 𝒰 x) {P : I → Prop} [DecidablePred P] (hP : ∀ᶠ i in 𝒰, P i) :
    x (fun i => if P i then 1 else 0) = 1 := by
  obtain ⟨r, g, -, hk⟩ := hx.ker
  have z : x (1 - fun i => if P i then 1 else 0) = 0 :=
    (hk _).2 fun _ => hP.mono fun i hi => by simp [hi]
  rw [map_sub, map_one, sub_eq_zero] at z
  exact z.symm

end ArtinAllFieldsProofs.BasicTestFiniteness

namespace ArtinAllFieldsProofs.BasicTestFiniteness
open CategoryTheory ArtinAllFields.OperatorCalculus

theorem rankAt_one_pi_ae {I R Λ' : Type} {Λ : I → Type} [∀ i, CommRing (Λ i)] [CommRing R] [CommRing Λ'] [IsLocalRing Λ']
    {𝒰 : Ultrafilter I} {x : (∀ i, Λ i) →+* Λ'} (hx : ArtinAllFields.Pat.IsLim 𝒰 x) (g : Λ' →+* R) (Y : ∀ i, Cx (Λ i)) (d : ∀ i, Λ i)
    (hd : IsUnit (g (x d))) {𝔞 : Ideal (∀ i, Λ i)} (fg : 𝔞.FG) (le : 𝔞 ≤ RingHom.ker (g.comp x)) {r : ℤ → ℕ}
    (h : ∀ᶠ i in 𝒰, ∀ j, RankAt (Ideal.Quotient.mk (𝔞.map (Pi.evalRingHom Λ i))) (d i • 𝟙 (Y i)) j (r j)) (j : ℤ) :
    RankAt (g.comp x) (𝟙 (pi Y)) j (r j) := by
  classical
  refine rankAt_one_pi (g.comp x) Y
    (fun i => if (∀ j, RankAt (Ideal.Quotient.mk (𝔞.map (Pi.evalRingHom Λ i))) (d i • 𝟙 (Y i)) j (r j)) then (1 : Λ i) else 0)
    d ?_ hd fg le fun i hi => ?_
  · rw [RingHom.comp_apply, ind_eq_one hx h, map_one]; exact isUnit_one
  · split_ifs at hi with hP
    · exact hP j
    · exact absurd rfl hi

end ArtinAllFieldsProofs.BasicTestFiniteness

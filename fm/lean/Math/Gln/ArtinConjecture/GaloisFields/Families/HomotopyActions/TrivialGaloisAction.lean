import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.TrivialActionAtLevel
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.LimitOverOpenIdeals
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisHomotopyTrivial
open ArtinGaloisProofs.CochainHomotopyLifting
variable {B : Base}

theorem global (hI : LiftIn) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hD : D.Neat)
    (hC : C.Spec2 W0) (g : DworkFamily.St.AbsGaloisRat) (hg : g ∈ DworkFamily.St.Gal D.K) (n : ℕ) : ChainHomotopic (C.d n) (C.opG n g) 1 := by
  have hc : IwasawaCompleteForOpenIdeals := hI.2.2.1
  have hF : OpenFin := hI.2.2.2
  obtain ⟨m, hm⟩ := C.bnd
  have := finite_sigma (b := C.rk n) (m := m) (hm n) (fun i => C.rk n (i + 1))
  let dA : ∀ 𝔞 : OpenIdealIndex D c n, MatrixDifferentials (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) := fun 𝔞 i => (C.d n i).map (Ideal.Quotient.mk 𝔞.1)
  obtain ⟨k, hk⟩ := limit hc hF (κ := (i : ℕ) × Fin (C.rk n i) × Fin (C.rk n (i + 1)))
    (fun 𝔞 x => ((C.opG n g 0 - 1).map (Ideal.Quotient.mk 𝔞.1) = (Matrix.of fun p q => x ⟨0, p, q⟩) * dA 𝔞 0) ∧
      ∀ i, (C.opG n g (i + 1) - 1).map (Ideal.Quotient.mk 𝔞.1) =
        dA 𝔞 i * (Matrix.of fun p q => x ⟨i, p, q⟩) + (Matrix.of fun p q => x ⟨i + 1, p, q⟩) * dA 𝔞 (i + 1))
    (by
      rintro 𝔞 𝔟 h x ⟨h1, h2⟩
      let f := Ideal.Quotient.factor h
      refine ⟨?_, fun i => ?_⟩
      · have := congrArg (fun M => Matrix.map M f) h1
        simp only [Matrix.map_mul, dA, map_factor, f] at this
        exact this
      · have := congrArg (fun M => Matrix.map M f) (h2 i)
        simp only [Matrix.map_add f (map_add f), Matrix.map_mul, dA, map_factor, f] at this
        exact this)
    (by
      intro 𝔞
      have hq := level hI D c W0 C hD hC g hg n 𝔞.1 𝔞.2
      obtain ⟨k, k0, ks⟩ := matrixHomotopic_congr (mh_mx_of_hq hq) (fun i => mx_toCCHom_apply _ _ i) mx_id_eq_one
      refine ⟨fun s => k s.1 s.2.1 s.2.2, ?_, fun i => ?_⟩
      · rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]; exact k0
      · rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]; exact ks i)
  refine ⟨fun i => Matrix.of fun p q => k ⟨i, p, q⟩, sep_mat hc _ _ fun 𝔞 => ?_, fun i => sep_mat hc _ _ fun 𝔞 => ?_⟩
  · rw [Matrix.map_mul]; exact (hk 𝔞).1
  · rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul]; exact (hk 𝔞).2 i

end ArtinGaloisProofs.GaloisHomotopyTrivial

theorem ArtinGalois.Fam.h0_trivial_galois_action_holds : ArtinGalois.Fam.GaloisSubgroupOfLift := by
  unfold ArtinGalois.Fam.GaloisSubgroupOfLift
  intro hI
  unfold ArtinGalois.Fam.ComplexGaloisSubgroupProperty
  intro B D c W0 C hD hC g hg n
  exact ArtinGaloisProofs.GaloisHomotopyTrivial.global hI D c W0 C hD.2 hC g hg n

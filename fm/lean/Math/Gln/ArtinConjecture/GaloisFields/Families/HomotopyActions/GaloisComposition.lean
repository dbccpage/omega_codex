import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.GaloisCompositionOpenIdeal
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisHomotopyComposition

theorem gmul (hI : LiftIn) (hPu : PermUniqEx) : ComplexGaloisMulProperty := by
  intro B D c W0 C hOK hC g g' h h' n
  have hh : GalK D (g * g') := galK_mul_of_galK h h'
  obtain ⟨m, hm⟩ := C.bnd
  have hc : IwasawaCompleteForOpenIdeals := hI.2.2.1
  have := finite_sigma (b := C.rk n) (m := m) (hm n) (fun i => C.rk n (i + 1))
  let d : ∀ 𝔞 : OpenIdealIndex D c n, MatrixDifferentials (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) := fun 𝔞 i => (C.d n i).map (Ideal.Quotient.mk 𝔞.1)
  let t : ∀ 𝔞 : OpenIdealIndex D c n, GradedMatrixMaps (C.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) :=
    fun 𝔞 i => (C.opG n (g * g') i).map (Ideal.Quotient.mk 𝔞.1)
  let t' : ∀ 𝔞 : OpenIdealIndex D c n, GradedMatrixMaps (C.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) :=
    fun 𝔞 i => (C.opG n g i).map (Ideal.Quotient.mk 𝔞.1) * (C.opG n g' i).map (Ideal.Quotient.mk 𝔞.1)
  let Ok : ∀ 𝔞 : OpenIdealIndex D c n, (∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n (i + 1))) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1)) → Prop :=
    fun 𝔞 h => (t 𝔞 0 - t' 𝔞 0 = h 0 * d 𝔞 0) ∧
      ∀ i, t 𝔞 (i + 1) - t' 𝔞 (i + 1) = d 𝔞 i * h i + h (i + 1) * d 𝔞 (i + 1)
  obtain ⟨s, hs⟩ := limit hc hI.2.2.2 (κ := (i : ℕ) × Fin (C.rk n i) × Fin (C.rk n (i + 1)))
    (fun 𝔞 x => Ok 𝔞 (fun i => Matrix.of fun p q => x ⟨i, p, q⟩))
    (by
      rintro 𝔞 𝔟 h x ⟨h1, h2⟩
      let f := Ideal.Quotient.factor h
      refine ⟨?_, fun i => ?_⟩
      · have := congrArg (fun M => Matrix.map M f) h1
        simp only [Matrix.map_mul, Matrix.map_sub f (map_sub f), d, t, t', map_factor, f] at this
        exact this
      · have := congrArg (fun M => Matrix.map M f) (h2 i)
        simp only [Matrix.map_mul, Matrix.map_add f (map_add f), Matrix.map_sub f (map_sub f), d, t, t',
          map_factor, f] at this
        exact this)
    (by
      intro 𝔞
      obtain ⟨k, k0, ks⟩ : MatrixHomotopic (d 𝔞) (d 𝔞) (t 𝔞) (t' 𝔞) :=
        matrixHomotopic_congr (mh_mx_of_hq (level1 hI hPu C hOK.2 hC n 𝔞.1 𝔞.2 g g' h h' hh)) (mx_opB_eq_map_opM C n 𝔞.1 _)
          (fun i => (matrixOfChainMap_comp _ _ i).trans (congrArg₂ (· * ·) (mx_opB_eq_map_opM C n 𝔞.1 _ i) (mx_opB_eq_map_opM C n 𝔞.1 _ i)))
      exact ⟨fun x => k x.1 x.2.1 x.2.2, k0, ks⟩)
  refine ⟨fun i => Matrix.of fun p q => s ⟨i, p, q⟩, ?_, fun i => ?_⟩
  · refine sep_mat hc _ _ fun 𝔞 => ?_
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
    exact (hs 𝔞).1
  · refine sep_mat hc _ _ fun 𝔞 => ?_
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]
    exact (hs 𝔞).2 i

end ArtinGaloisProofs.GaloisHomotopyComposition

theorem ArtinGalois.Fam.galoisMulOfPermUnique_holds : ArtinGalois.Fam.GaloisMulOfPermUnique := by
  unfold ArtinGalois.Fam.GaloisMulOfPermUnique
  exact fun h hP => ArtinGaloisProofs.GaloisHomotopyComposition.gmul h hP

import Gln.ArtinConjecture.GaloisFields.Families.HeckeActionOnComplexes.UnitHomotopyModIdeal
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeUnitHomotopy

theorem hone (hI : LiftIn) : ComplexHeckeOneProperty := by
  intro B D c W0 C hOK hC
  have h6 : LevelSubgroupOpenCompactAllBases := hI.1.1
  refine ⟨h0 h6, fun n => ?_⟩
  obtain ⟨m, hm⟩ := C.bnd
  have hc : IwasawaCompleteForOpenIdeals := hI.2.2.1
  have := finite_sigma (b := C.rk n) (m := m) (hm n) (fun i => C.rk n (i + 1))
  let d : ∀ 𝔞 : OpenIdealIndex D c n, MatrixDifferentials (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) := fun 𝔞 i => (C.d n i).map (Ideal.Quotient.mk 𝔞.1)
  let t : ∀ 𝔞 : OpenIdealIndex D c n, GradedMatrixMaps (C.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) :=
    fun 𝔞 i => (C.opH n (h0 h6) i).map (Ideal.Quotient.mk 𝔞.1)
  let Ok : ∀ 𝔞 : OpenIdealIndex D c n, (∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n (i + 1))) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1)) → Prop :=
    fun 𝔞 h => (t 𝔞 0 - 1 = h 0 * d 𝔞 0) ∧ ∀ i, t 𝔞 (i + 1) - 1 = d 𝔞 i * h i + h (i + 1) * d 𝔞 (i + 1)
  obtain ⟨s, hs⟩ := limit hc hI.2.2.2 (κ := (i : ℕ) × Fin (C.rk n i) × Fin (C.rk n (i + 1)))
    (fun 𝔞 x => Ok 𝔞 (fun i => Matrix.of fun p q => x ⟨i, p, q⟩))
    (by
      rintro 𝔞 𝔟 h x ⟨h1, h2⟩
      let f := Ideal.Quotient.factor h
      refine ⟨?_, fun i => ?_⟩
      · have := congrArg (fun M => Matrix.map M f) h1
        simp only [Matrix.map_mul, Matrix.map_sub f (map_sub f), Matrix.map_one f (map_zero f) (map_one f), d, t,
          map_factor, f] at this
        exact this
      · have := congrArg (fun M => Matrix.map M f) (h2 i)
        simp only [Matrix.map_mul, Matrix.map_add f (map_add f), Matrix.map_sub f (map_sub f),
          Matrix.map_one f (map_zero f) (map_one f), d, t, map_factor, f] at this
        exact this)
    (by
      intro 𝔞
      obtain ⟨k, k0, ks⟩ : MatrixHomotopic (d 𝔞) (d 𝔞) (t 𝔞) (fun _ => 1) :=
        matrixHomotopic_congr (mh_mx_of_hq (level1 hI C hOK.2 hC h6 n 𝔞.1 𝔞.2)) (mx_opB_eq_map_opM C n 𝔞.1 _) mx_id_eq_one
      exact ⟨fun x => k x.1 x.2.1 x.2.2, k0, ks⟩)
  refine ⟨fun i => Matrix.of fun p q => s ⟨i, p, q⟩, ?_, fun i => ?_⟩
  · refine sep_mat hc _ _ fun 𝔞 => ?_
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul]
    rw [show ((1 : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) 0) = 1 from rfl,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact (hs 𝔞).1
  · refine sep_mat hc _ _ fun 𝔞 => ?_
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul]
    rw [show ((1 : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) (i + 1)) = 1 from rfl,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact (hs 𝔞).2 i

end ArtinGaloisProofs.HeckeUnitHomotopy

theorem ArtinGalois.Fam.heckeOneOfLift_holds : ArtinGalois.Fam.HeckeOneOfLift := by
  unfold ArtinGalois.Fam.HeckeOneOfLift
  exact fun h => ArtinGaloisProofs.HeckeUnitHomotopy.hone h

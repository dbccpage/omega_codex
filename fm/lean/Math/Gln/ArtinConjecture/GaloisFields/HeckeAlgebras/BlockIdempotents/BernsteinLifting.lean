import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BlockIdempotents.ModuloOpenIdeal
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinBlockIdempotentAction

theorem chainMapMatrix_smul {A : Type} [CommRing A] {a b : ℕ → ℕ} {d : MatrixDifferentials a A} {hd : ∀ i, d (i + 1) * d i = 0} {d' : MatrixDifferentials b A}
    {hd' : ∀ i, d' (i + 1) * d' i = 0} (r : A) (φ : toCC a d hd ⟶ toCC b d' hd') (i : ℕ) :
    mx (r • φ) i = r • mx φ i := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [Matrix.smul_mulVec, matrixOfChainMap_mulVec, matrixOfChainMap_mulVec]
  rfl

theorem chainHomotopic_sq_pow_smul (hI : LiftIn) {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) (hD : D.Neat)
    (hC : C.Spec2 W0) (hh : RamifiedHeckeFunction D c W0) (k : ℕ) (hconv : ConvSq hh k) (n : ℕ) :
    ChainHomotopic (C.d n) (fun i => C.opH n hh i * C.opH n hh i) (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n hh i) := by
  obtain ⟨m, hm⟩ := C.bnd
  have hc : IwasawaCompleteForOpenIdeals := hI.2.2.1
  have := finite_sigma (b := C.rk n) (m := m) (hm n) (fun i => C.rk n (i + 1))
  let d : ∀ 𝔞 : OpenIdealIndex D c n, MatrixDifferentials (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) := fun 𝔞 i => (C.d n i).map (Ideal.Quotient.mk 𝔞.1)
  let u : ∀ 𝔞 : OpenIdealIndex D c n, GradedMatrixMaps (C.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) :=
    fun 𝔞 i => (C.opH n hh i).map (Ideal.Quotient.mk 𝔞.1) * (C.opH n hh i).map (Ideal.Quotient.mk 𝔞.1)
  let v : ∀ 𝔞 : OpenIdealIndex D c n, GradedMatrixMaps (C.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) :=
    fun 𝔞 i => (((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n hh i).map (Ideal.Quotient.mk 𝔞.1)
  let Ok : ∀ 𝔞 : OpenIdealIndex D c n, (∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n (i + 1))) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1)) → Prop :=
    fun 𝔞 h => (u 𝔞 0 - v 𝔞 0 = h 0 * d 𝔞 0) ∧ ∀ i, u 𝔞 (i + 1) - v 𝔞 (i + 1) = d 𝔞 i * h i + h (i + 1) * d 𝔞 (i + 1)
  obtain ⟨s, hs⟩ := limit hc hI.2.2.2 (κ := (i : ℕ) × Fin (C.rk n i) × Fin (C.rk n (i + 1)))
    (fun 𝔞 x => Ok 𝔞 (fun i => Matrix.of fun p q => x ⟨i, p, q⟩))
    (by
      rintro 𝔞 𝔟 h x ⟨h1, h2⟩
      let f := Ideal.Quotient.factor h
      refine ⟨?_, fun i => ?_⟩
      · have := congrArg (fun M => Matrix.map M f) h1
        simp only [Matrix.map_mul, Matrix.map_sub f (map_sub f), d, u, v, map_factor, f] at this
        exact this
      · have := congrArg (fun M => Matrix.map M f) (h2 i)
        simp only [Matrix.map_mul, Matrix.map_add f (map_add f), Matrix.map_sub f (map_sub f), d, u, v,
          map_factor, f] at this
        exact this)
    (by
      intro 𝔞
      obtain ⟨k', k0, ks⟩ : MatrixHomotopic (d 𝔞) (d 𝔞) (u 𝔞) (v 𝔞) :=
        matrixHomotopic_congr (mh_mx_of_hq (level1 hI C hD hC hh k hconv n 𝔞.1 𝔞.2))
          (fun i => (matrixOfChainMap_comp _ _ i).trans (by rw [mx_opB_eq_map_opM]; rfl))
          (fun i => (chainMapMatrix_smul _ _ i).trans (by
            rw [mx_opB_eq_map_opM]
            show _ = (((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n hh i).map (Ideal.Quotient.mk 𝔞.1)
            rw [Matrix.map_smul' _ _ _ (map_mul _), map_pow, map_natCast]
            rfl))
      exact ⟨fun x => k' x.1 x.2.1 x.2.2, k0, ks⟩)
  refine ⟨fun i => Matrix.of fun p q => s ⟨i, p, q⟩, ?_, fun i => ?_⟩
  · refine sep_mat hc _ _ fun 𝔞 => ?_
    simp only [Matrix.map_sub _ (map_sub _), Matrix.map_mul]
    exact (hs 𝔞).1
  · refine sep_mat hc _ _ fun 𝔞 => ?_
    simp only [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), Matrix.map_mul]
    exact (hs 𝔞).2 i

theorem H0_bern_of : LiftIn → MuZero → FormDim → SpecializedCohomologyLowDegrees → CmpHIn → BernLocIn → FormPartLocalHeckeAction → H0_bern := by
  intro hI hM hF h53 hC hB hL B D c W0 C hOK hS w hw φ0 hcu htor hic
  obtain ⟨hh, k, hconv, hat, hloc⟩ := hB B D c W0 hOK w hw φ0 hcu htor hic
  exact ⟨hh, k, fun n => chainHomotopic_sq_pow_smul hI C hOK.2 hS hh k hconv n, fun n χ φ f y hμ hform hsp hev hy =>
    act_iff hM hF h53 hC hL C hOK hS hw hh k hat hloc n χ φ f y hμ hform hsp hev hy⟩

end ArtinGaloisProofs.BernsteinBlockIdempotentAction

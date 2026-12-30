import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.BlockMatrix
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardSystems
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

section glob
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

def pw (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* w.adicCompletion k where
  toFun := fun a => a.2 w
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem cpt_val {N : ℕ} (w : RamanujanSelberg.Pl k) (Y : RamanujanSelberg.G k N) : (cpt w Y).val = Y.val.map (pw w) := rfl

theorem blk_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N r : ℕ) (A : Matrix (Fin r) (Fin r) R) :
    (blk N r A).map f = blk N r (A.map f) := by
  ext i j
  simp only [blk, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem unitri_map {R S : Type} [CommRing R] [Field S] (f : R →+* S) {N : ℕ} {U : Matrix (Fin N) (Fin N) R}
    (h1 : ∀ i, U i i = 1) (h0 : ∀ i j, j < i → U i j = 0) : ArtinGalois.KA.IsUpperUnitriangular₆ (U.map f) :=
  ⟨fun i => by simp [h1], fun i j hij => by simp [h0 i j hij]⟩

theorem det_unitri {R : Type} [CommRing R] {N : ℕ} {U : Matrix (Fin N) (Fin N) R}
    (h1 : ∀ i, U i i = 1) (h0 : ∀ i j, j < i → U i j = 0) : U.det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i j hij => h0 i j hij)]
  simp [h1]

theorem blockSwapMatrix_map {K : Type} [Field K] (f : k →+* K) (N r : ℕ) (h : 2 * r ≤ N) :
    (blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map f = blockSwapMatrix N r := by
  ext i j
  simp only [Matrix.map_apply, ArtinGaloisProofs.a12_l7n_exp7.blockSwapMatrix_apply₂ h]
  split_ifs <;> simp

theorem u0_val (N r : ℕ) (h : 2 * r ≤ N) :
    (GlobalChoices.un ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)))).val =
      (blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)) := by
  have hMM : (blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)) *
      (blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)) = 1 := by
    rw [← Matrix.map_mul, ArtinGaloisProofs.a12_l7n_exp7.blockSwapMatrix_mul_self h]; simp
  have hu : IsUnit ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k))) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by
      have hd : ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k))).det *
          ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k))).det = 1 := by
        rw [← Matrix.det_mul, hMM, Matrix.det_one]
      exact ⟨⟨_, _, hd, hd⟩, rfl⟩)
  unfold GlobalChoices.un; rw [dif_pos hu]; rfl

theorem norm_det_blockSwapMatrix {K : Type} [NormedField K] (N r : ℕ) (h : 2 * r ≤ N) :
    ‖(blockSwapMatrix N r : Matrix (Fin N) (Fin N) K).det‖ = 1 := by
  have h2 : (blockSwapMatrix N r : Matrix (Fin N) (Fin N) K).det * (blockSwapMatrix N r : Matrix (Fin N) (Fin N) K).det = 1 := by
    rw [← Matrix.det_mul, ArtinGaloisProofs.a12_l7n_exp7.blockSwapMatrix_mul_self h, Matrix.det_one]
  have h3 : ‖(blockSwapMatrix N r : Matrix (Fin N) (Fin N) K).det‖ * ‖(blockSwapMatrix N r : Matrix (Fin N) (Fin N) K).det‖ = 1 := by
    rw [← norm_mul, h2, norm_one]
  have h4 := norm_nonneg (blockSwapMatrix N r : Matrix (Fin N) (Fin N) K).det
  nlinarith [sq_nonneg (‖(blockSwapMatrix N r : Matrix (Fin N) (Fin N) K).det‖ - 1)]

theorem comp_minor_det (hC : ConjStd) {N r : ℕ} (h2 : 2 * r ≤ N) (hr : r ≤ N) (a : RamanujanSelberg.G k r)
    (U : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (h1 : ∀ i, U i i = 1) (h0 : ∀ i j, j < i → U i j = 0)
    (X : RamanujanSelberg.G k N) (hX : X.val = blk N r a.val * U) (w : RamanujanSelberg.Pl k) :
    ‖ArtinGalois.KA.lowMinor (cpt w (g.act (GlobalChoices.un ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)))) X)).val r hr‖ =
      localAbsDet a (conjOf w) ∧
    ‖(cpt w (g.act (GlobalChoices.un ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)))) X)).val.det‖ * localAbsDet a w =
      localAbsDet a (conjOf w) := by
  set u0 := GlobalChoices.un ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k))) with hu0
  set s := g.act u0 X with hs
  have hXs : X * s = u0 * g.bar X := by rw [hs]; unfold GlobalChoices.act; group
  have e := congrArg (fun Y => (cpt w Y).val) hXs
  simp only [map_mul, Units.val_mul] at e
  have eX : (cpt w X).val = blk N r ((cpt w a).val) * U.map (pw w) := by
    rw [cpt_val, hX, Matrix.map_mul, blk_map, cpt_val]
  have ebX : (cpt w (g.bar X)).val = blk N r (a.val.map ((pw w).comp g.c.toRingHom)) * U.map ((pw w).comp g.c.toRingHom) := by
    rw [cpt_val]
    change X.val.map ((pw w).comp g.c.toRingHom) = _
    rw [hX, Matrix.map_mul, blk_map]
  have eu0 : (cpt w u0).val = blockSwapMatrix N r := by
    rw [cpt_val, hu0, u0_val N r h2, Matrix.map_map]
    exact blockSwapMatrix_map ((pw w).comp (algebraMap k (RamanujanSelberg.Ad k))) N r h2
  rw [eX, ebX, eu0] at e
  have hUw := unitri_map (pw w) h1 h0
  have hUc := unitri_map ((pw w).comp g.c.toRingHom) h1 h0
  have hc := (hC k g.c g.hc).2
  have hdet' : (a.val.map ((pw w).comp g.c.toRingHom)).det = (pw w).comp g.c.toRingHom a.val.det := by
    rw [show a.val.map ((pw w).comp g.c.toRingHom) = ((pw w).comp g.c.toRingHom).mapMatrix a.val from rfl,
      ← RingHom.map_det]
  have hca : ‖pw w (g.c a.val.det)‖ = ‖pw (conjOf w) a.val.det‖ := hc _ _
  have hdc : pw (conjOf w) a.val.det = (cpt (conjOf w) a).val.det := by
    rw [cpt_val, show a.val.map (pw (conjOf w)) = (pw (conjOf w)).mapMatrix a.val from rfl, ← RingHom.map_det]
  have hnorm' : ‖(a.val.map ((pw w).comp g.c.toRingHom)).det‖ = localAbsDet a (conjOf w) := by
    rw [hdet']; show ‖pw w (g.c a.val.det)‖ = _; rw [hca, hdc]; rfl
  constructor
  · have l1 := congrArg (fun Y => ArtinGalois.KA.lowMinor Y r hr) e
    rw [Matrix.mul_assoc, lowMinor_blk_mul h2 hr, lowMinor_unitri_left hUw] at l1
    rw [← Matrix.mul_assoc, lowMinor_unitri_right hUc, lowMinor_s0_blk h2 hr] at l1
    rw [l1, hnorm']
  · have d1 := congrArg Matrix.det e
    have u1 : (U.map (pw w)).det = 1 := det_unitri (U := U.map (pw w)) (fun i => by simp [h1]) (fun i j hij => by simp [h0 i j hij])
    have u2 : (U.map ((pw w).comp g.c.toRingHom)).det = 1 :=
      det_unitri (U := U.map ((pw w).comp g.c.toRingHom)) (fun i => by simp [h1]) (fun i j hij => by simp [h0 i j hij])
    simp only [Matrix.det_mul, det_blk hr, u1, u2, mul_one] at d1
    have d2 := congrArg norm d1
    simp only [norm_mul, norm_det_blockSwapMatrix N r h2, one_mul] at d2
    rw [← hnorm', ← d2]
    unfold localAbsDet
    ring
end glob
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures

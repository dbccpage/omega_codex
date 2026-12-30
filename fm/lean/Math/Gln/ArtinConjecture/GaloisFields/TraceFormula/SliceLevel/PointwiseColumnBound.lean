import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.LastRows
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.CramerBound
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.SliceInvariance
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

def ScaledConjugateMatrixAt (g : GlobalChoices k) (z : RamanujanSelberg.Ad k) (a : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : Matrix (Fin r) (Fin r) (w.adicCompletion k) :=
  of fun α β => adeleEvalAtPlace w (z * g.c (a.val α β))

theorem det_scaledConjugateMatrixAt (g : GlobalChoices k) (z : RamanujanSelberg.Ad k) (a : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) :
    (ScaledConjugateMatrixAt g z a w).det = adeleEvalAtPlace w (z ^ r * g.c a.val.det) := by
  have e : ScaledConjugateMatrixAt g z a w = adeleEvalAtPlace w z • (a.val.map g.c.toRingHom).map (adeleEvalAtPlace w) := by
    ext α β; simp [ScaledConjugateMatrixAt, map_mul]
  rw [e, det_smul, Fintype.card_fin,
    show ((a.val.map g.c.toRingHom).map (adeleEvalAtPlace w)).det = adeleEvalAtPlace w (a.val.map g.c.toRingHom).det from
      (RingHom.map_det _ _).symm,
    show (a.val.map g.c.toRingHom).det = g.c a.val.det from (RingHom.map_det g.c.toRingHom _).symm,
    map_mul, map_pow]

variable {g : GlobalChoices k}

theorem norm_mul_norm_conj_eq_one (hcs : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖) {z : RamanujanSelberg.Ad k} (hz : z * g.c z = 1)
    (w : RamanujanSelberg.Pl k) : ‖z.2 w‖ * ‖z.2 (conjOf w)‖ = 1 := by
  have := congrArg (adeleEvalAtPlace w) hz
  rw [map_mul, map_one] at this
  have h2 := congrArg norm this
  rw [norm_mul, norm_one] at h2
  change ‖z.2 w‖ * ‖(g.c z).2 w‖ = 1 at h2
  rwa [hcs] at h2

theorem norm_det_scaledConjugateMatrixAt (hcs : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖) (z : RamanujanSelberg.Ad k) (a : RamanujanSelberg.G k r)
    (w : RamanujanSelberg.Pl k) : ‖(ScaledConjugateMatrixAt g z a w).det‖ = ‖z.2 w‖ ^ r * ‖a.val.det.2 (conjOf w)‖ := by
  rw [det_scaledConjugateMatrixAt, map_mul, map_pow, norm_mul, norm_pow]
  change ‖z.2 w‖ ^ r * ‖(g.c a.val.det).2 w‖ = _
  rw [hcs]

theorem prod_det (hcs : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖) {z : RamanujanSelberg.Ad k}
    (hz : z * g.c z = 1) (a : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) :
    ‖(ScaledConjugateMatrixAt g z a w).det‖ * ‖(ScaledConjugateMatrixAt g z a (conjOf w)).det‖ = ‖a.val.det.2 w‖ * ‖a.val.det.2 (conjOf w)‖ := by
  rw [norm_det_scaledConjugateMatrixAt hcs, norm_det_scaledConjugateMatrixAt hcs, ArtinGaloisProofs.g1true.conjOf_conjOf]
  calc ‖z.2 w‖ ^ r * ‖a.val.det.2 (conjOf w)‖ * (‖z.2 (conjOf w)‖ ^ r * ‖a.val.det.2 w‖)
      = (‖z.2 w‖ * ‖z.2 (conjOf w)‖) ^ r * (‖a.val.det.2 w‖ * ‖a.val.det.2 (conjOf w)‖) := by ring
    _ = _ := by rw [norm_mul_norm_conj_eq_one hcs hz, one_pow, one_mul]

theorem det_ne (a : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : a.val.det.2 w ≠ 0 := by
  have hu : IsUnit a.val.det := (Matrix.isUnit_iff_isUnit_det _).1 a.isUnit
  exact ((hu.map (adeleEvalAtPlace w)).ne_zero : adeleEvalAtPlace w a.val.det ≠ 0)

theorem b_bound (hcs : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖)
    (hr : 2 * r ≤ N) (h1 : 1 ≤ r) (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k))
    {z : RamanujanSelberg.Ad k} (hz : z * g.c z = 1) (B : RamanujanSelberg.Pl k → ℝ) (hB0 : ∀ w, 0 ≤ B w)
    (hent : ∀ (w : RamanujanSelberg.Pl k) (α : Fin r) (j : Fin N), j.val ≤ r →
      ‖(z * (g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)))) (emb N r a * uB g N r b)).val
        ⟨N - r + α.val, by omega⟩ j).2 w‖ ≤ B w)
    (m : Fin r) (w : RamanujanSelberg.Pl k) :
    ‖(b.2 (zq hr h1 m)).2 (conjOf w)‖ * (‖a.val.det.2 w‖ * ‖a.val.det.2 (conjOf w)‖) ≤ B w ^ r * B (conjOf w) ^ r := by
  set s := g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)))) (emb N r a * uB g N r b) with hs
  have hA : ∀ (u : RamanujanSelberg.Pl k) (α β : Fin r), ScaledConjugateMatrixAt g z a u α β = (z * s.val ⟨N - r + α.val, by omega⟩ ⟨β.val, by omega⟩).2 u := by
    intro u α β
    rw [hs, last_rows hr a b α]
    have : ∑ m : Fin r, a.val α m * SliceUnipotentMatrix g N r b ⟨m.val, by omega⟩ ⟨β.val, by omega⟩ = a.val α β := by
      rw [Finset.sum_eq_single β (fun m _ hm => by
        rw [U_low _ (by simp only; omega), if_neg (fun e => hm (Fin.ext (by simpa using congrArg Fin.val e))), mul_zero])
        (by simp), U_low _ (by simp only; omega), if_pos rfl, mul_one]
    rw [this]; rfl
  have hAb : ∀ (u : RamanujanSelberg.Pl k) (α β : Fin r), ‖ScaledConjugateMatrixAt g z a u α β‖ ≤ B u := by
    intro u α β; rw [hA]; exact hent u α _ (by simp only; omega)
  set x : Fin r → w.adicCompletion k := fun m => (g.c (b.2 (zq hr h1 m))).2 w with hx
  set y : Fin r → w.adicCompletion k := fun α => (z * s.val ⟨N - r + α.val, by omega⟩ ⟨r, by omega⟩).2 w with hy
  have hxy : ScaledConjugateMatrixAt g z a w *ᵥ x = y := by
    funext α
    rw [hy, mulVec, dotProduct]
    simp only
    rw [hs, last_rows hr a b α]
    change _ = adeleEvalAtPlace w (z * g.c (∑ m : Fin r, a.val α m * SliceUnipotentMatrix g N r b ⟨m.val, by omega⟩ ⟨r, by omega⟩))
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [U_col hr b (by simp only; omega) (by simp only; omega)]
    show adeleEvalAtPlace w (z * g.c (a.val α m)) * adeleEvalAtPlace w (g.c (b.2 (zq hr h1 m))) =
      adeleEvalAtPlace w z * adeleEvalAtPlace w (g.c (a.val α m * b.2 (zq hr h1 m)))
    rw [map_mul g.c, map_mul, map_mul]
    ring
  have hP : 0 < ‖a.val.det.2 w‖ * ‖a.val.det.2 (conjOf w)‖ :=
    mul_pos (norm_pos_iff.2 (det_ne a w)) (norm_pos_iff.2 (det_ne a _))
  have hpd := prod_det hcs hz a w
  have hdet : (ScaledConjugateMatrixAt g z a w).det ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_mul] at hpd; linarith
  have hc := cramer_le (ScaledConjugateMatrixAt g z a w) x y hxy hdet (B w) (hB0 w) (hAb w) (fun α => hent w α _ (le_refl r)) m
  have hd2 : ‖(ScaledConjugateMatrixAt g z a (conjOf w)).det‖ ≤ B (conjOf w) ^ r := det_le _ _ (hB0 _) (hAb _)
  have hxm : ‖x m‖ = ‖(b.2 (zq hr h1 m)).2 (conjOf w)‖ := hcs _ _
  rw [← hxm, ← hpd]
  have hpos : 0 < ‖(ScaledConjugateMatrixAt g z a w).det‖ := norm_pos_iff.2 hdet
  rw [le_div_iff₀ hpos] at hc
  calc ‖x m‖ * (‖(ScaledConjugateMatrixAt g z a w).det‖ * ‖(ScaledConjugateMatrixAt g z a (conjOf w)).det‖)
      = (‖x m‖ * ‖(ScaledConjugateMatrixAt g z a w).det‖) * ‖(ScaledConjugateMatrixAt g z a (conjOf w)).det‖ := by ring
    _ ≤ B w ^ r * B (conjOf w) ^ r := mul_le_mul hc hd2 (norm_nonneg _) (pow_nonneg (hB0 w) r)

end ArtinGaloisProofs.SliceLevelBound

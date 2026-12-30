import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.ProductRegrouping
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {N r : ℕ}

theorem scaledConjugateMatrixAt_apply (hr : 2 * r ≤ N) (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) (z : RamanujanSelberg.Ad k)
    (u : RamanujanSelberg.Pl k) (α β : Fin r) :
    ScaledConjugateMatrixAt g z a u α β = (z * (g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)))) (emb N r a * uB g N r b)).val
      ⟨N - r + α.val, by omega⟩ ⟨β.val, by omega⟩).2 u := by
  rw [last_rows hr a b α]
  have : ∑ m : Fin r, a.val α m * SliceUnipotentMatrix g N r b ⟨m.val, by omega⟩ ⟨β.val, by omega⟩ = a.val α β := by
    rw [Finset.sum_eq_single β (fun m _ hm => by
      rw [U_low _ (by simp only; omega), if_neg (fun e => hm (Fin.ext (by simpa using congrArg Fin.val e))), mul_zero])
      (by simp), U_low _ (by simp only; omega), if_pos rfl, mul_one]
  rw [this]; rfl

theorem det_cpt (a : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : (cpt w a).val.det = a.val.det.2 w := by
  rw [show (cpt w a).val = a.val.map (adeleEvalAtPlace w) from rfl]
  exact (RingHom.map_det (adeleEvalAtPlace w) a.val).symm

theorem nat_snd (L : ℕ) (w : RamanujanSelberg.Pl k) : ((L : RamanujanSelberg.Ad k)).2 w = (L : w.adicCompletion k) := by
  change adeleEvalAtPlace w (L : RamanujanSelberg.Ad k) = _; exact map_natCast _ _

theorem norm_natCast_conj_place (hcs : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖) (L : ℕ) (u : RamanujanSelberg.Pl k) :
    ‖(L : (conjOf u).adicCompletion k)‖ = ‖(L : u.adicCompletion k)‖ := by
  have := hcs (L : RamanujanSelberg.Ad k) u
  rw [map_natCast, nat_snd, nat_snd] at this
  exact this.symm

def dd (Sd : Finset (RamanujanSelberg.Pl k)) (e n r : ℕ) (u : RamanujanSelberg.Pl k) : ℤ := if u ∈ Sd then (e : ℤ) * ((r : ℤ) - ((2 * n + 1 - r : ℕ) : ℤ)) else 0

def kap (v : (places k).V) : ℤ := if conjOf v.1 ≠ v.1 then 1 else 2

def SliceDeterminantExponent (Sd : Finset (RamanujanSelberg.Pl k)) (e n r : ℕ) (t : ValuationSlice k) (v : (places k).V) : ℤ :=
  r * (dd Sd e n r v.1 + dd Sd e n r (conjOf v.1)) + kap v * t v

theorem P_slice (a : RamanujanSelberg.G k r) (t : ValuationSlice k) (hsl : ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) (u : RamanujanSelberg.Pl k) :
    ‖a.val.det.2 u‖ * ‖a.val.det.2 (conjOf u)‖ = RamanujanSelberg.q u ^ (-(kap (vOf u) * t (vOf u))) := by
  have h := hsl (vOf u)
  unfold avF at h
  simp only [localAbsDet, det_cpt] at h
  rw [vOf_val', residueCard_representativePlace] at h
  have hsp : (places k).split (vOf u) = (conjOf (vv u) ≠ vv u) := rfl
  rw [hsp] at h
  have hP : ‖a.val.det.2 u‖ * ‖a.val.det.2 (conjOf u)‖ = ‖a.val.det.2 (vv u)‖ * ‖a.val.det.2 (conjOf (vv u))‖ := by
    rcases eq_representativePlace_or_conj u with hu | hu
    · rw [← hu]
    · conv_lhs => rw [hu, ArtinGaloisProofs.g1true.conjOf_conjOf]
      rw [mul_comm]
  rw [hP]
  have hk : kap (vOf u) = if conjOf (vv u) ≠ vv u then 1 else 2 := rfl
  rw [hk]
  by_cases hs : conjOf (vv u) ≠ vv u
  · rw [if_pos hs] at h; rw [if_pos hs, one_mul, h]
  · rw [if_neg hs] at h
    rw [if_neg hs]
    have hs' : conjOf (vv u) = vv u := not_not.1 hs
    rw [hs', h, ← zpow_add₀ (q_pos' u).ne']
    congr 1; ring

end ArtinGaloisProofs.SliceLevelBound

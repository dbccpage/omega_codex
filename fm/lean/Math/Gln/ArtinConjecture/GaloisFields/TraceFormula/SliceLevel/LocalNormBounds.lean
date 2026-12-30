import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.DeterminantOnSlice
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k}

theorem dd_add_dd_conjOf_eq (Sd : Finset (RamanujanSelberg.Pl k)) (e n r : ℕ) (u : RamanujanSelberg.Pl k) :
    dd Sd e n r u + dd Sd e n r (conjOf u) = dd Sd e n r (vOf u).1 + dd Sd e n r (conjOf (vOf u).1) := by
  rw [vOf_val']
  rcases eq_representativePlace_or_conj u with h | h
  · rw [← h]
  · conv_lhs => rw [h, ArtinGaloisProofs.g1true.conjOf_conjOf]
    ring

theorem point_facts (hcs : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖)
    (Sd : Finset (RamanujanSelberg.Pl k)) (e n r : ℕ) (hr : 2 * r ≤ 2 * n + 1) (h1 : 1 ≤ r) (L₀ : ℕ) (hL : 0 < L₀) (t : ValuationSlice k)
    (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k))
    (hsl : ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) (z : RamanujanSelberg.Ad k) (hz : z * g.c z = 1)
    (hbd : ∀ (w : RamanujanSelberg.Pl k) (a' b' : Fin (2 * n + 1)),
      ‖(L₀ : w.adicCompletion k) * (z * (g.act (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) r).map (algebraMap k (RamanujanSelberg.Ad k))))
        (emb (2 * n + 1) r a * uB g (2 * n + 1) r b)).val a' b').2 w‖ ≤
        if w ∈ Sd then RamanujanSelberg.q w ^ ((e : ℝ) * ((b'.val : ℝ) - a'.val)) else 1) :
    (∀ (m : Fin r) (u : RamanujanSelberg.Pl k), ‖((L₀ ^ (2 * r) : ℕ) : u.adicCompletion k) * (b.2 (zq hr h1 m)).2 u‖ ≤
      RamanujanSelberg.q u ^ SliceDeterminantExponent Sd e n r t (vOf u)) ∧
    (∀ u : RamanujanSelberg.Pl k, ‖(L₀ : u.adicCompletion k)‖ ^ (2 * r) ≤ RamanujanSelberg.q u ^ SliceDeterminantExponent Sd e n r t (vOf u)) := by
  set s := g.act (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) r).map (algebraMap k (RamanujanSelberg.Ad k)))) (emb (2 * n + 1) r a * uB g (2 * n + 1) r b)
    with hs
  have hlpos : ∀ u : RamanujanSelberg.Pl k, 0 < ‖(L₀ : u.adicCompletion k)‖ := fun u => norm_pos_iff.2 (Nat.cast_ne_zero.2 hL.ne')
  set B : RamanujanSelberg.Pl k → ℝ := fun u => RamanujanSelberg.q u ^ dd Sd e n r u / ‖(L₀ : u.adicCompletion k)‖ with hB
  have hB0 : ∀ u, 0 ≤ B u := fun u => div_nonneg (zpow_nonneg (q_pos' u).le _) (hlpos u).le
  have hent : ∀ (w : RamanujanSelberg.Pl k) (α : Fin r) (j : Fin (2 * n + 1)), j.val ≤ r →
      ‖(z * s.val ⟨2 * n + 1 - r + α.val, by omega⟩ j).2 w‖ ≤ B w := by
    intro w α j hj
    have h0 := hbd w ⟨2 * n + 1 - r + α.val, by omega⟩ j
    rw [norm_mul] at h0
    rw [hB, le_div_iff₀ (hlpos w), mul_comm]
    refine h0.trans ?_
    unfold dd
    split_ifs with hw
    · rw [← Real.rpow_intCast]
      apply Real.rpow_le_rpow_of_exponent_le (q_one' w)
      have hα := α.2
      have hn : ((2 * n + 1 - r : ℕ) : ℝ) = 2 * n + 1 - r := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hn' : ((2 * n + 1 - r + α.val : ℕ) : ℝ) = 2 * n + 1 - r + α.val := by
        rw [Nat.cast_add, hn]
      simp only [Fin.val_mk]
      rw [hn']
      push_cast
      rw [hn]
      have hjr : (j.val : ℝ) ≤ r := by exact_mod_cast hj
      have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
      nlinarith [mul_le_mul_of_nonneg_left (show (j.val : ℝ) - (2 * n + 1 - r + α.val) ≤ r - (2 * n + 1 - r) by
        have : (0 : ℝ) ≤ α.val := Nat.cast_nonneg _
        linarith) he]
    · rw [zpow_zero]
  have hnc : ∀ u : RamanujanSelberg.Pl k, ‖(L₀ : (conjOf u).adicCompletion k)‖ = ‖(L₀ : u.adicCompletion k)‖ := norm_natCast_conj_place hcs L₀
  have hBB : ∀ u : RamanujanSelberg.Pl k, B u ^ r * B (conjOf u) ^ r =
      RamanujanSelberg.q u ^ ((r : ℤ) * (dd Sd e n r u + dd Sd e n r (conjOf u))) / ‖(L₀ : u.adicCompletion k)‖ ^ (2 * r) := by
    intro u
    simp only [hB]
    rw [div_pow, div_pow, hnc, q_conj, ← zpow_natCast (RamanujanSelberg.q u ^ dd Sd e n r u),
      ← zpow_natCast (RamanujanSelberg.q u ^ dd Sd e n r (conjOf u)), ← _root_.zpow_mul, ← _root_.zpow_mul, div_mul_div_comm,
      ← zpow_add₀ (q_pos' u).ne', ← pow_add]
    congr 2
    · ring
    · ring
  have hX : ∀ u : RamanujanSelberg.Pl k, SliceDeterminantExponent Sd e n r t (vOf u) =
      (r : ℤ) * (dd Sd e n r u + dd Sd e n r (conjOf u)) + kap (vOf u) * t (vOf u) := by
    intro u; unfold SliceDeterminantExponent; rw [dd_add_dd_conjOf_eq Sd e n r u]
  have hqne : ∀ u : RamanujanSelberg.Pl k, RamanujanSelberg.q u ≠ 0 := fun u => (q_pos' u).ne'
  refine ⟨fun m u => ?_, fun u => ?_⟩
  · have hb := b_bound hcs hr h1 a b hz B hB0 hent m (conjOf u)
    rw [ArtinGaloisProofs.g1true.conjOf_conjOf, mul_comm (‖a.val.det.2 (conjOf u)‖), P_slice a t hsl u, mul_comm (B (conjOf u) ^ r),
      hBB u] at hb
    rw [norm_mul, Nat.cast_pow, norm_pow, hX u, zpow_add₀ (hqne u)]
    have hl := pow_pos (hlpos u) (2 * r)
    have hq := zpow_pos (q_pos' u) (kap (vOf u) * t (vOf u))
    rw [_root_.zpow_neg, ← div_eq_mul_inv, div_le_div_iff₀ hq hl] at hb
    nlinarith [hb]
  · have hdu : ‖(ScaledConjugateMatrixAt g z a u).det‖ ≤ B u ^ r := det_le _ _ (hB0 u) (fun α β => by
      rw [scaledConjugateMatrixAt_apply hr a b z u α β]; exact hent u α _ (by simp only; omega))
    have hdc : ‖(ScaledConjugateMatrixAt g z a (conjOf u)).det‖ ≤ B (conjOf u) ^ r := det_le _ _ (hB0 _) (fun α β => by
      rw [scaledConjugateMatrixAt_apply hr a b z _ α β]; exact hent _ α _ (by simp only; omega))
    have hpd := prod_det hcs hz a u
    rw [P_slice a t hsl u] at hpd
    have h2 : RamanujanSelberg.q u ^ (-(kap (vOf u) * t (vOf u))) ≤ B u ^ r * B (conjOf u) ^ r := by
      rw [← hpd]; exact mul_le_mul hdu hdc (norm_nonneg _) (pow_nonneg (hB0 u) r)
    rw [hBB u] at h2
    rw [hX u, zpow_add₀ (hqne u)]
    have hl := pow_pos (hlpos u) (2 * r)
    have hq := zpow_pos (q_pos' u) (kap (vOf u) * t (vOf u))
    rw [_root_.zpow_neg, inv_eq_one_div, div_le_div_iff₀ hq hl, one_mul] at h2
    nlinarith [h2]

end ArtinGaloisProofs.SliceLevelBound

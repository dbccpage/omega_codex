import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.CasselmanShalikaValue
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodSum
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedPeriodSum
open ArtinGaloisProofs.KirillovFormSum ArtinGaloisProofs.IwasawaIntegralRightInvariant

theorem norm_f_le {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (z : x.K) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1)
    (a : x.K) (ha : ‖a‖ ≤ 1) : ‖e.f a‖ ≤ 1 := by
  have hc := e.cont.tendsto 0
  rw [map_zero] at hc
  obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhds_nhds.1 hc 1 one_pos
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ hz1
  have hfz : e.f z ≠ 0 := (map_ne_zero e.f).2 hz0
  have hpos : 0 < ‖e.f z‖ ^ N := pow_pos (norm_pos_iff.2 hfz) N
  have hb : ∀ n : ℕ, ‖e.f a‖ ^ n < (‖e.f z‖ ^ N)⁻¹ := fun n => by
    have h1 : dist (z ^ N * a ^ n) 0 < δ := by
      rw [dist_zero_right, norm_mul, norm_pow, norm_pow]
      calc ‖z‖ ^ N * ‖a‖ ^ n ≤ ‖z‖ ^ N * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) ha
        _ < δ := by rw [mul_one]; exact hN
    have h2 := hδ' h1
    rw [dist_zero_right, map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow] at h2
    calc ‖e.f a‖ ^ n = (‖e.f z‖ ^ N)⁻¹ * (‖e.f z‖ ^ N * ‖e.f a‖ ^ n) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ < (‖e.f z‖ ^ N)⁻¹ * 1 := by gcongr
      _ = (‖e.f z‖ ^ N)⁻¹ := mul_one _
  by_contra h
  push Not at h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖e.f z‖ ^ N)⁻¹ h
  exact lt_asymm (hb n) hn

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : ArtinGalois.EllipticWhittakerLocal.QL G) {m : ℕ}

theorem unif_small : (Q.Dy.ϖ : Q.y.K) ≠ 0 ∧ ‖(Q.Dy.ϖ : Q.y.K)‖ < 1 := by
  refine ⟨Q.Dy.ϖ.ne_zero, ?_⟩
  apply Valued.toNormedField.norm_lt_one_iff.2
  rw [show Valued.v (Q.Dy.ϖ : Q.y.K) = WithZero.exp (-1 : ℤ) from Q.Dy.unif, ← WithZero.exp_zero,
    WithZero.exp_lt_exp]
  norm_num

def upG : Q.y.G m →* Q.x.G m := Matrix.GeneralLinearGroup.map Q.e.f
theorem val_baseChangeGL (h : Q.y.G m) : (upG Q h).val = Q.up h.val := rfl

theorem ent_le (u : Q.y.G m) (hu : ∀ i j, ‖u.val i j‖ ≤ 1) (i j : Fin (m + 1)) :
    ‖(dG (upG Q u)).val i j‖ ≤ 1 := by
  have hn : ∀ c : Q.y.K, ‖c‖ ≤ 1 → ‖Q.e.f c‖ ≤ 1 := fun c hc =>
    norm_f_le Q.e _ (unif_small Q).1 (unif_small Q).2 c hc
  rw [val_diagExtendOneGL, val_baseChangeGL]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rw [diagExtendOne_last_last, norm_one]
    | cast j => rw [d1_lc, norm_zero]; exact zero_le_one
  | cast i =>
    induction j using Fin.lastCases with
    | last => rw [d1_cl, norm_zero]; exact zero_le_one
    | cast j => rw [d1_cc]; exact hn _ (hu i j)

theorem kInv_ev_d1_up {W : Q.x.G (m + 1) → ℂ} (hW : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.IsRightIntegralInvariant W) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.IsRightIntegralInvariant (fun h : Q.y.G m => LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 (Q.up h.val))) := by
  intro a u h1 h2
  show LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 (Q.up (a * u).val)) = LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 (Q.up a.val))
  rw [← val_baseChangeGL, ← val_baseChangeGL, ← val_diagExtendOneGL, ← val_diagExtendOneGL, ev_val, ev_val, map_mul, map_mul]
  refine hW _ _ (ent_le Q u h1) ?_
  rw [← map_inv, ← map_inv]
  exact ent_le Q _ h2

theorem ev_p (W : Q.x.G (m + 1) → ℂ) (M : Matrix (Fin m) (Fin m) Q.y.K) (hM : M.det ≠ 0) :
    LocalCorrespondence.ev (fun h : Q.y.G m => LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 (Q.up h.val))) M =
      LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 (Q.up M)) := by
  simp only [LocalCorrespondence.ev, dif_pos hM]
  rfl

theorem up_diag (a : Fin m → ℤ) :
    Q.up (diagonal fun i => ((Q.Dy.ϖ ^ a i : Q.y.Kˣ) : Q.y.K)) =
      diagonal fun i => (((Units.map (Q.e.f : Q.y.K →* Q.x.K) Q.Dy.ϖ) ^ a i : Q.x.Kˣ) : Q.x.K) := by
  rw [ArtinGalois.EllipticWhittakerLocal.QL.up, diagonal_map (map_zero _)]
  congr 1; funext i
  rw [← map_zpow]
  rfl

theorem residueCard_base_ne_zero : (Q.y.q : ℂ) ≠ 0 := by
  have : Q.y.q ≠ 0 := by
    show Ideal.absNorm Q.v.asIdeal ≠ 0
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Q.v.ne_bot
  exact_mod_cast this

theorem term2 (qy : ℕ) (hq : (qy : ℂ) ≠ 0) (α : Fin (m + 1) → ℂ) (hα : ∏ i, α i = 1) (e : Fin (m + 1) → ℤ)
    (b : {b : Fin m → ℕ // Antitone b}) :
    (∏ i : Fin m, (qy : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * torusIndexOfPartition e b i)) * CasselmanShalikaValue (qy ^ 2) α (ExtendByZeroExponent (torusIndexOfPartition e b) - e) =
      (qy : ℂ) ^ kap e * ((qy : ℂ) ^ (-(∑ i, (b.1 i : ℤ))) * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b.1) α) := by
  have hA : Antitone (fun j => ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b.1 j + -e (Fin.last m)) := fun i j h => by
    simpa using extendZero_antitone b.2 h
  have hs : ((Real.sqrt ((qy ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) = (qy : ℂ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
    push_cast; rfl
  rw [lam_g, CasselmanShalikaValue, if_pos hA, schurIntWeight_add _ _ _ (by rw [hα]; exact one_ne_zero), hα, _root_.one_zpow, one_mul, hs,
    prod_zpow_eq _ hq, ← mul_assoc, ← zpow_add₀ hq]
  have hx : (∑ i : Fin m, ((m : ℤ) - 1 - 2 * i.val) * torusIndexOfPartition e b i) +
      -(∑ i : Fin (m + 1), ((m : ℤ) - 2 * (i : ℤ)) * (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b.1 i + -e (Fin.last m))) =
      kap e + -(∑ i, (b.1 i : ℤ)) := expo e b.1
  rw [hx, zpow_add₀ hq, mul_assoc]

end ArtinGaloisProofs.UnramifiedPeriodSum

import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DepthRestriction.ReciprocityFactorisation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DepthRestriction.Compositum
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.ConductorUnique
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.InducedTraces
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.Galois
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.depthResZ

theorem nm_f_eq_pow_deg {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (a : x.K) : e.nm (e.f a) = a ^ e.deg := by
  letI := e.f.toAlgebra
  exact Algebra.norm_algebraMap a

theorem q1' (y : LocalCorrespondence.LF) : (1 : ℝ) < (y.q : ℝ) := ArtinGaloisProofs.NormCharacterOnUnits.q1 y

theorem unif_lt {y : LocalCorrespondence.LF} {ϖ : y.Kˣ} (h : RamanujanSelberg.Unif y.v ϖ) : ‖(ϖ : y.K)‖ < 1 := by
  rw [ArtinGaloisProofs.NormCharacterOnUnits.unif_norm h]; exact inv_lt_one_of_one_lt₀ (q1' y)

theorem pow_lt_one' {y : LocalCorrespondence.LF} {ϖ : y.Kˣ} (h : RamanujanSelberg.Unif y.v ϖ) {m : ℕ} (hm : 1 ≤ m) : ‖(ϖ : y.K) ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (unif_lt h) (by omega)

theorem norm_one_of_congr {y : LocalCorrespondence.LF} {ϖ : y.Kˣ} (h : RamanujanSelberg.Unif y.v ϖ) {m : ℕ} (hm : 1 ≤ m) {c : y.K}
    (hc : ArtinGalois.EllipticPrimeRank.Congr y ϖ m c) : ‖c‖ = 1 := by
  have h1 : ‖c - 1‖ < 1 := lt_of_le_of_lt hc (pow_lt_one' h hm)
  have : c = 1 + (c - 1) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h1.ne'), norm_one]
  exact max_eq_left h1.le

theorem deg_zero_of {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {y : LocalCorrespondence.LF} (w : y.W) (h : ‖((a y w : y.Kˣ) : y.K)‖ = 1) :
    LocalCorrespondence.LF.deg w = 0 := by
  have h2 := (ha y).2.1 w
  rw [h] at h2
  have hq := q1' y
  exact (zpow_right_injective₀ (zero_lt_one.trans hq) hq.ne') (h2.symm.trans (zpow_zero _).symm)

theorem f_unif_le {x y : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) {ϖx : x.Kˣ} {ϖy : y.Kˣ} (hx : RamanujanSelberg.Unif x.v ϖx)
    (hy : RamanujanSelberg.Unif y.v ϖy) : ‖j.f ϖx‖ ≤ ‖(ϖy : y.K)‖ := by
  rw [ArtinGaloisProofs.NormCharacterOnUnits.unif_norm hy]
  exact ArtinGaloisProofs.NormCharacterOnUnits.lt_one_le (ArtinGaloisProofs.NormCharacterOnUnits.f_lt (j := j) (unif_lt hx))

theorem f_depth {x y : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) (ϖ : x.Kˣ) (m : ℕ) {b : x.K} (hb : ‖b‖ ≤ ‖(ϖ : x.K) ^ m‖) :
    ‖j.f b‖ ≤ ‖j.f ϖ‖ ^ m := by
  have h0 : ((ϖ : x.K) ^ m) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have hs : ‖b / (ϖ : x.K) ^ m‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.2 h0)]; exact hb
  have : b = (ϖ : x.K) ^ m * (b / (ϖ : x.K) ^ m) := by field_simp
  rw [this, map_mul, map_pow, norm_mul, norm_pow]
  calc ‖j.f ϖ‖ ^ m * ‖j.f (b / (ϖ : x.K) ^ m)‖ ≤ ‖j.f ϖ‖ ^ m * 1 := by
        gcongr; exact ArtinGaloisProofs.NormCharacterOnUnits.f_le hs
    _ = ‖j.f ϖ‖ ^ m := mul_one _

theorem f_ge {x y : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) {b c : x.K} (hc : c ≠ 0) (h : ‖c‖ ≤ ‖b‖) : ‖j.f c‖ ≤ ‖j.f b‖ := by
  have hb : b ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact hc (norm_le_zero_iff.1 h)
  have hs : ‖c / b‖ ≤ 1 := by rw [norm_div, div_le_one (norm_pos_iff.2 hb)]; exact h
  have : c = b * (c / b) := by field_simp
  rw [this, map_mul, norm_mul]
  calc ‖j.f b‖ * ‖j.f (c / b)‖ ≤ ‖j.f b‖ * 1 := by gcongr; exact ArtinGaloisProofs.NormCharacterOnUnits.f_le hs
    _ = ‖j.f b‖ := mul_one _

theorem exists_l {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {M : LocalCorrespondence.LF} {ϖM : M.Kˣ} (hM : RamanujanSelberg.Unif M.v ϖM) {c : M.K}
    (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) : ∃ l : ℕ, ‖c‖ = ‖(ϖM : M.K) ^ l‖ := by
  obtain ⟨w, hw⟩ := (ha M).1 (Units.mk0 c hc0)
  have h2 := (ha M).2.1 w
  rw [hw, Units.val_mk0] at h2
  have hq := q1' M
  have hneg : LocalCorrespondence.LF.deg w < 0 := by
    by_contra hh
    push Not at hh
    have : (1 : ℝ) ≤ (M.q : ℝ) ^ LocalCorrespondence.LF.deg w := one_le_zpow₀ hq.le hh
    linarith
  refine ⟨(-LocalCorrespondence.LF.deg w).toNat, ?_⟩
  rw [h2, norm_pow, ArtinGaloisProofs.NormCharacterOnUnits.unif_norm hM, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
    ← zpow_neg, neg_neg]

end ArtinGaloisProofs.depthResZ

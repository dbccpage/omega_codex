import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FrobeniusEigenvalues
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.MonomialFamilySmallness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open LocalCorrespondence (lf WD)

theorem norm_extensionNorm_ne_one {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (he : e.deg ≠ 0) {b : y.K} (h0 : b ≠ 0) (hb : ‖b‖ ≠ 1) :
    ‖e.nm b‖ ≠ 1 := by
  letI := e.f.toAlgebra
  show ‖Algebra.norm x.K b‖ ≠ 1
  haveI : Module.Finite x.K y.K := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero he)
  haveI : ContinuousSMul x.K y.K := continuousSMul_of_algebraMap _ _ e.cont
  have hc : Continuous (fun b : y.K => Algebra.norm x.K b) := by
    simp only [Algebra.norm_eq_matrix_det (Module.finBasis x.K y.K)]
    exact ((Algebra.leftMulMatrix (Module.finBasis x.K y.K)).toLinearMap.continuous_of_finiteDimensional).matrix_det
  have key : ∀ d : y.K, ‖d‖ < 1 → ‖Algebra.norm x.K d‖ ≠ 1 := by
    intro d hd h1
    have h2 := (hc.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hd)
    have h3 := tendsto_norm.comp h2
    simp only [Function.comp_def, map_pow, norm_pow, h1, one_pow, Algebra.norm_zero, norm_zero] at h3
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h3)
  rcases lt_or_gt_of_ne hb with h | h
  · exact key b h
  · intro h1
    refine key b⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h) ?_
    have h4 : Algebra.norm x.K b * Algebra.norm x.K b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have h5 := congrArg norm h4
    rwa [norm_mul, h1, one_mul, norm_one] at h5

theorem im_deg_ne (h : LocalCorrespondence.LLC) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (he : e.deg ≠ 0) {w' : y.W} {w : x.W} (hi : e.Im w' w)
    (hd : LocalCorrespondence.LF.deg w' ≠ 0) : LocalCorrespondence.LF.deg w ≠ 0 := by
  obtain ⟨-, -, ⟨a, ε, r, hL⟩, -, -, -, hN⟩ := h
  have h1 := ((hN a ε r hL).2 x y e).1 w' w hi
  intro hw
  have h2 : ‖(a x w : x.K)‖ = 1 := by rw [(hL.1 x).2.1 w, hw, zpow_zero]
  have h3 : ‖(a y w' : y.K)‖ ≠ 1 := by
    rw [(hL.1 y).2.1 w']
    exact fun hh => hd ((zpow_eq_one_iff_right₀ (zero_le_one.trans (ArtinGaloisProofs.DegreeOneTowerBaseChange.q_gt y).le) (ArtinGaloisProofs.DegreeOneTowerBaseChange.q_gt y).ne').1 hh)
  rw [h1] at h2
  exact norm_extensionNorm_ne_one e he (Units.ne_zero _) h3 h2

theorem over_deg_ne {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {v : RamanujanSelberg.Pl F}
    (w : RamanujanSelberg.Pl K) (hw : w.under (𝓞 F) = v) (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) : e.deg ≠ 0 := by
  subst hw
  rw [(ArtinGaloisProofs.e_deg.deg_eq w e he).1]
  have := w.isPrime
  exact (Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)).ne'

theorem det_zpow {x : LocalCorrespondence.LF} {n : ℕ} (A : WD x n) (w : x.W) : (A.ρ w).det * (A.ρ w⁻¹).det = 1 := by
  rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]

theorem inertia_order {x : LocalCorrespondence.LF} {n : ℕ} (A : WD x n) {u : x.W} (hu : LocalCorrespondence.LF.deg u = 0) :
    ∃ N : ℕ, 0 < N ∧ A.ρ u ^ N = 1 := by
  obtain ⟨i, -, j, -, hne, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun i : ℕ => A.ρ u ^ i)
    (t := {B | ∃ w : x.W, LocalCorrespondence.LF.deg w = 0 ∧ A.ρ w = B})
    (fun i _ => ⟨u ^ (i : ℤ), by rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_zpow, hu, mul_zero], by rw [zpow_natCast, map_pow]⟩)
    (ArtinGaloisProofs.SmallParameterLocalFactorBounds.finite_inertia A)
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm he.symm (by omega)
  refine ⟨j - i, by omega, ?_⟩
  have hu' : IsUnit (A.ρ u ^ i) := ((Group.isUnit u).map A.ρ).pow i
  apply hu'.mul_left_cancel
  rw [← pow_add, Nat.add_sub_cancel' hij.le, mul_one]
  exact he.symm

theorem det_one_of_eig {x : LocalCorrespondence.LF} {n : ℕ} (A : WD x n) (hA : A.Irr) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (w : x.W)
    (hw : LocalCorrespondence.LF.deg w ≠ 0) (lam : ℂ) (hl : ‖lam‖ = 1) (a : Fin n → ℂ) (ha : a ≠ 0)
    (h : A.ρ w *ᵥ a = lam • a) : ∀ u, ‖(A.ρ u).det‖ = 1 := by
  wlog hneg : LocalCorrespondence.LF.deg w < 0 generalizing w lam
  · refine this w⁻¹ (by rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_inv]; omega) lam⁻¹ (by rw [norm_inv, hl, inv_one]) ?_
      (by rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_inv]; omega)
    have hl0 : lam ≠ 0 := fun hh => by rw [hh, norm_zero] at hl; exact zero_ne_one hl
    conv_rhs => rw [← Matrix.one_mulVec a, ← map_one A.ρ, ← inv_mul_cancel w, map_mul, ← Matrix.mulVec_mulVec, h,
      Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hl0, one_smul]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, LocalCorrespondence.LF.deg w = -(k : ℤ) := ⟨(-LocalCorrespondence.LF.deg w).toNat, by omega⟩
  obtain ⟨M, hM, s, hs⟩ := ArtinGaloisProofs.SmallParameterLocalFactorBounds.exists_scalar A hA Φ hΦ
  let u₀ : x.W := (Φ ^ ((M * k : ℕ) : ℤ))⁻¹ * w ^ (M : ℤ)
  have hu₀ : LocalCorrespondence.LF.deg u₀ = 0 := by
    simp only [u₀, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_inv, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_zpow, hΦ, hk]
    push_cast
    ring
  obtain ⟨N, hN, hN'⟩ := inertia_order A hu₀
  have hw' : A.ρ w ^ M = A.ρ Φ ^ (M * k) * A.ρ u₀ := by
    rw [← map_pow, ← map_pow, ← map_mul]
    congr 1
    simp only [u₀, zpow_natCast, mul_inv_cancel_left]
  rw [pow_mul, hs, smul_pow, one_pow, Matrix.smul_mul, one_mul] at hw'
  have h1 := ArtinGaloisProofs.SmallParameterLocalFactorBounds.pow_mulVec_eig h M
  rw [hw', Matrix.smul_mulVec] at h1
  have hl0 : lam ≠ 0 := fun hh => by rw [hh, norm_zero] at hl; exact zero_ne_one hl
  have hs0 : s ^ k ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h1
    exact smul_ne_zero (pow_ne_zero _ hl0) ha h1.symm
  have h2 : A.ρ u₀ *ᵥ a = ((s ^ k)⁻¹ * lam ^ M) • a := by
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  have h3 := ArtinGaloisProofs.SmallParameterLocalFactorBounds.pow_mulVec_eig h2 N
  rw [hN', Matrix.one_mulVec] at h3
  have h4 : ((s ^ k)⁻¹ * lam ^ M) ^ N = 1 := by
    by_contra hne
    have : (((s ^ k)⁻¹ * lam ^ M) ^ N - 1) • a = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
    exact ha ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne))
  have h5 : ‖s‖ = 1 := by
    have := congrArg norm h4
    rw [norm_pow, norm_one, norm_mul, norm_inv, norm_pow, norm_pow, hl, one_pow, mul_one] at this
    have h6 := (pow_eq_one_iff_of_nonneg (by positivity) hN.ne').1 this
    rw [inv_eq_one] at h6
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg s) (by omega)).1 h6
  have h7 : ‖(A.ρ Φ).det‖ = 1 := by
    have := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => ‖B.det‖) hs
    simp only [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one, norm_pow, h5, one_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM.ne').1 this
  intro u
  obtain ⟨N', hN1, hN2⟩ := inertia_order A (u := Φ ^ LocalCorrespondence.LF.deg u * u)
    (by rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_zpow, hΦ]; ring)
  have h8 : ‖(A.ρ (Φ ^ LocalCorrespondence.LF.deg u * u)).det‖ = 1 := by
    have := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => ‖B.det‖) hN2
    simp only [Matrix.det_pow, Matrix.det_one, norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN1.ne').1 this
  have hz : ∀ i : ℤ, ‖(A.ρ (Φ ^ i)).det‖ = 1 := by
    intro i
    obtain ⟨j, rfl | rfl⟩ := i.eq_nat_or_neg
    · rw [zpow_natCast, map_pow, Matrix.det_pow, norm_pow, h7, one_pow]
    · rw [zpow_neg, zpow_natCast]
      have := congrArg norm (det_zpow A (Φ ^ j))
      rw [norm_mul, norm_one, map_pow, Matrix.det_pow, norm_pow, h7, one_pow, one_mul] at this
      exact this
  rwa [map_mul, Matrix.det_mul, norm_mul, hz, one_mul] at h8

theorem char_det (hone : CompOne) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] {χ : RamanujanSelberg.Form F} {c : Fam F} (hn : χ.n = 1) (hc : OfForm r χ c)
    (v : RamanujanSelberg.Pl F) (w : (lf v).W) : ‖((c.fin v).ρ w).det‖ = 1 := by
  have h1 := ((hone a ε r hL) F χ c hn hc).1 v
  obtain ⟨C, hC⟩ := χ.cusp.bdd
  obtain ⟨g, hg⟩ := Function.ne_iff.1 χ.cusp.ne
  have key : ∀ w, ‖((c.fin v).ρ w).det‖ ≤ 1 := by
    intro w
    by_contra hlt
    have hp : ∀ k : ℕ, χ.φ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal χ.n (a (lf v) w)) ^ k) = ((c.fin v).ρ w).det ^ k * χ.φ g := by
      intro k
      induction k with
      | zero => simp
      | succ i ih => rw [pow_succ, ← mul_assoc, h1, ih, pow_succ]; ring
    have hpos : 0 < ‖χ.φ g‖ := norm_pos_iff.2 hg
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖χ.φ g‖) (not_le.1 hlt)
    have := hC (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal χ.n (a (lf v) w)) ^ k)
    rw [hp, norm_mul, norm_pow] at this
    rw [div_lt_iff₀ hpos] at hk
    exact absurd hk (not_lt.2 this)
  refine le_antisymm (key w) ?_
  have h2 := congrArg norm (det_zpow (c.fin v) w)
  rw [norm_mul, norm_one] at h2
  nlinarith [key w⁻¹, norm_nonneg ((c.fin v).ρ w).det]

theorem one_det {x : LocalCorrespondence.LF} {n : ℕ} (hn : n = 1) (c : WD x n) (w : x.W) (b : Fin n → ℂ) :
    c.ρ w *ᵥ b = (c.ρ w).det • b := by
  subst hn
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct, Matrix.det_fin_one]

end ArtinGaloisProofs.MonomialFamilySmallness

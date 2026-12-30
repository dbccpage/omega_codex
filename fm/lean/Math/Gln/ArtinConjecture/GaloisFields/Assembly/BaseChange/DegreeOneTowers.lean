import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.DegreeOneTowerBaseChange
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem norm_extension_norm_eq_one {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {b : y.K} (hb : ‖b‖ = 1) : ‖e.nm b‖ = 1 := by
  letI := e.f.toAlgebra
  show ‖Algebra.norm x.K b‖ = 1
  by_cases hfin : Module.Finite x.K y.K
  · haveI : ContinuousSMul x.K y.K := continuousSMul_of_algebraMap _ _ e.cont
    have hc : Continuous (fun b : y.K => Algebra.norm x.K b) := by
      simp only [Algebra.norm_eq_matrix_det (Module.finBasis x.K y.K)]
      exact ((Algebra.leftMulMatrix (Module.finBasis x.K y.K)).toLinearMap.continuous_of_finiteDimensional).matrix_det
    have hz : Algebra.norm x.K (0 : y.K) = 0 := Algebra.norm_zero
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := (0 : y.K))) 1 one_pos
    obtain ⟨c, hc0, hcδ⟩ := NormedField.exists_norm_lt y.K hδ
    have hcn : 0 < ‖Algebra.norm x.K c‖ := norm_pos_iff.2 (Algebra.norm_ne_zero_iff.2 (norm_pos_iff.1 hc0))
    have key : ∀ d : y.K, ‖d‖ = 1 → ‖Algebra.norm x.K d‖ ≤ 1 := by
      intro d hd1
      by_contra hlt
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖Algebra.norm x.K c‖) (not_le.1 hlt)
      have h2 := hd (x := d ^ k * c) (by rwa [dist_zero_right, norm_mul, norm_pow, hd1, one_pow, one_mul])
      simp only [hz, dist_zero_right, map_mul, map_pow, norm_mul, norm_pow] at h2
      rw [div_lt_iff₀ hcn] at hk
      exact absurd h2 (not_lt.2 hk.le)
    refine le_antisymm (key b hb) ?_
    have h3 := key b⁻¹ (by rw [norm_inv, hb, inv_one])
    have h0 : b ≠ 0 := fun h => by simp [h] at hb
    have h4 : Algebra.norm x.K b * Algebra.norm x.K b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have h5 := congrArg norm h4
    rw [norm_mul, norm_one] at h5
    nlinarith [norm_nonneg (Algebra.norm x.K b), norm_nonneg (Algebra.norm x.K b⁻¹)]
  · rw [Algebra.norm_eq_one_of_not_module_finite hfin, norm_one]

theorem q_gt (x : LocalCorrespondence.LF) : 1 < (x.q : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem im_deg0 (h : LocalCorrespondence.LLC) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {w' : y.W} {w : x.W} (hi : e.Im w' w)
    (hd : LocalCorrespondence.LF.deg w' = 0) : LocalCorrespondence.LF.deg w = 0 := by
  obtain ⟨-, -, ⟨a, ε, r, hL⟩, -, -, -, hN⟩ := h
  have h1 := ((hN a ε r hL).2 x y e).1 w' w hi
  have h2 : ‖(a y w' : y.K)‖ = 1 := by rw [hL.1 y |>.2.1 w', hd, zpow_zero]
  have h3 := (hL.1 x).2.1 w
  rw [h1, norm_extension_norm_eq_one e h2] at h3
  exact (zpow_eq_one_iff_right₀ (zero_le_one.trans (q_gt x).le) (q_gt x).ne').1 h3.symm

theorem rho_one {x : LocalCorrespondence.LF} {n : ℕ} {V : WD x n} (h : V.inv = ⊤) {w : x.W} (hw : LocalCorrespondence.LF.deg w = 0) : V.ρ w = 1 := by
  have : ∀ u, u ∈ LinearMap.ker (V.ρ w - 1).mulVecLin := fun u => by
    have hu : u ∈ V.inv := h ▸ Submodule.mem_top
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf] at hu
    exact hu w hw
  refine sub_eq_zero.1 (Matrix.ext_of_mulVec_single fun i => ?_)
  rw [Matrix.zero_mulVec]
  exact this (Pi.single i 1)

theorem inv_top {x : LocalCorrespondence.LF} {n : ℕ} {V : WD x n} (h : ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w = 1) : V.inv = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf]
  intro w hw
  simp [h w hw]

theorem res_unr (h : LocalCorrespondence.LLC) {x y : LocalCorrespondence.LF} {n : ℕ} (e : LocalCorrespondence.Ext x y) {V : WD x n} {U : WD y n}
    (hr : WD.IsRes e V U) (hV : V.Unr) : U.Unr := by
  obtain ⟨X, hN, hρ⟩ := hr
  refine ⟨?_, inv_top fun w' hw' => ?_⟩
  · rw [hV.1, mul_zero] at hN
    exact X.isUnit.mul_left_eq_zero.1 hN
  · obtain ⟨w, hw, -⟩ := h.2.1.2.1 x y e w'
    have h1 := hρ w' w hw
    rw [rho_one hV.2 (im_deg0 h e hw hw'), mul_one] at h1
    exact X.isUnit.mul_eq_right.1 h1

theorem cast_unr {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) {V : WD x n} (hV : V.Unr) : (h ▸ V : WD x m).Unr := by
  subst h; exact hV

theorem sum_one_unr {x : LocalCorrespondence.LF} {n : ℕ} {d : Fin 1 → ℕ} (V : ∀ i, WD x (d i)) {U : WD x n}
    {s : Fin 1 → ℂ} (hs : WD.IsSum V s U) (hs0 : s 0 = 0) (hU : U.Unr) : (V 0).Unr := by
  obtain ⟨hn, j, hj, hc⟩ := hs
  rw [Fin.sum_univ_one] at hn
  subst hn
  rw [iSup_unique, LinearMap.range_eq_top] at hj
  obtain ⟨X, hX⟩ : IsUnit (j 0) := Matrix.mulVec_surjective_iff_isUnit.1 hj
  obtain ⟨h1, h2⟩ := hc 0
  refine ⟨?_, inv_top fun w hw => ?_⟩
  · rw [hU.1, zero_mul, ← hX] at h1
    exact X.isUnit.mul_right_eq_zero.1 h1.symm
  · have h3 := h2 w
    rw [rho_one hU.2 hw, one_mul, ← hX, hs0] at h3
    simp [LocalCorrespondence.LF.nrm] at h3
    exact X.isUnit.mul_eq_left.1 h3.symm

theorem ae_res {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {a b : Dat F}
    (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (res K a) (res K b) := by
  filter_upwards [ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := K) h] with w hw m hm
  exact hw _ (Nat.mul_pos (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos w) hm)

end ArtinGaloisProofs.DegreeOneTowerBaseChange

open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

theorem ArtinGalois.EN.nTowOne_holds : ArtinGalois.EN.NTowOne := by
  intro hMain hdictionary hTw hNP F _ _ σ hσ hn g hg M _ _ _ _
  obtain ⟨hgS, χ, hχn, hχ, hgd⟩ := hg
  obtain ⟨g', hg's, hg'n, hg'd⟩ := (hTw F).1 σ χ hσ hχ hχn
  have hnear : ArtinGalois.Pair.Near g' g := by
    filter_upwards [hg'd, hgd] with v h1 h2 m hm
    rw [h1 m hm, h2 m hm]
  obtain ⟨h, hw, hex⟩ := hMain.norm F M g' (hg'n.trans hn) hg's
  have hsum := (hdictionary F M).2.2.2 g' _ hw
  refine ⟨single h, hsum, ?_, fun w i hu => ?_⟩
  · have h1 := ((hdictionary F M).2.1 g' _ hg's hsum).1 hw
    filter_upwards [h1, ArtinGaloisProofs.DegreeOneTowerBaseChange.ae_res (K := M) hnear] with w a b m hm
    rw [a m hm, b m hm]
  · obtain ⟨a, ε, r, hL⟩ := hMain.llc.2.2.1
    obtain ⟨φ, θ, hφ, ⟨he, hres, -⟩, θ', hθ', hsumθ, -⟩ := hex a ε r hL
    have hφg := (hNP a ε r hL F g' φ hφ).1 g hgS hnear
    have hu1 := ((hNP a ε r hL F g φ hφg).2.2.1 _).2 hu
    obtain ⟨e, heo⟩ := hMain.llc.2.1.2.2 F M w
    have hu2 := ArtinGaloisProofs.DegreeOneTowerBaseChange.res_unr hMain.llc e (hres w e heo) (ArtinGaloisProofs.DegreeOneTowerBaseChange.cast_unr he hu1)
    rw [show i = (⟨0, Nat.one_pos⟩ : Fin (single h).r) from Fin.ext (Nat.lt_one_iff.1 i.isLt)]
    have hu3 := ArtinGaloisProofs.DegreeOneTowerBaseChange.sum_one_unr (fun i : Fin 1 => (θ' i).fin w) (hsumθ w) (Complex.ofReal_zero) hu2
    exact ((hNP a ε r hL M h (θ' ⟨0, Nat.one_pos⟩) (hθ' ⟨0, Nat.one_pos⟩)).2.2.1 w).1 hu3

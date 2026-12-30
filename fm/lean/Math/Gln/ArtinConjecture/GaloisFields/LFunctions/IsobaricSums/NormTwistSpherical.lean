import Gln.ArtinConjecture.GaloisFields.LFunctions.IsobaricSums.SatakePowerSums
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticCharacter
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedRankinSelbergLog
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.GelfandKazhdan
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F}

theorem det_norm {k : GLv (Fin n) v} (h : k ∈ IntegralGLSubgroup v (Fin n)) :
    ‖((Matrix.GeneralLinearGroup.det k : (Fv F v)ˣ) : Fv F v)‖ = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  exact norm_det_integralGLSubgroup h

theorem tw_iso (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (η : AutomorphicRepresentationsGL.Hecke F) (v : RamanujanSelberg.Pl F) :
    ∃ e : (π.loc v).Y ≃ₗ[ℂ] ((π.tw η).loc v).Y, ∀ g y,
      ((π.tw η).loc v).π g (e y) = (η.loc v (Matrix.GeneralLinearGroup.det g) : ℂ) • e ((π.loc v).π g y) := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds F n (π.tw η) v).2.2.1 _ ((LocalCoefficients.locF_holds F n π v).2.2.2.1 η)
  refine ⟨e, fun g y => ?_⟩
  refine (he g y).symm.trans ?_
  exact e.map_smul _ _

theorem sph_unr (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (η : AutomorphicRepresentationsGL.Hecke F) {α : Fin n → ℂ}
    (h : AutomorphicRepresentationsGL.HeckeM (π.loc v) α) (h' : ((π.tw η).loc v).Sph) (b : (Fv F v)ˣ) (hb : ‖(b : Fv F v)‖ = 1) :
    η.loc v b = 1 := by
  obtain ⟨e, he⟩ := tw_iso π η v
  obtain ⟨y', y0, hy'⟩ := h'
  set y := e.symm y' with hy
  set c : GLv (Fin n) v → ℂ := fun g => (η.loc v (Matrix.GeneralLinearGroup.det g) : ℂ) with hc
  have cm : ∀ g g', c (g * g') = c g * c g' := fun g g' => by simp [hc]
  have c1 : c 1 = 1 := by simp [hc]
  have fy : ∀ k ∈ IntegralGLSubgroup v (Fin n), c k • (π.loc v).π k y = y := fun k hk => by
    refine e.injective ?_
    rw [map_smul, ← he, hy, LinearEquiv.apply_symm_apply]
    exact hy' k hk
  have yne : y ≠ 0 := fun z => y0 (by rw [← e.apply_symm_apply y', ← hy, z, map_zero])
  obtain ⟨-, z, ⟨A, a1, a2, T, s1, s2⟩, -⟩ := h
  have hsm := (RankinSelbergTheory.GammaVerticalStrips.good π v).1
  have clc : IsLocallyConstant c := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    have hc' : Continuous fun g : GLv (Fin n) v => x⁻¹ * g := by fun_prop
    have : ∀ᶠ g in nhds x, x⁻¹ * g ∈ {k | (π.loc v).π k y = y} ∩ (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)) :=
      hc'.continuousAt.preimage_mem_nhds (((hsm y).inter integralGLSubgroup_open).mem_nhds (by simp [one_mem]))
    filter_upwards [this] with g hg
    have e1 := fy _ hg.2
    rw [show (π.loc v).π (x⁻¹ * g) y = y from hg.1] at e1
    have e2 : c (x⁻¹ * g) = 1 := smul_left_injective ℂ yne (e1.trans (one_smul ℂ y).symm)
    rw [show g = x * (x⁻¹ * g) by simp, cm, e2, mul_one]
  let D : AD a2.rep (IntegralGLSubgroup v (Fin n)) c := ⟨fun f => by
    simpa [Subtype.ext_iff, FSmooth] using AutomorphicComparison.smooth_of_mem_parabolicInducedSpace f.1 (a1 f.2), integralGLSubgroup_compact, ⟨clc, fun a _ b _ => cm a b, c1⟩⟩
  obtain ⟨f, hf, hfy⟩ : y ∈ A.map T := s1 ▸ Submodule.mem_top
  have e2 : T (av D ⟨f, hf⟩).1 = y :=
    map_average_eq_of_forall D (T ∘ₗ A.subtype) fun k hk => by simpa [s2 k f hf, hfy] using fy k hk
  have fx : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, c k • (av D ⟨f, hf⟩).1 (g * k) = (av D ⟨f, hf⟩).1 g := fun k hk g =>
    congrFun (congrArg Subtype.val (smul_action_average D hk ⟨f, hf⟩)) g
  set w := (av D ⟨f, hf⟩).1 with hw
  have wI := a1 (av D ⟨f, hf⟩).2
  have left : ∀ p : GLv (Fin n) v, (∀ i j : Fin n, j < i → p.val i j = 0) → ∃ r : ℂ,
      ((∀ i, ‖p.val i i‖ = 1) → r = 1) ∧ ∀ g, w (p * g) = r • w g := fun p hp => by
    obtain ⟨l, hl⟩ := (borel n).exists_hasLeviComponent (p := p) fun x y l => hp x y l
    refine ⟨_, ?_, fun g => ((AutomorphicComparison.mem_parabolicInducedSpace.1 wI).2 l _ g hl).trans
      (congrArg (_ • ·) (LinearMap.congr_fun PiTensorProduct.map_one _))⟩
    intro hd
    refine Finset.prod_eq_one fun i _ => ?_
    have U : Subsingleton ((borel n).B i) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    rw [det_eq_elem_of_subsingleton _ (⟨i, rfl⟩ : (borel n).B i), ← hl.2]
    have h1 : ((‖p.val i i‖ : ℝ) : ℂ) ^ (z i + (borel n).rho i) = 1 := by simp [hd i]
    exact h1
  have w1 : w 1 ≠ 0 := fun z1 => by
    refine yne (e2.symm.trans ?_)
    have : w = 0 := funext fun g => by
      obtain ⟨u, μ, k, a, b, rfl⟩ := iwasawa_GL g
      obtain ⟨r, -, hr⟩ := left (u * tμ n v μ) fun x y l => by
        simp [tμ, diagonalGL_val, mul_diagonal, b x y l.le, one_apply_ne l.ne']
      have e3 := fx k a 1
      rw [one_mul, z1] at e3
      have ck : c k ≠ 0 := Units.ne_zero _
      rw [hr, (smul_eq_zero.1 e3).resolve_left ck, smul_zero]
      rfl
    rw [this, map_zero]
  let t : Fin n → (Fv F v)ˣ := fun i => if i = ⟨0, hn⟩ then b else 1
  have tn : ∀ i, ‖(t i : Fv F v)‖ = 1 := fun i => by
    simp only [t]; split_ifs <;> simp [hb]
  have td : Matrix.GeneralLinearGroup.det (dg t) = b := Units.ext <| by
    rw [Matrix.GeneralLinearGroup.val_det_apply, diagonalGL_val, det_diagonal, ← Units.coe_prod]
    simp [t]
  have tk : dg t ∈ IntegralGLSubgroup v (Fin n) := by
    refine mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩
    · rw [diagonalGL_val, diagonal_apply]
      split_ifs
      · exact (tn i).le
      · simp
    · rw [← Matrix.GeneralLinearGroup.val_det_apply, td, hb]
  obtain ⟨r, hr1, hr⟩ := left (dg t) fun i j l => by simp [diagonalGL_val, l.ne']
  have e4 := fx _ tk 1
  rw [one_mul, ← mul_one (dg t), hr, mul_one, hr1 (fun i => by simpa [diagonalGL_val] using tn i), one_smul] at e4
  have e5 : c (dg t) = 1 := smul_left_injective ℂ w1 (e4.trans (one_smul ℂ _).symm)
  refine Units.ext ?_
  simpa [hc, td] using e5

theorem sat_tw {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} (η : AutomorphicRepresentationsGL.Hecke F) {α : Fin n → ℂ} (h : AutomorphicRepresentationsGL.HeckeM (π.loc v) α)
    (hu : ∀ b : (Fv F v)ˣ, ‖(b : Fv F v)‖ = 1 → η.loc v b = 1) :
    ∃ β, AutomorphicRepresentationsGL.HeckeM ((π.tw η).loc v) β ∧
      AutomorphicRepresentationsGL.ms β = (AutomorphicRepresentationsGL.ms α).map fun z => z * (η.loc v (SymplecticTransfer.unif v) : ℂ) := by
  obtain ⟨e, he⟩ := tw_iso π η v
  obtain ⟨y, y0, hy⟩ := h.1
  have hs : ((π.tw η).loc v).Sph := ⟨e y, fun z => y0 (e.injective (z.trans e.map_zero.symm)), fun k hk => by
    rw [he, hu _ (det_norm hk), hy k hk]
    simp⟩
  obtain ⟨β, hβ⟩ := RankinSelbergTheory.hecke_ex (RankinSelbergTheory.GammaVerticalStrips.good _ v) hs
  refine ⟨β, hβ, ?_⟩
  set C : ℂ := (η.loc v (SymplecticTransfer.unif v) : ℂ) with hC
  have q1 : (1 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
  set z : ℂ := -Complex.log C / Complex.log ((SymplecticTransfer.qv v : ℝ) : ℂ) with hz
  have lq : Complex.log ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log (by linarith)]
    exact Complex.ofReal_ne_zero.2 (Real.log_pos q1).ne'
  have qz : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z) = C := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)), hz, neg_div, neg_neg,
      mul_div_cancel₀ _ lq, Complex.exp_log (Units.ne_zero _)]
  have key : ∀ b : (Fv F v)ˣ, ((‖(b : Fv F v)‖ : ℝ) : ℂ) ^ z = (η.loc v b : ℂ) := fun b => by
    obtain ⟨k, u, hu1, rfl⟩ := exists_unif_zpow b
    rw [map_mul, map_zpow, hu _ hu1, mul_one, Units.val_zpow_eq_zpow_val, Units.val_mul, norm_mul, hu1, mul_one,
      norm_unif_zpow, LA.zpow_cpow, ← hC, ← qz, _root_.zpow_neg, Complex.cpow_neg, _root_.inv_zpow]
  have := RankinSelbergTheory.GammaVerticalStrips.satakeMultiset_twist_absDet h (RankinSelbergTheory.GammaVerticalStrips.good π v).1 hβ (RankinSelbergTheory.GammaVerticalStrips.good _ v).1 e (-z) fun g y => by
    have c0 : ((‖g.val.det‖ : ℝ) : ℂ) ^ z ≠ 0 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, key]
      exact Units.ne_zero _
    rw [he, Complex.cpow_neg, smul_smul, ← Matrix.GeneralLinearGroup.val_det_apply, key,
      inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  rw [this, neg_neg, AutomorphicRepresentationsGL.ms, Multiset.map_map]
  refine (Multiset.map_congr rfl fun i _ => ?_).symm
  rw [Function.comp_apply, mul_assoc, ← qz, Complex.cpow_neg,
    mul_inv_cancel₀ (fun e => (Units.ne_zero (η.loc v (SymplecticTransfer.unif v))) (by rw [← hC, ← qz, Complex.cpow_neg, e, _root_.inv_zero])), mul_one]

theorem sph_of_twAbs {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} {z : ℂ} (h : ((π.twAbs z).loc v).Sph) : (π.loc v).Sph := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds F n (π.twAbs z) v).2.2.1 _ ((LocalCoefficients.locF_holds F n π v).2.2.2.2.1 z)
  let e' : (π.loc v).Y ≃ₗ[ℂ] ((π.twAbs z).loc v).Y := e
  obtain ⟨y, y0, hy⟩ := h
  refine ⟨e'.symm y, fun w => y0 (e'.symm.injective (w.trans e'.symm.map_zero.symm)), fun k hk => e'.injective ?_⟩
  have h1 : e' (((‖k.val.det‖ : ℝ) : ℂ) ^ z • (π.loc v).π k (e'.symm y)) = ((π.twAbs z).loc v).π k (e' (e'.symm y)) :=
    he k _
  simpa [norm_det_integralGLSubgroup hk, hy k hk] using h1

end ArtinGaloisProofs.TwistedRankinSelbergLog

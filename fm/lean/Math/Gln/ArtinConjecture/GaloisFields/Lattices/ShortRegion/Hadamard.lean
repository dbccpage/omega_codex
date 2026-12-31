import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.Realisation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.LatticeLengthInvariance
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.HadamardDependence
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ScaleFreeHadamard
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem det_int (w : RamanujanSelberg.Pl K) (A : Matrix (Fin N) (Fin N) (w.adicCompletion K))
    (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  let B : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers K) :=
    Matrix.of fun i j => ⟨A i j, (SymplecticTransfer.mem_int_iff _).2 (h i j)⟩
  have e : A = (w.adicCompletionIntegers K).subtype.mapMatrix B := by ext i j; rfl
  rw [e, ← RingHom.map_det]
  exact (SymplecticTransfer.mem_int_iff _).1 B.det.2

theorem hasFiniteMulSupport_norm_det_cpt (a : FiniteAdelicGeneralLinear₂ K N) :
    Function.HasFiniteMulSupport fun w : RamanujanSelberg.Pl K => ‖(cpt w a).val.det‖ := by
  let d := Matrix.GeneralLinearGroup.det a
  let ev (w : RamanujanSelberg.Pl K) : FiniteAdeles₈ K →+* w.adicCompletion K :=
    RestrictedProduct.evalRingHom (fun u : RamanujanSelberg.Pl K => u.adicCompletion K) w
  have e : ∀ w : RamanujanSelberg.Pl K, (cpt w a).val.det = d.val w := fun w => (RingHom.map_det (ev w) a.val).symm
  refine ((Filter.eventually_cofinite.1 (d.val.2.and (d⁻¹).val.2))).subset fun w hw hc => hw ?_
  have h1 : ‖d.val w‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 hc.1
  have h2 : ‖(d⁻¹).val w‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 hc.2
  have h3 : d.val w * (d⁻¹).val w = 1 := by
    have h := congrArg (ev w) d.mul_inv
    rwa [map_mul, map_one] at h
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  show ‖(cpt w a).val.det‖ = 1
  rw [e]
  nlinarith [norm_nonneg (d.val w), norm_nonneg ((d⁻¹).val w)]

theorem one_le_adet_mul_abs_norm_det {a : FiniteAdelicGeneralLinear₂ K N} (v : Fin N → Fin N → K) (hv : ∀ i, Setup.InLat a (v i))
    (h0 : (Matrix.of fun r i => v i r).det ≠ 0) :
    1 ≤ Setup.adet a * ((|Algebra.norm ℚ (Matrix.of fun r i => v i r).det| : ℚ) : ℝ) := by
  set D := (Matrix.of fun r i => v i r).det with hD
  have hle : ∀ w : RamanujanSelberg.Pl K, ‖algebraMap K (w.adicCompletion K) D‖ ≤ ‖(cpt w a).val.det‖ := fun w => by
    have hM : ‖(((cpt w a)⁻¹).val * (Matrix.of fun r i => v i r).map (algebraMap K (w.adicCompletion K))).det‖ ≤ 1 :=
      det_int w _ fun r i => hv i w r
    rw [det_mul, show (Matrix.of fun r i => v i r).map (algebraMap K (w.adicCompletion K)) =
      (algebraMap K (w.adicCompletion K)).mapMatrix (Matrix.of fun r i => v i r) from rfl, ← RingHom.map_det] at hM
    have hu : (cpt w a).val.det * ((cpt w a)⁻¹).val.det = 1 := by
      rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
    calc ‖algebraMap K (w.adicCompletion K) D‖
        = ‖(cpt w a).val.det‖ * ‖((cpt w a)⁻¹).val.det * algebraMap K (w.adicCompletion K) D‖ := by
          rw [← norm_mul, ← mul_assoc, hu, one_mul]
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hM
  have hf : Function.HasFiniteMulSupport fun w : RamanujanSelberg.Pl K => ‖algebraMap K (w.adicCompletion K) D‖ :=
    (FinitePlace.hasFiniteMulSupport h0).preimage
      (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn |>.subset fun w hw => by
        show (FinitePlace.equivHeightOneSpectrum.symm w) D ≠ 1
        rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
        exact hw
  have h1 : ∏ᶠ w : RamanujanSelberg.Pl K, ‖algebraMap K (w.adicCompletion K) D‖ = ((|Algebra.norm ℚ D| : ℚ) : ℝ)⁻¹ := by
    rw [← Rat.cast_inv, ← FinitePlace.prod_eq_inv_abs_norm h0,
      ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun w => ?_
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
    rfl
  have h2 := finprod_le_finprod₀ hf (fun w => norm_nonneg _) (hasFiniteMulSupport_norm_det_cpt a) hle
  rw [h1] at h2
  have hp : (0 : ℝ) < ((|Algebra.norm ℚ D| : ℚ) : ℝ) :=
    Rat.cast_pos.2 (abs_pos.2 (Algebra.norm_ne_zero_iff.2 h0))
  calc (1 : ℝ) = ((|Algebra.norm ℚ D| : ℚ) : ℝ)⁻¹ * ((|Algebra.norm ℚ D| : ℚ) : ℝ) := (inv_mul_cancel₀ hp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hp.le

theorem phi_nonempty : Nonempty X.Φ := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  by_cases h : σ ∈ X.Φ
  · exact ⟨⟨σ, h⟩⟩
  · refine ⟨⟨(starRingEnd ℂ).comp σ, (X.typ _).2 ?_⟩⟩
    rwa [show (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ from RingHom.ext fun x => Complex.conj_conj (σ x)]

theorem had {z : X.Z} (hz : z.1 ∈ X.cone) (v : Fin N → Fin N → K) (hl : ∀ i, Setup.InLat z.2.out (v i))
    (hn : ∀ i, X.scaleFreeLength z (v i) < 1 / N) : (Matrix.of fun r i => v i r).det = 0 := by
  by_contra h0
  have := phi_nonempty X
  set D := (Matrix.of fun r i => v i r).det with hD
  set d := Fintype.card X.Φ with hd
  have hd0 : 0 < d := Fintype.card_pos
  have hpos : ∀ σ : X.Φ, (hm (z.1 σ)).PosDef := fun σ => hz σ
  have hdet : ∀ σ : X.Φ, 0 < (hm (z.1 σ)).det.re ∧ ‖(hm (z.1 σ)).det‖ = (hm (z.1 σ)).det.re := fun σ => by
    obtain ⟨h1, h2⟩ := Complex.lt_def.1 (hpos σ).det_pos
    refine ⟨by simpa using h1, ?_⟩
    rw [← Complex.abs_re_eq_norm.2 (by simpa using h2.symm), abs_of_pos (by simpa using h1)]
  have hdete : 0 < X.detProduct₂ z.1 := Finset.prod_pos fun σ _ => (hdet σ).1
  have hA : 0 < Setup.adet z.2.out := ArtinGaloisProofs.z6quo.adelicDet_pos₃ _
  have hmp : 0 < X.m z := mul_pos hdete hA
  set r := X.m z ^ ((1 : ℝ) / (N * d)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hmp _
  have hrp : r ^ (N * d) = X.m z := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hmp.le, Nat.cast_mul, one_div_mul_cancel, Real.rpow_one]
    exact mul_ne_zero (Nat.cast_ne_zero.2 X.pos.ne') (Nat.cast_ne_zero.2 hd0.ne')
  have key : ∀ σ : X.Φ, ‖σ.1 D‖ ^ 2 * r ^ N < (hm (z.1 σ)).det.re := by
    intro σ
    have hc : (0 : ℂ) < ((r⁻¹ : ℝ) : ℂ) := by exact_mod_cast inv_pos.2 hr0
    have hinv : (((r⁻¹ : ℝ) : ℂ) • hm (z.1 σ))⁻¹ = (r : ℂ) • (hm (z.1 σ))⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one,
        one_smul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hpos σ).isUnit)]
    have hp := ArtinGaloisProofs.HadamardNormBound.place_step X.pos (((r⁻¹ : ℝ) : ℂ) • hm (z.1 σ)) (σ.1.mapMatrix (Matrix.of fun r i => v i r))
      ((hpos σ).smul hc) fun i => by
        rw [hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        refine lt_of_le_of_lt ?_ (hn i)
        rw [mul_comm, Setup.scaleFreeLength, ← hd, ← hr]
        refine mul_le_mul_of_nonneg_right ?_ hr0.le
        exact Finset.single_le_sum (f := fun τ : X.Φ =>
            (star (fun a => τ.1 (v i a)) ⬝ᵥ ((hm (z.1 τ))⁻¹ *ᵥ fun a => τ.1 (v i a))).re)
          (fun τ _ => ((Complex.le_def.1 ((hpos τ).inv.posSemidef.dotProduct_mulVec_nonneg _)).1))
          (Finset.mem_univ σ)
    rw [← RingHom.map_det, ← hD, det_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr0), Fintype.card_fin, (hdet σ).2, inv_pow] at hp
    rwa [← div_eq_inv_mul, lt_div_iff₀ (pow_pos hr0 N)] at hp
  have hlt : ∏ σ : X.Φ, ‖σ.1 D‖ ^ 2 * r ^ N < X.detProduct₂ z.1 :=
    Finset.prod_lt_prod_of_nonempty₀
      (fun σ _ => mul_pos (pow_pos (norm_pos_iff.2 (by simpa using h0)) 2) (pow_pos hr0 N))
      (fun σ _ => key σ) Finset.univ_nonempty
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hd, ← pow_mul, hrp, ArtinGaloisProofs.z6quo.prod_Phi] at hlt
  have h1 := one_le_adet_mul_abs_norm_det v hl h0
  rw [← hD] at h1
  have : X.m z = X.detProduct₂ z.1 * Setup.adet z.2.out := rfl
  rw [this] at hlt
  nlinarith [mul_le_mul_of_nonneg_left h1 hdete.le]

theorem scaleFreeLength_vact (g : GL (Fin N) K) (z : X.Z) (v : Fin N → K) :
    X.scaleFreeLength (X.vertexAction₂ g z) v = X.scaleFreeLength z ((g⁻¹).val *ᵥ v) := by
  have hm : X.m (X.vertexAction₂ g z) = X.m z := ArtinGaloisProofs.z6quo.m_T X g z
  have hv : v = g.val *ᵥ ((g⁻¹).val *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  unfold Setup.scaleFreeLength
  rw [hm]
  congr 1
  conv_lhs => rw [hv]
  exact ArtinGaloisProofs.z4trunc.vector_length_act_mulVec X g z.1 _

end ArtinGaloisProofs.ScaleFreeHadamard

open ArtinGaloisProofs.ScaleFreeHadamard ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass in
theorem ArtinGalois.FundamentalChainRealization.boundarySimplexLabelsNotSpanning_holds : ArtinGalois.FundamentalChainRealization.BoundarySimplexLabelsNotSpanning := by
  unfold ArtinGalois.FundamentalChainRealization.BoundarySimplexLabelsNotSpanning
  intro K _ _ N X c L m τ g hS hc hcN hL hcone hcomp hsm hB hsp
  obtain ⟨a, ha, v, hv0, hlat, hy⟩ := hB
  set v' : Fin N → K := (g⁻¹).val *ᵥ v with hv'
  have hv'0 : v' ≠ 0 := fun h => hv0 (by
    have := congrArg (g.val *ᵥ ·) h
    simpa [hv', Matrix.mulVec_mulVec] using this)
  let s : Fin m → Fin N → K := fun i => col (L (τ i)) ⟨0, X.pos⟩
  have hshort : ∀ i, X.scaleFreeLength (τ i) (s i) < c := by
    intro i
    have hmem : X.vertexAction₂ g (τ i) ∈ Finset.univ.image fun i => X.vertexAction₂ g (τ i) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have h2 : (X.vertexAction₂ g (τ i)).2 = QuotientGroup.mk a := ha _ hmem
    have hyi := hy (X.vertexAction₂ g (τ i)).1 (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hmem)))
    rw [← h2] at hyi
    change X.scaleFreeLength (X.vertexAction₂ g (τ i)) v < c at hyi
    rw [scaleFreeLength_vact] at hyi
    have hin : Setup.InLat (τ i).2.out v' := by
      have h := ArtinGaloisProofs.z4trunc.inLat_smul hS g⁻¹ hlat
      rw [← h2] at h
      simpa [hv', Setup.vertexAction₂, smul_smul, ← map_mul] using h
    exact lt_of_le_of_lt ((hL.2 _ (hcone i)).2.2 v' hv'0 hin) hyi
  have htop : Submodule.span K (Set.range s) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    have hrep : ∀ u : Fin N → K, φ u = (fun j => φ (Pi.single j 1)) ⬝ᵥ u := fun u => by
      conv_lhs => rw [pi_eq_sum_univ' u]
      simp [map_sum, dotProduct, mul_comm]
    refine hφ0 (LinearMap.ext fun u => ?_)
    rw [hrep, hsp (fun j => φ (Pi.single j 1)) ?_]
    · simp
    · intro γ hγ i0 hi0
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hγ
      have : φ (s i) = 0 := by
        rw [← Submodule.mem_bot K, ← hφ]
        exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
      rw [hrep] at this
      obtain rfl : i0 = ⟨0, X.pos⟩ := Fin.ext hi0
      exact this
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent K (Set.range s)
  rw [htop] at hspan
  let B : Module.Basis b K (Fin N → K) := Module.Basis.mk hli (by simp [hspan])
  let e : Fin N ≃ b := ((Pi.basisFun K (Fin N)).indexEquiv B)
  have hli' : LinearIndependent K fun k : Fin N => ((e k : b) : Fin N → K) := hli.comp e e.injective
  choose f hf using fun k : Fin N => hbs (e k).2
  let j := f ⟨0, X.pos⟩
  have hdet : (Matrix.of fun r k => s (f k) r).det = 0 := by
    refine had X (hcone j) _ (fun k => ?_) fun k => ?_
    · rw [hcomp j (f k)]
      exact (hL.2 _ (hcone (f k))).2.1
    · have h3 := hsm j (f k) (s (f k))
      have h4 := hshort (f k)
      have hN : (0 : ℝ) < N := Nat.cast_pos.2 X.pos
      have h5 : 2 * c < 1 / N := by
        calc 2 * c < 2 * (1 / (2 * N)) := by linarith
          _ = 1 / N := by field_simp
      linarith
  have hu : IsUnit (Matrix.of fun r k => s (f k) r) := by
    refine Matrix.linearIndependent_cols_iff_isUnit.1 ?_
    show LinearIndependent K fun k => s (f k)
    simpa only [hf] using hli'
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero hdet

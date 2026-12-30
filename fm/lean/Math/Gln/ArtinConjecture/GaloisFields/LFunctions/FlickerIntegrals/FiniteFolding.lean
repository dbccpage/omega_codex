import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.FoldingLemmas
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FlickerIntegralFold
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

theorem det_one_nhds (n : ℕ) : {p : Matrix (Fin n) (Fin n) Q.x.K | ‖p.det‖ = 1} ∈ 𝓝 1 := by
  have h : IsOpen {p : Matrix (Fin n) (Fin n) Q.x.K | p.det ∈ Metric.sphere (0 : Q.x.K) 1} :=
    (IsUltrametricDist.isOpen_sphere (0 : Q.x.K) one_ne_zero).preimage continuous_id.matrix_det
  simpa [Metric.mem_sphere, dist_zero_right] using h.mem_nhds (x := 1) (by simp)

theorem absDet_mul_right_of_norm_det_eq_one {r : ℕ} (a p : Q.x.G r) (hp : ‖p.val.det‖ = 1) (s : ℂ) : Q.absDetPow (a * p) s = Q.absDetPow a s := by
  unfold QL.absDetPow
  rw [Units.val_mul, Matrix.det_mul, norm_mul, hp, mul_one]

theorem flickerIntegral_eq {r' : ℕ} (W : Q.x.G (r' + 1) → ℂ) (g : Q.x.G (r' + 1)) (Fs : (Fin (r' + 1) → Q.y.K) → ℂ) (s : ℂ) :
    Q.flickerIntegral (fun a => W (a * g)) Fs (2 * s) =
      LocalCorrespondence.iwasawaIntegral₂ Q.Dy fun h : Q.y.G (r' + 1) =>
        W (upG Q h * g) * Fs (h.val (Fin.last r')) * ((‖Q.e.f h.val.det‖ : ℝ) : ℂ) ^ s := by
  unfold QL.flickerIntegral
  congr 1
  funext h
  rw [mul_div_cancel_left₀ s (two_ne_zero' ℂ), ← baseChangeGL_val, ev_val]

theorem main (hX2 : InertWhittakerPointwiseFormula (F := F) (k := k)) (hW1 : WGauge1St) (hEq : OrbitalFamilyEquivariance (F := F) (k := k))
    (hLC : OrbitalFamilyLocallyConstant (F := F) (k := k)) (hSupp : OrbitalFamilySmoothSupport (F := F) (k := k)) (hFold : FoldSt (F := F) (k := k))
    (hConv : ConvSt (F := F) (k := k)) (hDual : DualSt (F := F) (k := k)) : X3foldSt' (F := F) (k := k) := by
  intro G m r' hodd hr Q a εf rr lam hL hlam hnx hny
  obtain ⟨c, j, hc⟩ := hX2 G m r' hodd hr Q a εf rr lam hL hlam hnx hny
  refine ⟨c, j, fun ω ωP Φ hΦ σ' _ _ _ W' hW => ?_⟩
  obtain ⟨Cs, V, hCs, hCdet, hV, hExp_neg_tsum_add_half_pairing, hVsupp⟩ := hSupp G m r' hr Q ω Φ hΦ
  have hψ : Continuous (Q.Dx.ψ⁻¹ : AddChar Q.x.K Circle) := Q.Dx.cont.comp continuous_neg
  obtain ⟨⟨cg, Cg, B, hB, hg⟩, V', hV', hlev⟩ :=
    hW1 Q.x Q.Dx (r' + 1) σ' Q.Dx.ψ⁻¹ hψ (inv_ne_one.2 Q.Dx.ne) W' hW
  have hlev1 : ∀ g h : Q.x.G (r' + 1), h.val ∈ V' → W' (g * h) = W' g := hlev ()
  have hGA : GaugeA Q.Dx W' B := ⟨cg, Cg, fun μ κ => hg () μ κ⟩
  have hV0 : V ∩ V' ∩ {p | ‖p.det‖ = 1} ∈ 𝓝 (1 : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) :=
    inter_mem (inter_mem hV hV') (det_one_nhds Q (r' + 1))
  obtain ⟨A, w, hA⟩ := hFold G r' Q hnx hny Cs _ hCs hCdet hV0
  obtain ⟨C₀, hC₀⟩ := hConv G m r' hr Q hnx hny B hB
  refine ⟨A, w, C₀, fun g _ => hLC G m r' hr Q ω Φ hΦ g, ?_, ?_⟩
  · intro s hs
    unfold QL.InertUnfoldedZetaIntegral
    rw [hA (fun a' => Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ a'.val (Q.eLast (r' + 1)) * W' a' * Q.absDetPow a' s)]
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [flickerIntegral_eq, mul_assoc]
      congr 1
      rw [← iwasawaIntegral_const_mul₂]
      congr 1
      funext h
      rw [Units.val_mul, baseChangeGL_val, hEq G m r' hr Q ω Φ hΦ, eLast_vecMul, absDet_baseChange_mul]
      ring
    · intro u g hu
      rw [whittaker_baseChange_unipotent_mul Q hW hu, absDet_baseChange_mul, Units.val_mul, baseChangeGL_val, hEq G m r' hr Q ω Φ hΦ, eLast_uni Q hu, uni_det Q hu]
      simp
    · intro a' p hp
      rw [hExp_neg_tsum_add_half_pairing a' p hp.1.1, hlev1 a' p hp.1.2, absDet_mul_right_of_norm_det_eq_one Q a' p hp.2]
    · intro a' ha
      exact hVsupp a' fun h0 => ha (by simp [h0])
    · exact fun g => (hC₀ ω Φ hΦ σ' W' hW hGA s g).1 hs
  · intro s hs
    let φ : Q.x.G (r' + 1) → ℂ := fun a' =>
      LocalCorrespondence.hat Q.Dy (Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ a'.val) (Q.eFirst (r' + 1)) * W' a' * Q.absDetPow a' s
    have hP : Q.InertDualZetaIntegral (m + 1) (r' + 1) (Q.InertWhittakerOfTestFunction Φ) W' s = Q.inertProportionalityFactor c j lam ωP s *
        LocalCorrespondence.iwasawaIntegral₂ Q.Dx (fun g : Q.x.G (r' + 1) =>
          ∫ b : Tri (r' + 1) → Q.y.K, LocalCorrespondence.ev φ (Q.unipotentQuotientRepresentative b * g.val) ∂Measure.pi fun _ => Q.Dy.dx) := by
      rw [← iwasawaIntegral_const_mul₂]
      unfold QL.InertDualZetaIntegral
      congr 1
      funext g
      have e := hc ω ωP Φ hΦ g s
      have hd : ((‖g.val.det‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero g)
      have hb : ∀ b, LocalCorrespondence.ev φ (Q.unipotentQuotientRepresentative b * g.val) =
          LocalCorrespondence.hat Q.Dy (Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ (Q.unipotentQuotientRepresentative b * g.val)) (Q.eFirst (r' + 1)) * conj (Q.inertBaseUnipotentCharacter b) *
            (W' g * Q.absDetPow g s) := fun b => by
        rw [← unipotentGeneralLinear_val, ← Units.val_mul, ev_val]
        show LocalCorrespondence.hat Q.Dy _ _ * W' (unipotentGeneralLinear Q b * g) * Q.absDetPow (unipotentGeneralLinear Q b * g) s = _
        rw [apply_unipotentGeneralLinear_mul_of_mem_Wh Q hW, absDet_unipotentGeneralLinear_mul]
        ring
      simp only [hb, integral_mul_const]
      rw [← mul_assoc (Q.inertProportionalityFactor c j lam ωP s), ← e]
      unfold QL.absDetPow
      rw [Complex.cpow_add _ _ hd]
      push_cast
      ring
    rw [hP, hA φ]
    · congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      have hne : Q.absDetPow g s ≠ 0 := by
        unfold QL.absDetPow
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => Matrix.GeneralLinearGroup.det_ne_zero g (by simpa using h.1)
      have hfun : (fun h : Q.y.G (r' + 1) => φ (upG Q h * g)) = fun h => Q.absDetPow g s *
          (LocalCorrespondence.hat Q.Dy (fun xr => Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ g.val (xr ᵥ* h.val)) (Q.eFirst (r' + 1)) *
            (fun a' => W' (a' * g)) (upG Q h) * ((‖Q.e.f h.val.det‖ : ℝ) : ℂ) ^ s) := funext fun h => by
        show LocalCorrespondence.hat Q.Dy _ _ * _ * _ = _
        rw [Units.val_mul, baseChangeGL_val, funext (hEq G m r' hr Q ω Φ hΦ h g.val), absDet_baseChange_mul]
        ring
      have hab : IntNAbs Q.Dy fun h : Q.y.G (r' + 1) => φ (upG Q h * g) := (hC₀ ω Φ hΦ σ' W' hW hGA s g).2 hs
      rw [hfun] at hab ⊢
      rw [iwasawaIntegral_const_mul₂, mul_assoc]
      congr 2
      obtain ⟨h1, h2⟩ := hLC G m r' hr Q ω Φ hΦ g
      refine hDual G r' Q hny _ h1 h2 (fun a' => W' (a' * g)) ?_ ?_ s (intNAbs_const Q.Dy hne hab)
      · have hcont : Continuous fun p : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K => (g⁻¹).val * p * g.val :=
          (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
        refine ⟨_, hcont.continuousAt.preimage_mem_nhds (by simpa using hV'), fun b p hp => ?_⟩
        have := hlev1 (b * g) (g⁻¹ * p * g) hp
        simp only [← mul_assoc, mul_inv_cancel_right] at this
        exact this
      · intro u b hu
        show W' (upG Q u * b * g) = W' (b * g)
        rw [mul_assoc, whittaker_baseChange_unipotent_mul Q hW hu]
    · intro u g hu
      show LocalCorrespondence.hat Q.Dy _ _ * _ * _ = LocalCorrespondence.hat Q.Dy _ _ * _ * _
      rw [Units.val_mul, baseChangeGL_val, funext (hEq G m r' hr Q ω Φ hΦ u g.val), hat_uni Q hu, whittaker_baseChange_unipotent_mul Q hW hu,
        absDet_baseChange_mul, uni_det Q hu]
      simp
    · intro a' p hp
      show LocalCorrespondence.hat Q.Dy _ _ * _ * _ = LocalCorrespondence.hat Q.Dy _ _ * _ * _
      rw [hExp_neg_tsum_add_half_pairing a' p hp.1.1, hlev1 a' p hp.1.2, absDet_mul_right_of_norm_det_eq_one Q a' p hp.2]
    · intro a' ha
      exact hVsupp a' fun h0 => ha (by simp [φ, h0, LocalCorrespondence.hat])
    · exact fun g => (hC₀ ω Φ hΦ σ' W' hW hGA s g).2 hs

end ArtinGaloisProofs.FlickerIntegralFold

theorem ArtinGalois.EllipticWhittakerLocal.inertFoldingOfParts_holds : ArtinGalois.EllipticWhittakerLocal.InertFoldingOfParts :=
  fun _ _ _ _ _ _ _ => ArtinGaloisProofs.FlickerIntegralFold.main

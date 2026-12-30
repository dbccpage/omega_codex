import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegree.InnerIntegrals
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.InversionAtIdentity
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.DeepPlaceOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SupercuspidalFixedPlace
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem cs_wt (D : LocalCorrespondence.Ms x) (ω : x.Kˣ →* ℂˣ) {W : x.G (m + 1) → ℂ}
    (h : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) fun h : x.G m => W (dG h)) : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) fun h : x.G m => WeightedFunction D ω W (dG h) :=
  ⟨(((det_lc fun r => (wt D (m + 1) ω r : ℂ)).continuous).comp continuous_blockEmbedding₃).mul h.1,
    h.2.subset fun _ ⟨k, p, q⟩ => ⟨k, p, right_ne_zero_of_mul q⟩⟩

theorem pos_pair (D : LocalCorrespondence.Ms x) (D' : LocalCorrespondence.Ms x) (ω : x.Kˣ →* ℂˣ) {W Wb : x.G (m + 1) → ℂ}
    (hc : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) fun h : x.G m => WeightedFunction D ω W (dG h)) (h1 : W 1 = 1)
    (hl : IsLocallyConstant W) (hb : ∀ h : x.G m, Wb (dG h) = WeightedFunction D ω W (dG h)) {κ : ℂ} (κ0 : κ ≠ 0)
    (hκ : kirD D' Wb W = κ * AutomorphicRepresentationsGL.intN (v := x.v) fun h : x.G m => Wb (dG h) * conj (W (dG h))) :
    ∃ p : ℝ, 0 < p ∧ kirD D' Wb W = p := by
  obtain ⟨p, p0, hp⟩ : ∃ p : ℝ, 0 ≤ p ∧ kirD D' Wb W = p := by
    refine unipotentQuotientIntegral_nonneg₂ D' fun g => ?_
    refine ⟨wt D (m + 1) ω ‖(dG g).val.det‖ * Complex.normSq (W (dG g)),
      mul_nonneg (wt_pos _ _ _ _).le (Complex.normSq_nonneg _), ?_⟩
    rw [← blockEmbedding_val₃, LocalCorrespondence.LocalFunctionalEquation.ev_val, LocalCorrespondence.LocalFunctionalEquation.ev_val, hb, WeightedFunction, Complex.ofReal_mul, ← Complex.mul_conj, mul_assoc]
  refine ⟨p, p0.lt_of_ne' fun e => ?_, hp⟩
  rw [e, Complex.ofReal_zero, hκ] at hp
  let f : x.G m → ℂ := fun h => (Real.sqrt (wt D (m + 1) ω ‖(dG h).val.det‖) : ℂ) * W (dG h)
  have hf : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) f := by
    refine ⟨(((det_lc fun r => (Real.sqrt (wt D (m + 1) ω r) : ℂ)).continuous).comp continuous_blockEmbedding₃).mul
      (hl.continuous.comp continuous_blockEmbedding₃), hc.2.subset ?_⟩
    rintro μ ⟨k, a, b⟩
    exact ⟨k, a, mul_ne_zero (Complex.ofReal_ne_zero.2 (wt_pos _ _ _ _).ne') (right_ne_zero_of_mul b)⟩
  refine mul_ne_zero κ0 ?_ hp
  convert LocalHarmonicAnalysis.Ja.integralModUnipotent_mul_conj_ne_zero hf ?_ using 1
  · refine congrArg AutomorphicRepresentationsGL.intN (funext fun h => ?_)
    rw [hb, WeightedFunction]
    simp only [f, map_mul, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (wt_pos _ _ _ _).le, mul_assoc]
  · simp only [f, map_one, h1, mul_one]
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (wt_pos _ _ _ _)).ne'

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem inversion (hSC : SupercuspidalWhittakerMirabolicSupport) : SplitWhittakerProductFormula (F := F) (k := k) := by
  intro G Q m _ hDy σ₁ σ₂ hs hdist W₁ h1 W₂ h2 g₁ g₂
  have h := ArtinGaloisProofs.SplitInversionFormula.at_one Q hSC hDy hs hdist (rightTranslate_mem_whittakerModel₃ h1 g₁) (rightTranslate_mem_whittakerModel₃ h2 g₂)
  simp only [one_mul] at h
  rw [← h, QS.SplitWhittakerOfTestFunction]
  congr 1; funext b
  congr 1
  rw [unipotentMatrix_eq_unipotentChart_val, ← Matrix.coe_units_inv, ← Matrix.coe_units_inv, ← Units.val_mul, ← Units.val_mul, phi_val, phi_val]
  obtain ⟨k₁, rfl⟩ := ArtinGaloisProofs.SplitInversionFormula.up_surj Q g₁
  rw [← hdist W₁ h1 _ (rightTranslate_mem_whittakerModel₃ h2 ((Q.up k₁)⁻¹ * (uM b)⁻¹ * g₂)) k₁]
  congr 1; funext z; group

set_option maxHeartbeats 800000 in
theorem main (hB : MackeyCompactInductionSupercuspidal) (hS : SupercuspidalWhittakerMirabolicSupport) (hK : KirillovContainsFiniteDoubleCosetSupport) :
    FDOrthSt := by
  classical
  intro F k _ _ _ _ _ G Q m hN hNy e ϖ ψ₀ β L σ₁ σ₂ he hϖ hψ hβ hL hT hg2 hD W₁ h1 W₂ h2 e1 e2 hd1 hd2
  obtain ⟨σ, hsσ, hTσ⟩ := hB Q.x (m + 1) e ϖ ψ₀ β L (Nat.succ_pos m) he hϖ hψ hβ hL
  have hsc : σ₁.SC := sc_iso hTσ hT hsσ
  have hg1 : σ₁.Generic := ArtinGaloisProofs.LocalConverseTensorDual.sc_generic Q.D σ₁ m.succ_pos hsc
  obtain ⟨ω₁, hω₁⟩ := ArtinGaloisProofs.a5_cc.cc_of σ₁
  obtain ⟨ω₂, hω₂⟩ := ArtinGaloisProofs.a5_cc.cc_of σ₂
  have hW := inversion hS G Q m hN hNy σ₁ σ₂ hsc hD W₁ h1 W₂ h2
  obtain ⟨C', hC'c, hC'u, hC's⟩ := test_cpt hS Q.D.cont Q.D.ne hsc hD h1 h2
  have hl : IsLocallyConstant fun g : Q.x.G (m + 1) => Q.SplitTestFunctionOfWhittaker W₁ W₂ g.val := phi_lc hD h1 h2
  have hH : HasCompactSupport (cut (Q.SplitTestFunctionOfWhittaker W₁ W₂)) := cut_cs m.succ_pos hC'c hC'u fun g h => (hC's _ h).2
  obtain ⟨C, C0, hC⟩ := unipotent_integral_eq_const_mul_haar Q.D (m + 1)
  obtain ⟨ci, -, hi⟩ := inv_int Q.x (m + 1)
  obtain ⟨ρ, ρ0, hρ⟩ := integral_pi_splitQuotientMeasure Q (m + 1)
  obtain ⟨κ, κ0, hκ⟩ := per_eq Q m
  obtain ⟨κ', κ'0, hκ'⟩ := kirillovForm_eq_mul_unipotentQuotientIntegral Q.D m
  obtain ⟨g0, hg0⟩ : ∃ g0, cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g0 ≠ 0 := by
    by_contra hh
    push Not at hh
    have h := (wp hρ hl hW ρ0 1 1).2
    have hz : ∀ b, Q.SplitTestFunctionOfWhittaker W₁ W₂ (uM b : Q.x.G (m + 1)).val = 0 := fun b => by
      have := hh (uM b)
      rwa [cut, if_pos] at this
      have e := sd_mul (d := uM b) (g := 1) (by rw [unipotentChart_val₂, det_one_add_strictUpper₂, norm_one])
      rw [mul_one] at e
      exact e.1.2 (sd_one m.succ_pos)
    simp only [inv_one, one_mul, mul_one, hz, zero_mul, integral_zero, e1, e2] at h
    exact inv_ne_zero ρ0 h.symm
  have hp : ∀ z, (ω₁ z : ℂ) * (ω₂ z : ℂ) = 1 := fun z => by
    have hne : Q.SplitTestFunctionOfWhittaker W₁ W₂ g0.val ≠ 0 := fun e => hg0 (by simp [cut, e])
    rw [phi_val] at hne
    have := per_inv hD h1 (rightTranslate_mem_whittakerModel₃ h2 g0) (RamanujanSelberg.blockScalarDiagonal (m + 1) z)
    rw [hκ, hκ] at this
    have e' : ∀ h : Q.x.G m, W₁ (dG h * RamanujanSelberg.blockScalarDiagonal (m + 1) z) * W₂ (dG h * RamanujanSelberg.blockScalarDiagonal (m + 1) z * g0) =
        ((ω₁ z : ℂ) * ω₂ z) * (W₁ (dG h) * W₂ (dG h * g0)) := fun h => by
      rw [whittaker_mul_scalar_eq_centralChar hω₁ h1, mul_assoc (dG h), ArtinGaloisProofs.a5_e1b.scalarMatrix_mul_eq_mul, ← mul_assoc, whittaker_mul_scalar_eq_centralChar hω₂ h2]
      ring
    simp only [e'] at this
    rw [intN_mul ((ω₁ z : ℂ) * ω₂ z) (fun h : Q.x.G m => W₁ (dG h) * W₂ (dG h * g0))] at this
    rw [mul_left_comm] at this
    rw [hκ] at hne
    exact mul_eq_right₀ hne |>.1 this
  have hd : ∀ (W : Q.x.G (m + 1) → ℂ),
      (∀ g, W g ≠ 0 → ∃ j : ℤ, ‖g.val.det‖ = (Q.x.q : ℝ) ^ ((m + 1 : ℤ) * j)) →
      ∀ g, W g ≠ 0 → ∃ j : ℤ, ‖g.val.det‖ = (Q.x.q : ℝ) ^ (((m + 1 : ℕ) : ℤ) * j) := fun W h g hg => by
    obtain ⟨j, hj⟩ := h g hg
    exact ⟨j, by push_cast; exact hj⟩
  let L := fun u₁ u₂ : Q.x.G (m + 1) → ℂ =>
    ∫ g, cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ g.val) ∂hG Q.x (m + 1)
  let V₁ := WeightedFunction Q.Dm ω₂ W₁
  let V₂ := WeightedFunction Q.Dm ω₁ W₂
  have I1 : ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹, ∃ a, ∀ h : Q.x.G m,
      ∫ g, cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g * conj (u₂ (dG h * g)) ∂hG Q.x (m + 1) = a * V₁ (dG h) := fun u₂ hu₂ => by
    obtain ⟨a, ha⟩ := at₁ C0 hC hl hH (fun g₁ g₂ => (wp hρ hl hW ρ0 g₁ g₂).2) hu₂
    exact ⟨a, fun h => move hω₁ hω₂ hp h1 hu₂ Q.Dm (hd W₁ hd1) ha (dG h)⟩
  have I2 : ∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∃ a, ∀ h : Q.x.G m,
      ∫ g, cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g⁻¹ * conj (u₁ (dG h * g)) ∂hG Q.x (m + 1) = a * V₂ (dG h) := fun u₁ hu₁ => by
    obtain ⟨a, ha⟩ := at₂ C0 hC hl hH (fun g₁ g₂ => (wp hρ hl hW ρ0 g₁ g₂).1) hu₁
    exact ⟨a, fun h => move hω₂ hω₁ (fun z => by rw [mul_comm]; exact hp z) h2 hu₁ Q.Dm (hd W₂ hd2) ha (dG h)⟩
  let J₁ := fun u : Q.x.G (m + 1) → ℂ => AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => V₁ (dG h) * conj (u (dG h))
  let J₂ := fun u : Q.x.G (m + 1) → ℂ => AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => V₂ (dG h) * conj (u (dG h))
  have A1 : ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹, ∃ a, ∀ u₁ ∈ σ₁.Wh Q.D.ψ, L u₁ u₂ = a * J₁ u₁ := fun u₂ hu₂ => by
    obtain ⟨a, ha⟩ := I1 u₂ hu₂
    exact ⟨_, fun u₁ hu₁ => split₁ hS hsc hκ (cut_lc hl) hH hu₁ hu₂ ha⟩
  have A2 : ∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∃ a, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹, L u₁ u₂ = a * J₂ u₂ := fun u₁ hu₁ => by
    obtain ⟨a, ha⟩ := I2 u₁ hu₁
    exact ⟨_, fun u₂ hu₂ => split₂ hS hsc hD hκ hi (cut_lc hl) hH hu₁ hu₂ ha⟩
  have L0 : L W₁ W₂ ≠ 0 := by
    have e : L W₁ W₂ = ∫ g, cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g * conj (cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g) ∂hG Q.x (m + 1) :=
      integral_congr_ae (.of_forall fun g => by simp only [cut]; split_ifs <;> simp)
    rw [e, ← integral_mul_left_eq_self (μ := hG Q.x (m + 1))
      (fun g => cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g * conj (cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g)) g0]
    exact haar_pos ((cut_lc hl).comp_continuous (continuous_const_mul g0))
      (hH.comp_homeomorph (Homeomorph.mulLeft g0)) (by simpa using hg0)
  have cs1 : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := Q.x.v) fun h : Q.x.G m => V₁ (dG h) :=
    cs_wt _ _ (sc_cs hS Q.D.cont Q.D.ne hsc h1)
  have cs2 : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := Q.x.v) fun h : Q.x.G m => V₂ (dG h) := by
    obtain ⟨a, ha⟩ := I2 W₁ h1
    have a0 : a ≠ 0 := fun a0 => L0 ((split₂ hS hsc hD hκ hi (cut_lc hl) hH h1 h2 ha).trans (by simp [a0]))
    obtain ⟨s, r, c, hfs⟩ := fsum (hH.comp_homeomorph (Homeomorph.inv (Q.x.G (m + 1))))
      (fun g : Q.x.G (m + 1) => fun h : Q.x.G m => conj (W₁ (dG h * g)))
      ((cut_lc hl).comp_continuous continuous_inv) (isLocallyConstant_conj_whittaker_dG_mul h1)
    have hv : (fun h : Q.x.G m => V₂ (dG h)) =
        fun h : Q.x.G m => ∑ i ∈ s, (a⁻¹ * c i) * conj (W₁ (dG h * r i)) := funext fun h => by
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [eq_inv_mul_iff_mul_eq₀ a0, ← ha h]
      exact hfs fun η => η h
    rw [hv]
    exact (unipotentQuotientIntegral_linear_combination s _ _ fun i => cs_conj (sc_cs hS Q.D.cont Q.D.ne hsc (rightTranslate_mem_whittakerModel₃ h1 (r i)))).1
  obtain ⟨Wb₁, hb1, eb1⟩ : ∃ Wb ∈ σ₁.Wh Q.D.ψ, ∀ h : Q.x.G m, Wb (dG h) = V₁ (dG h) := by
    let D' : LocalCorrespondence.Ms Q.x := { Q.D with ϖ := Q.Dm.ϖ, unif := Q.Dm.unif, dk := Q.Dm.dk, haarK := Q.Dm.haarK }
    exact exists_whittaker_weighted_kirillov hK D' hg1 ω₂ h1 cs1
  obtain ⟨Wb₂, hb2, eb2⟩ := exists_whittaker_weighted_kirillov hK Q.Dm hg2 ω₁ (hW := by rw [Q.hDm.1]; exact h2) cs2
  rw [Q.hDm.1] at hb2
  obtain ⟨p₁, p₁0, hp₁⟩ := pos_pair Q.Dm Q.D ω₂ cs1 e1 (isLocallyConstant_of_mem_whittakerModel h1) eb1 κ'0 (hκ' Wb₁ W₁)
  obtain ⟨p₂, p₂0, hp₂⟩ := pos_pair Q.Dm Q.D ω₁ cs2 e2 (isLocallyConstant_of_mem_whittakerModel h2) eb2 κ'0 (hκ' Wb₂ W₂)
  have k₁ : ∀ u, kirD Q.D Wb₁ u = κ' * J₁ u := fun u => by simp only [hκ', eb1, J₁]
  have k₂ : ∀ u, kirD Q.D Wb₂ u = κ' * J₂ u := fun u => by simp only [hκ', eb2, J₂, V₂]
  have hZ : ∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
      Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) = C * L u₁ u₂ := fun u₁ hu₁ u₂ hu₂ => by
    have e : cut (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) =
        fun g : Q.x.G (m + 1) => cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ g.val) := funext fun g => by
      simp only [cut]; split_ifs <;> simp
    rw [haarModCentre_eq_cut, e]
    exact hC _ ((cut_lc hl).continuous.mul (Complex.continuous_conj.comp (phi_lc hD hu₁ hu₂).continuous)) hH.mul_right
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker W₁ W₂ s)) = r := by
    refine unipotentQuotientIntegral_nonneg₂ Q.D fun g => ?_
    split_ifs
    · refine ⟨∫ b, Complex.normSq (Q.SplitTestFunctionOfWhittaker W₁ W₂ (Q.uT b * g.val)) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx),
        integral_nonneg fun b => Complex.normSq_nonneg _, ?_⟩
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun b => Complex.mul_conj _)
    · exact ⟨0, le_rfl, by simp⟩
  have rne : r ≠ 0 := fun e => mul_ne_zero C0 L0 (by
    rw [← hZ W₁ h1 W₂ h2, hr, e, Complex.ofReal_zero])
  have one : Wb₁ 1 * Wb₂ 1 = 1 := by
    have u := eb1 1
    have v := eb2 1
    simp only [map_one, V₁, Wt_one, e1, e2] at u v
    rw [u, v, mul_one]
  refine ⟨r / (p₁ * p₂), div_pos (r0.lt_of_ne' rne) (mul_pos p₁0 p₂0), Wb₁, hb1, Wb₂, hb2, one,
    fun u₁ hu₁ u₂ hu₂ => ?_⟩
  obtain ⟨a, ha⟩ := A1 u₂ hu₂
  obtain ⟨b, hb⟩ := A2 W₁ h1
  have key : L u₁ u₂ * (J₁ W₁ * J₂ W₂) = L W₁ W₂ * (J₁ u₁ * J₂ u₂) := by
    have := (ha W₁ h1).symm.trans (hb u₂ hu₂)
    rw [ha u₁ hu₁, hb W₂ h2]
    linear_combination (J₁ u₁ * J₂ W₂) * this
  have hr' : (r : ℂ) = C * L W₁ W₂ := hr.symm.trans (hZ W₁ h1 W₂ h2)
  have q₁ : (p₁ : ℂ) = κ' * J₁ W₁ := hp₁.symm.trans (k₁ W₁)
  have q₂ : (p₂ : ℂ) = κ' * J₂ W₂ := hp₂.symm.trans (k₂ W₂)
  have n₁ : J₁ W₁ ≠ 0 := right_ne_zero_of_mul (q₁ ▸ Complex.ofReal_ne_zero.2 p₁0.ne')
  have n₂ : J₂ W₂ ≠ 0 := right_ne_zero_of_mul (q₂ ▸ Complex.ofReal_ne_zero.2 p₂0.ne')
  rw [hZ u₁ hu₁ u₂ hu₂, k₁, k₂]
  push_cast
  rw [hr', q₁, q₂]
  field_simp
  linear_combination key

end ArtinGaloisProofs.DeepPlaceOrthogonality

theorem ArtinGalois.EllipticWhittakerLocal.d7Orth_holds : ArtinGalois.EllipticWhittakerLocal.D7Orth := by
  unfold ArtinGalois.EllipticWhittakerLocal.D7Orth
  intro _ hB _ hS hK _ _ _ _ _ _ _ _
  exact ArtinGaloisProofs.DeepPlaceOrthogonality.main hB hS hK

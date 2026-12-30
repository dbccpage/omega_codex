import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PairingSplits
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalFixedPlace
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

set_option maxHeartbeats 800000 in
theorem main (hS : SupercuspidalWhittakerMirabolicSupport) (hA : SplitWhittakerProductFormula (F := F) (k := k)) : SplitFixedPlaceWhittakerVectors (F := F) (k := k) := by
  classical
  intro G Q m hN hNy σ₁ σ₂ ω hsc hg1 hg2 hω hD
  obtain ⟨J, ho, hK, hJ⟩ := exists_J (x := Q.x) Q.D.cont Q.D.ne (m + 1)
  have hc' : Continuous (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) := by
    show Continuous fun a : Q.x.K => Q.D.ψ (-a)
    exact Q.D.cont.comp continuous_neg
  obtain ⟨W₁, h1, d1', e1⟩ := delta hg1 Q.D.cont Q.D.ne ho hK hJ
  obtain ⟨W₂, h2, d2', e2⟩ := delta hg2 hc' (inv_ne_one.2 Q.D.ne) ho hK fun u hu => by
    rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, hJ u hu, inv_one]
  have hW := hA G Q m hN hNy σ₁ σ₂ hsc hD W₁ h1 W₂ h2
  have hT := test hS Q.D.cont Q.D.ne hsc hD hω h1 h2
  refine ⟨W₁, h1, W₂, h2, e1, e2, hT, hW, ?_⟩
  obtain ⟨C', hC'c, hC'u, hC's⟩ := test_cpt hS Q.D.cont Q.D.ne hsc hD h1 h2
  have hl : IsLocallyConstant fun g : Q.x.G (m + 1) => Q.SplitTestFunctionOfWhittaker W₁ W₂ g.val := phi_lc hD h1 h2
  have hH : HasCompactSupport (cut (Q.SplitTestFunctionOfWhittaker W₁ W₂)) := cut_cs m.succ_pos hC'c hC'u fun g h => (hC's _ h).2
  obtain ⟨C, C0, hC⟩ := unipotent_integral_eq_const_mul_haar Q.D (m + 1)
  obtain ⟨ci, -, hi⟩ := inv_int Q.x (m + 1)
  obtain ⟨ρ, ρ0, hρ⟩ := integral_pi_splitQuotientMeasure Q (m + 1)
  obtain ⟨κ, κ0, hκ⟩ := per_eq Q m
  obtain ⟨κ', κ'0, hκ'⟩ := kirillovForm_eq_mul_unipotentQuotientIntegral Q.D m
  have cs1 : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := Q.x.v) fun h : Q.x.G m => W₁ (dG h) := sc_cs hS Q.D.cont Q.D.ne hsc h1
  have hcj := dl_conj h1 h2 d1' d2'
  have hd1 : ∀ h : Q.x.G m, W₁ (dG h) ≠ 0 → ‖h.val.det‖ = 1 := fun h => norm_det_eq_one_of_isDeltaVector_ne_zero hK d1'
  have hd2 : ∀ h : Q.x.G m, W₂ (dG h) ≠ 0 → ‖h.val.det‖ = 1 := fun h => norm_det_eq_one_of_isDeltaVector_ne_zero hK d2'
  let I₁ := fun u : Q.x.G (m + 1) → ℂ => AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W₁ (dG h) * conj (u (dG h))
  let I₂ := fun u : Q.x.G (m + 1) → ℂ => AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W₂ (dG h) * conj (u (dG h))
  have P0 : I₁ W₁ ≠ 0 := LocalHarmonicAnalysis.Ja.integralModUnipotent_mul_conj_ne_zero cs1 (by simp [e1])
  have P2 : I₂ W₂ = I₁ W₁ := congrArg AutomorphicRepresentationsGL.intN (funext fun h => by simp [hcj, mul_comm])
  let L := fun u₁ u₂ : Q.x.G (m + 1) → ℂ =>
    ∫ g, cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ g.val) ∂hG Q.x (m + 1)
  have A1 : ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹, ∃ a, ∀ u₁ ∈ σ₁.Wh Q.D.ψ, L u₁ u₂ = a * I₁ u₁ := fun u₂ hu₂ => by
    obtain ⟨a, ha⟩ := inner₁ C0 hC hl hH (fun g₁ g₂ => (wp hρ hl hW ρ0 g₁ g₂).2) hu₂ hd1
    exact ⟨_, fun u₁ hu₁ => split₁ hS hsc hκ (cut_lc hl) hH hu₁ hu₂ ha⟩
  have A2 : ∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∃ a, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹, L u₁ u₂ = a * I₂ u₂ := fun u₁ hu₁ => by
    obtain ⟨a, ha⟩ := inner₂ C0 hC hl hH (fun g₁ g₂ => (wp hρ hl hW ρ0 g₁ g₂).1) hu₁ hd2
    exact ⟨_, fun u₂ hu₂ => split₂ hS hsc hD hκ hi (cut_lc hl) hH hu₁ hu₂ ha⟩
  have hL : ∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
      L u₁ u₂ * (I₁ W₁ * I₂ W₂) = L W₁ W₂ * (I₁ u₁ * I₂ u₂) := fun u₁ hu₁ u₂ hu₂ => by
    obtain ⟨a, ha⟩ := A1 u₂ hu₂
    obtain ⟨b, hb⟩ := A2 W₁ h1
    have := (ha W₁ h1).symm.trans (hb u₂ hu₂)
    rw [ha u₁ hu₁, hb W₂ h2]
    linear_combination (I₁ u₁ * I₂ W₂) * this
  have hZ : ∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
      Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) = C * L u₁ u₂ := fun u₁ hu₁ u₂ hu₂ => by
    have e : cut (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) =
        fun g : Q.x.G (m + 1) => cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ g.val) := funext fun g => by
      simp only [cut]; split_ifs <;> simp
    rw [haarModCentre_eq_cut, e]
    exact hC _ ((cut_lc hl).continuous.mul (Complex.continuous_conj.comp (phi_lc hD hu₁ hu₂).continuous)) hH.mul_right
  have hphi1 : Q.SplitTestFunctionOfWhittaker W₁ W₂ (1 : Q.x.G (m + 1)).val ≠ 0 := by
    rw [phi_val, hκ]
    simp only [mul_one, hcj]
    exact mul_ne_zero κ0 P0
  have L0 : L W₁ W₂ ≠ 0 := by
    have e : L W₁ W₂ = ∫ g, cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g * conj (cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g) ∂hG Q.x (m + 1) :=
      integral_congr_ae (.of_forall fun g => by simp only [cut]; split_ifs <;> simp)
    rw [e]
    exact haar_pos (cut_lc hl) hH (by rw [cut, if_pos (sd_one m.succ_pos)]; exact hphi1)
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker W₁ W₂ s)) = r := by
    refine unipotentQuotientIntegral_nonneg₂ Q.D fun g => ?_
    split_ifs
    · refine ⟨∫ b, Complex.normSq (Q.SplitTestFunctionOfWhittaker W₁ W₂ (Q.uT b * g.val)) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx),
        integral_nonneg fun b => Complex.normSq_nonneg _, ?_⟩
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun b => Complex.mul_conj _)
    · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨p, p0, hp⟩ : ∃ p : ℝ, 0 ≤ p ∧ kirD Q.D W₁ W₁ = p := by
    refine unipotentQuotientIntegral_nonneg₂ Q.D fun g => ?_
    exact sq_nn _
  have pne : p ≠ 0 := fun e => mul_ne_zero κ'0 P0 (by
    have h := hκ' W₁ W₁
    rw [hp, e, Complex.ofReal_zero] at h
    exact h.symm)
  have rne : r ≠ 0 := fun e => mul_ne_zero C0 L0 (by
    rw [← hZ W₁ h1 W₂ h2, hr, e, Complex.ofReal_zero])
  set lam := r / (p * p) with hlam
  have lam0 : 0 < lam := div_pos (r0.lt_of_ne' rne) (mul_pos (p0.lt_of_ne' pne) (p0.lt_of_ne' pne))
  refine ⟨lam, lam0, W₁, h1, fun g => (lam : ℂ) * W₂ g, const_mul_mem_whittakerModel₂ h2 _, fun u₁ hu₁ u₂ hu₂ => ?_, by simp [e1, e2]⟩
  have k2 : kirD Q.D (fun g => (lam : ℂ) * W₂ g) u₂ = (lam : ℂ) * (κ' * I₂ u₂) := by
    rw [hκ']
    refine Eq.trans ?_ (mul_left_comm κ' (lam : ℂ) (I₂ u₂))
    refine congrArg (κ' * ·) (Eq.trans ?_ (intN_mul (lam : ℂ) fun h : Q.x.G m => W₂ (dG h) * conj (u₂ (dG h))))
    exact congrArg AutomorphicRepresentationsGL.intN (funext fun h => mul_assoc _ _ _)
  rw [hκ' W₁ u₁, k2, hZ u₁ hu₁ u₂ hu₂]
  have hp' : (p : ℂ) = κ' * I₁ W₁ := hp.symm.trans (hκ' W₁ W₁)
  have hr' : (r : ℂ) = C * L W₁ W₂ := hr.symm.trans (hZ W₁ h1 W₂ h2)
  have h := hL u₁ hu₁ u₂ hu₂
  rw [P2] at h
  rw [hlam]
  push_cast
  rw [hp', hr']
  show κ' * I₁ u₁ * (C * L W₁ W₂ / (κ' * I₁ W₁ * (κ' * I₁ W₁)) * (κ' * I₂ u₂)) = C * L u₁ u₂
  field_simp
  linear_combination -h

end ArtinGaloisProofs.SupercuspidalFixedPlace

open ArtinGalois.EllipticWhittakerLocal in
theorem ArtinGalois.EllipticWhittakerLocal.splitFixedPlaceWhittakerOfProduct_holds {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] :
    ArtinGalois.EllipticWhittakerLocal.SplitFixedPlaceWhittakerOfProduct (F := F) (k := k) := fun _ hS hA => ArtinGaloisProofs.SupercuspidalFixedPlace.main hS hA

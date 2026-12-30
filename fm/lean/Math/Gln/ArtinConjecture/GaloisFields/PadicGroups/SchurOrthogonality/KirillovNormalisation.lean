import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.FactoredPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.SupercuspidalGeneric
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false

theorem kirillovIntegral_zero {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    {Q : QS G} {m : ℕ} (u : Q.x.G (m + 1) → ℂ) : KirillovIntegral (Q := Q) (fun _ => 0) u = 0 := by
  have := intN_mul (x := Q.x) (m := m) 0 fun h : Q.x.G m => u (dG h)
  simp only [zero_mul] at this
  simp only [KirillovIntegral, zero_mul]
  exact this

theorem orth : ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
    (Q : QS G) (m : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.SC → σ₁.IsDual σ₂ →
    (∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1) → Q.Dist σ₁ σ₂ →
    ∃ b : ℝ, 0 < b ∧ ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, ∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
      Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) = (b : ℂ) * (kirD Q.D W₁ u₁ * kirD Q.D W₂ u₂) := by
  intro F k _ _ _ _ _ G Q m hN hNy σ₁ σ₂ hsc hdu hω' hD
  obtain ⟨ω, hω, hn⟩ := hω'
  obtain ⟨ω₂, hω₂, hn₂⟩ := dual_cc hdu hω hn
  have hS := ArtinGalois.EllipticWhittakerLocal.supercuspidalWhittakerMirabolicSupport_holds
  obtain ⟨C, C0, hC⟩ := unipotent_integral_eq_const_mul_haar Q.D (m + 1)
  obtain ⟨ci, -, hi⟩ := inv_int Q.x (m + 1)
  obtain ⟨ρ, ρ0, hρ⟩ := integral_pi_splitQuotientMeasure Q (m + 1)
  obtain ⟨κ, κ0, hκ⟩ := per_eq Q m
  obtain ⟨κ', κ'0, hκ'⟩ := kirillovForm_eq_mul_unipotentQuotientIntegral Q.D m
  have E := fun {W₁ W₂ u₁ u₂ : Q.x.G (m + 1) → ℂ} (h1 : W₁ ∈ σ₁.Wh Q.D.ψ) (h2 : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹)
      (hu1 : u₁ ∈ σ₁.Wh Q.D.ψ) (hu2 : u₂ ∈ σ₂.Wh Q.D.ψ⁻¹) =>
    eqs hN hNy hsc hD hω hn hω₂ hn₂ C0 hC ρ0 hρ hκ hi h1 h2 hu1 hu2
  have hc' : Continuous (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) := by
    show Continuous fun a : Q.x.K => Q.D.ψ (-a)
    exact Q.D.cont.comp continuous_neg
  obtain ⟨J, ho, hK, hJ⟩ := exists_J (x := Q.x) Q.D.cont Q.D.ne (m + 1)
  have hJ' : ∀ u ∈ J, (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) (supA u.val) = 1 := fun u hu => by
    rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, hJ u hu, inv_one]
  have hg1 := ArtinGalois.EllipticWhittakerLocal.sCGenSt_holds Q.x (m + 1) σ₁ (by omega) hsc Q.D.ψ Q.D.cont Q.D.ne
  obtain ⟨δ₁, hd1, d1, f1⟩ := delta' hg1 Q.D.cont Q.D.ne ho hK hJ
  have P0 : KirillovIntegral (Q := Q) δ₁ δ₁ ≠ 0 := LocalHarmonicAnalysis.Ja.integralModUnipotent_mul_conj_ne_zero (sc_cs hS Q.D.cont Q.D.ne hsc hd1) (by simp [f1])
  have K0 : conj κ * ρ⁻¹ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 κ0) (inv_ne_zero ρ0)
  set M := ci * J₁ (Q := Q) δ₁ δ₁ / KirillovIntegral (Q := Q) δ₁ δ₁ with hM
  have hJ2 : ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹, J₂ (Q := Q) W₂ u₂ = M * KirillovIntegral (Q := Q) W₂ u₂ := by
    intro W₂ h2 u₂ hu2
    have e := (E hd1 h2 hd1 hu2).1.symm.trans (E hd1 h2 hd1 hu2).2
    have e' : J₂ (Q := Q) W₂ u₂ * KirillovIntegral (Q := Q) δ₁ δ₁ = ci * J₁ (Q := Q) δ₁ δ₁ * KirillovIntegral (Q := Q) W₂ u₂ :=
      mul_left_cancel₀ K0 (by linear_combination e)
    rw [hM, div_mul_eq_mul_div, eq_div_iff P0]
    linear_combination e'
  set Λc := conj κ * ρ⁻¹ * M / (κ' * κ') with hΛ
  have hall : ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, ∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
      Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) = Λc * (kirD Q.D W₁ u₁ * kirD Q.D W₂ u₂) := by
    intro W₁ h1 W₂ h2 u₁ hu1 u₂ hu2
    rw [(E h1 h2 hu1 hu2).1, hJ2 W₂ h2 u₂ hu2, hκ', hκ', hΛ]
    simp only [KirillovIntegral]
    field_simp
  by_cases hz : ∃ W ∈ σ₂.Wh Q.D.ψ⁻¹, W ≠ 0
  · obtain ⟨δ₂, hd2, d2, f2⟩ := delta' hz hc' (inv_ne_one.2 Q.D.ne) ho hK hJ'
    have hcj := dl_conj hd1 hd2 d1 d2
    obtain ⟨p, p0, hp⟩ : ∃ p : ℝ, 0 ≤ p ∧ kirD Q.D δ₁ δ₁ = p := by
      refine unipotentQuotientIntegral_nonneg₂ Q.D fun g => ?_
      exact sq_nn _
    have pne : p ≠ 0 := fun e => mul_ne_zero κ'0 P0 (by
      have h := hκ' δ₁ δ₁
      rw [hp, e, Complex.ofReal_zero] at h
      exact h.symm)
    have hp2 : kirD Q.D δ₂ δ₂ = p := by
      rw [hκ', ← hp, hκ']
      exact congrArg (κ' * ·) (congrArg AutomorphicRepresentationsGL.intN (funext fun h => by simp [hcj, mul_comm]))
    have hl := phi_lc hD hd1 hd2
    obtain ⟨C', hC'c, hC'u, hC's⟩ := test_cpt hS Q.D.cont Q.D.ne hsc hD hd1 hd2
    have hH : HasCompactSupport (cut (Q.SplitTestFunctionOfWhittaker δ₁ δ₂)) := cut_cs m.succ_pos hC'c hC'u fun g h => (hC's _ h).2
    have hphi1 : Q.SplitTestFunctionOfWhittaker δ₁ δ₂ (1 : Q.x.G (m + 1)).val ≠ 0 := by
      rw [phi_val, hκ]
      simp only [mul_one, hcj]
      exact mul_ne_zero κ0 P0
    have L0 : ∫ g, cut (Q.SplitTestFunctionOfWhittaker δ₁ δ₂) g * conj (cut (Q.SplitTestFunctionOfWhittaker δ₁ δ₂) g) ∂hG Q.x (m + 1) ≠ 0 :=
      haar_pos (cut_lc hl) hH (by rw [cut, if_pos (sd_one m.succ_pos)]; exact hphi1)
    have hZ0 : Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker δ₁ δ₂ s * conj (Q.SplitTestFunctionOfWhittaker δ₁ δ₂ s)) =
        C * ∫ g, cut (Q.SplitTestFunctionOfWhittaker δ₁ δ₂) g * conj (cut (Q.SplitTestFunctionOfWhittaker δ₁ δ₂) g) ∂hG Q.x (m + 1) := by
      have e : cut (fun s => Q.SplitTestFunctionOfWhittaker δ₁ δ₂ s * conj (Q.SplitTestFunctionOfWhittaker δ₁ δ₂ s)) =
          fun g : Q.x.G (m + 1) => cut (Q.SplitTestFunctionOfWhittaker δ₁ δ₂) g * conj (cut (Q.SplitTestFunctionOfWhittaker δ₁ δ₂) g) := funext fun g => by
        simp only [cut]; split_ifs <;> simp
      rw [haarModCentre_eq_cut, e]
      exact hC _ ((cut_lc hl).continuous.mul (Complex.continuous_conj.comp (cut_lc hl).continuous)) hH.mul_right
    obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker δ₁ δ₂ s * conj (Q.SplitTestFunctionOfWhittaker δ₁ δ₂ s)) = r := by
      refine unipotentQuotientIntegral_nonneg₂ Q.D fun g => ?_
      split_ifs
      · refine ⟨∫ b, Complex.normSq (Q.SplitTestFunctionOfWhittaker δ₁ δ₂ (Q.uT b * g.val)) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx),
          integral_nonneg fun b => Complex.normSq_nonneg _, ?_⟩
        rw [← integral_complex_ofReal]
        exact integral_congr_ae (.of_forall fun b => Complex.mul_conj _)
      · exact ⟨0, le_rfl, by simp⟩
    have rne : r ≠ 0 := fun e => mul_ne_zero C0 L0 (by rw [← hZ0, hr, e, Complex.ofReal_zero])
    have pc : (p : ℂ) ≠ 0 := by exact_mod_cast pne
    have hΛ' : Λc = ((r / (p * p) : ℝ) : ℂ) := by
      have h := hall δ₁ hd1 δ₂ hd2 δ₁ hd1 δ₂ hd2
      rw [hr, hp, hp2] at h
      push_cast
      rw [eq_div_iff (mul_ne_zero pc pc)]
      linear_combination -h
    refine ⟨r / (p * p), div_pos (r0.lt_of_ne' rne) (mul_pos (p0.lt_of_ne' pne) (p0.lt_of_ne' pne)),
      fun W₁ h1 W₂ h2 u₁ hu1 u₂ hu2 => ?_⟩
    rw [hall W₁ h1 W₂ h2 u₁ hu1 u₂ hu2, hΛ']
  · refine ⟨1, one_pos, fun W₁ h1 W₂ h2 u₁ hu1 u₂ hu2 => ?_⟩
    have hW0 : W₂ = fun _ => 0 := not_not.1 fun h => hz ⟨W₂, h2, h⟩
    have hk0 : kirD Q.D W₂ u₂ = 0 := by
      rw [hκ', hW0]
      exact mul_eq_zero_of_right _ (kirillovIntegral_zero (Q := Q) u₂)
    rw [hall W₁ h1 W₂ h2 u₁ hu1 u₂ hu2, hk0]
    simp

end ArtinGaloisProofs.SplitSchurOrthogonality

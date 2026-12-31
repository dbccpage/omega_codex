import Gln.ArtinConjecture.GaloisFields.LFunctions.GammaFactors.StripHolomorphy
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
open Complex MeasureTheory

namespace ArtinGaloisProofs.GammaFactorHolomorphy₂
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

theorem q_two (x : LocalCorrespondence.LF) : 2 ≤ x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem norm_cpow_mul_I_and_neg_eq_one {q : ℝ} (hq : 0 < q) (y : ℝ) : ‖(q : ℂ) ^ (y * I)‖ = 1 ∧ ‖(q : ℂ) ^ (-(y * I))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.norm_cpow_eq_rpow_re_of_pos hq]
  simp

theorem good_of_form {A : ℝ} {m : ℕ} {M : Fin m → Multiset ℂ} {c : Fin m → ℂ} {P : ℂ → ℂ}
    (hP : ∀ X, P X = ∏ b, ((M b).map fun α => 1 - α * c b * X).prod) (hc : ∀ b, ‖c b‖ = 1)
    (hM : ∀ b, ∀ α ∈ M b, ‖α‖ ≤ A) : ∃ d, Good A d P :=
  ⟨_, good_congr (good_roots M c fun b α hα => by rw [norm_mul, hc b, mul_one]; exact hM b α hα) rfl
    (fun X => (hP X).symm)⟩

theorem unit_smul {N : ℕ} (z : Circle) (g : Matrix.unitaryGroup (Fin N) ℂ) :
    star ((z : ℂ) • g.val) * ((z : ℂ) • g.val) = 1 := by
  rw [star_smul, smul_mul_smul_comm, Matrix.UnitaryGroup.star_mul_self]
  have : star (z : ℂ) * (z : ℂ) = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Circle.norm_coe]; simp
  rw [this, one_smul]

theorem unit_one {N : ℕ} (g : Matrix.unitaryGroup (Fin N) ℂ) : star g.val * g.val = 1 :=
  Matrix.UnitaryGroup.star_mul_self g

theorem fac_pack {x : LocalCorrespondence.LF} {θ A : ℝ} (hθ : 0 < θ) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    (hGU : GamUnr) (D : LocalCorrespondence.Ms x) {m : ℕ} (σ : LocalCorrespondence.Irr x m) (hgen : σ.Generic) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    (hN : ∃ d, Good A d (fun X => LocalCorrespondence.detOn (1 - X • (rr x m σ).ρ Φ) (rr x m σ).inertiaInvariantsKerMonodromy))
    (hD : ∀ Vd : LocalCorrespondence.WD x m, (rr x m σ).IsDual Vd → ∃ d, Good A d (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy))
    (hA0 : 0 ≤ A) (hA : A ≤ (x.q : ℝ) ^ ((1 : ℝ) / 2 - θ)) (N : ℕ) (hmN : m ≤ N) :
    ∃ B : ℝ → ℝ, ∀ K, 0 ≤ K → ∀ (τ : LocalCorrespondence.Irr x N) (ts : Multiset ℂ), Multiset.card ts = N → (∀ t ∈ ts, ‖t‖ = 1) →
      (rr x N τ).IsTemperedParameter → ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums τ (psum ts) →
      DifferentiableOn ℂ (fun s => ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ (1 / 2 + s)) (strip K θ) ∧
      (∀ s ∈ strip K θ, ‖ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ (1 / 2 + s)‖ ≤ B K) ∧
      ∀ τ' : LocalCorrespondence.Irr x N, τ.IsDual τ' → ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums τ' (psum (ts.map (·⁻¹))) := by
  obtain ⟨c₀, e, f, hG⟩ := hGU a ε rr hL x D m σ hgen
  obtain ⟨Vd, hVd⟩ := dual_ex (rr x m σ)
  obtain ⟨d₁, h₁⟩ := hN
  obtain ⟨d₂, h₂⟩ := hD Vd hVd
  refine ⟨fun K => gammaFactorBound x.q θ K c₀ N ((N : ℤ) * f) A d₁ d₂, fun K hK τ ts hc hts hT hU => ?_⟩
  have hnz := (norm_inv_eq_one_and_ne_zero_of_norm_eq_one ts hts).2.1
  obtain ⟨heps, hform, hdual⟩ := hG N τ ts hmN hc hnz hT hU
  have hfs := fac_strip (q_two x) hθ hK D σ (rr x m σ) Vd Φ c₀ e f h₁ h₂ hA0 hA τ ts hts hc
    (hform Φ hΦ Vd hVd) heps
  exact ⟨hfs.1, hfs.2, hdual⟩

end ArtinGaloisProofs.GammaFactorHolomorphy₂

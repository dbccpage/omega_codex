import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.InverseNorm
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalApproximationMahlerBound
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.LatticeDeterminant
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)

namespace SmallNrm

omit [Fact (7 ≤ p)] [HasQuad K] [NeZero N] in
theorem monom_add (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (y : GL (Fin N) K) :
    monom m (fun σ => D σ + N) y = MahlerMonomialBounds.psi (fun _ => (N : ℤ)) y.val.det * monom m D y := by
  rw [MahlerMonomialBounds.monom_eq, MahlerMonomialBounds.monom_eq, ← mul_assoc]
  congr 1
  have d0 : y.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det y).ne_zero
  simp only [MahlerMonomialBounds.psi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← zpow_add₀ ((map_ne_zero _).2 d0)]
  congr 1
  ring

omit [Fact (7 ≤ p)] [HasQuad K] [NeZero N] in
theorem monom_twist (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (a x b : GL (Fin N) K) :
    monom m D (a * x⁻¹ * b) * MahlerMonomialBounds.psi (fun _ => -(N : ℤ)) x.val.det =
      MahlerMonomialBounds.psi (fun _ => -(N : ℤ)) (a.val.det * b.val.det) * monom m (fun σ => D σ + N) (a * x⁻¹ * b) := by
  have d0 : x.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det x).ne_zero
  have a0 : a.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det a).ne_zero
  have b0 : b.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det b).ne_zero
  have hd : (a * x⁻¹ * b).val.det = a.val.det * (x.val.det)⁻¹ * b.val.det := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [monom_add, hd, ← mul_assoc, mul_comm (monom m D _)]
  congr 1
  have e : MahlerMonomialBounds.psi (fun _ => -(N : ℤ)) x.val.det = MahlerMonomialBounds.psi (fun _ => (N : ℤ)) (x.val.det)⁻¹ := by
    rw [MahlerMonomialBounds.psi_inv]
  rw [e, show MahlerMonomialBounds.psi (fun _ => -(N : ℤ)) (a.val.det * b.val.det) = MahlerMonomialBounds.psi (fun _ => (N : ℤ)) (a.val.det * b.val.det)⁻¹ by
    rw [MahlerMonomialBounds.psi_inv], ← MahlerMonomialBounds.psi_mul]
  congr 1
  field_simp

omit [Fact (7 ≤ p)] [HasQuad K] [NeZero N] in
theorem mahlerCoeff_const_mul {I : Type} [Fintype I] (z : I → ℂ_[p]) (c : ℂ_[p]) (f : (I →₀ ℕ) → ℂ_[p]) (n : I →₀ ℕ) :
    Vec.mahlerCoefficient z (fun k => c * f k) n = c * Vec.mahlerCoefficient z f n := by
  change Vec.pair (c • f) _ = c * Vec.pair f _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem mahler (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ)
    (D : Emb p K → ℤ) (n : Vec.Two N F →₀ ℕ),
    ‖Vec.mahlerCoefficient (1 : Vec.Two N F → ℂ_[p]) (fun k => ext0 (fun x => monom m D (a * x⁻¹ * b) * algebraMap (NormalClosureIntegers K) ℂ_[p] (nrmInv x))
      (Vec.latPt (𝔉.b j) k)) n‖ ≤ (p : ℝ)⁻¹ ^ n.degree := by
  filter_upwards [mahler_fine_inv F 𝔉 0, Frame.eventually_norm_det_latPt 𝔉] with j hj hdet a ha b hb m D n
  have hab : ‖a.val.det * b.val.det‖ = 1 := by
    have h1 := ha.2
    have h2 := hb.2
    rw [Matrix.GeneralLinearGroup.val_det_apply] at h1 h2
    rw [norm_mul, h1, h2, one_mul]
  have eq : (fun k : Vec.Two N F →₀ ℕ => ext0 (fun x => monom m D (a * x⁻¹ * b) * algebraMap (NormalClosureIntegers K) ℂ_[p] (nrmInv x))
      (Vec.latPt (𝔉.b j) k)) = fun k : Vec.Two N F →₀ ℕ => MahlerMonomialBounds.psi (fun _ => -(N : ℤ)) (a.val.det * b.val.det) *
      ext0 (fun x => monom m (fun σ => D σ + N) (a * x⁻¹ * b)) (Vec.latPt (𝔉.b j) k) := by
    funext k
    have hk := hdet k
    have hu : IsUnit (Vec.latPt (𝔉.b j) k : Vec.Mat K N) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro h0
      rw [h0, norm_zero] at hk
      exact zero_ne_one hk
    obtain ⟨x, hx⟩ := hu
    rw [← hx] at hk ⊢
    simp only [ext0, Units.val_injective.extend_apply]
    rw [algebraMap_nrmInv x hk]
    exact monom_twist m D a x b
  rw [eq, mahlerCoeff_const_mul, norm_mul, MahlerMonomialBounds.norm_psi _ hab, one_mul]
  simpa using hj a ha b hb m (fun σ => D σ + N) n

end SmallNrm

end ArtinAllFieldsProofs.AnalyticPairing

import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovNorm
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.ShintaniFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CasselmanShalikaHeckeSums

section grp
variable {H : Type} [Group H] {U : Subgroup H}

theorem reps_mul {t k1 k2 : H} {J : Finset H} (h : DefiniteUnitaryGroup.IsReps U t J) (h1 : k1 ∈ U) (h2 : k2 ∈ U) :
    DefiniteUnitaryGroup.IsReps U (k1 * t * k2) J := by
  refine ⟨fun j hj => ?_, fun u hu w hw => ?_⟩
  · obtain ⟨u, hu, w, hw, rfl⟩ := h.1 j hj
    exact ⟨u * k1⁻¹, U.mul_mem hu (U.inv_mem h1), k2⁻¹ * w, U.mul_mem (U.inv_mem h2) hw, by group⟩
  · have := h.2 (u * k1) (U.mul_mem hu h1) (k2 * w) (U.mul_mem h2 hw)
    simpa only [mul_assoc] using this

theorem orbit_fn {t g k1 k2 : H} {J : Finset H} (hJ : DefiniteUnitaryGroup.IsReps U t J) (h1 : k1 ∈ U) (h2 : k2 ∈ U)
    (e : g = k1 * t * k2) (f : H → ℂ) (hf : ∀ x, ∀ k ∈ U, f (x * k) = f x) :
    ∑ᶠ (h : H ⧸ U) (_ : h ∈ MulAction.orbit U (g : H ⧸ U)), f (Quotient.out h) = ∑ x ∈ J, f x := by
  rw [RamanujanSelberg.HeckeCosetSatake.orbit_eq h1 h2 e hJ, finsum_mem_coe_finset, Finset.sum_image (RamanujanSelberg.HeckeCosetSatake.inj_on hJ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : x⁻¹ * (x : H ⧸ U).out ∈ U := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  show f (x : H ⧸ U).out = f x
  rw [show (x : H ⧸ U).out = x * (x⁻¹ * (x : H ⧸ U).out) by group, hf _ _ this]
end grp

section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : AdelicSymplecticBasics.Pl F}
open SymplecticTransfer LocalHarmonicAnalysis.Sph UnitarySimilitudeShimura.HeckePolynomialTransfer

theorem tT {j : ℕ} (hj : j ≤ n) (T : Finset (Fin n)) (hT : T.card = j) :
    ∃ k1 ∈ IntegralGLSubgroup v (Fin n), ∃ k2 ∈ IntegralGLSubgroup v (Fin n), tμ n v (ind T) = k1 * tμ n v (ind (Lj n j)) * k2 := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq T (Lj n j) (by rw [hT, card_Lj hj])
  refine ⟨(permGL _ σ)⁻¹, inv_mem (permGL_mem (v := v) σ), permGL _ σ, permGL_mem (v := v) σ, ?_⟩
  rw [tμ_perm]
  congr 1; funext i
  simp only [Function.comp, ind, ← hσ, Finset.mem_map_equiv, Equiv.symm_apply_apply]

theorem heckeConstant_mul_card_eq_modulus {j : ℕ} (hj : j ≤ n) {J : Finset (GL (Fin n) (AdelicSymplecticBasics.Fv F v))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (tμ n v (ind (Lj n j))) J) (T : Finset (Fin n)) (hT : T.card = j) :
    (HeckeFormulaConstant v T : ℂ) * J.card = δnh v (ind (Lj n j)) := by
  obtain ⟨k1, h1, k2, h2, e⟩ := tT (v := v) hj T hT
  have hJ' : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (tμ n v (ind T)) J := e ▸ reps_mul hJ h1 h2
  have a := fib hJ' (integralCosetIndicator (tμ n v (ind (Lj n j)))) (fun g k hk => integralCosetIndicator_mul_right _ g hk)
  rw [sum_integralCosetIndicator hJ] at a
  have b := integral_eq_CT_mul_sum_powersetCard T (integralCosetIndicator (tμ n v (ind (Lj n j)))) (fun k hk g => integralCosetIndicator_mul_right _ g hk) (fun u hu S => integralCosetIndicator_unipotent_mul hu S)
  rw [hT, sum_eq_single (Lj n j) (fun S hS ne => by
      simp only [integralCosetIndicator]; rw [if_neg fun h => ne (eq_lastIndices_of_mem_integralGL (v := v) (u := 1) unitriangular_one (by simpa using h)), mul_zero])
    (fun h => (h (mem_powersetCard.2 ⟨subset_univ _, card_Lj hj⟩)).elim)] at b
  have c : integralCosetIndicator (tμ n v (ind (Lj n j))) (tμ n v (ind (Lj n j))) = 1 := by simp [integralCosetIndicator]
  rw [c, mul_one] at b
  rw [b] at a
  have d0 : (δnh v (ind (Lj n j)) : ℂ) ≠ 0 := by exact_mod_cast (δnh_pos _).ne'
  push_cast at a
  field_simp at a
  linear_combination -a

theorem integral_hecke_eq_eigenvalue_mul {j : ℕ} (hj : j ≤ n) {J : Finset (GL (Fin n) (AdelicSymplecticBasics.Fv F v))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (tμ n v (ind (Lj n j))) J) {W : GL (Fin n) (AdelicSymplecticBasics.Fv F v) → ℂ}
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, W (g * k) = W g) (c : ℂ)
    (hs : ∀ g, ∑ x ∈ J, W (g * x) = (δnh v (ind (Lj n j)) : ℂ) * c * W g)
    (T : Finset (Fin n)) (hT : T.card = j) (g : GL (Fin n) (AdelicSymplecticBasics.Fv F v)) :
    ∫ k : IntegralGLSubgroup v (Fin n), W (g * (k * tμ n v (ind T))) ∂normalizedHaar _ Set.univ = HeckeFormulaConstant v T * c * W g := by
  obtain ⟨k1, h1, k2, h2, e⟩ := tT (v := v) hj T hT
  have hJ' : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (tμ n v (ind T)) J := e ▸ reps_mul hJ h1 h2
  have a := fib hJ' (fun x => W (g * x)) (fun x k hk => by rw [← mul_assoc, hK k hk])
  rw [hs g] at a
  have hCT := heckeConstant_mul_card_eq_modulus hj hJ T hT
  have j0 : (J.card : ℂ) ≠ 0 := by
    intro h; rw [h, mul_zero] at hCT; exact (by exact_mod_cast (δnh_pos _).ne' : (δnh v (ind (Lj n j)) : ℂ) ≠ 0) hCT.symm
  apply mul_left_cancel₀ j0
  linear_combination -a - c * W g * hCT
end loc
end ArtinGaloisProofs.CasselmanShalikaHeckeSums

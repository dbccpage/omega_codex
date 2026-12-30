import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
open NumberField Matrix MeasureTheory Finset
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open SymplecticTransfer LocalHarmonicAnalysis.Sph UnitarySimilitudeShimura.HeckePolynomialTransfer
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : RamanujanSelberg.Pl K}

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem isCasselmanShalika_of_hecke {ψ : AddChar (AdelicSymplecticBasics.Fv K v) Circle} (hψ : Unram v ψ) {α : Fin n → ℂ} (h0 : ∀ i, α i ≠ 0) {W : GLv (Fin n) v → ℂ}
    (h1 : W 1 = 1) (hK : ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, W (g * k) = W g) (hN : ∀ u, UniT u → ∀ g, W (u * g) = ψ (supA u.val) * W g)
    (he : ∀ ϖ, RamanujanSelberg.Unif v ϖ → ∀ i ≤ n, ∀ g, ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v n) ((RamanujanSelberg.blockScalarDiagonal i ϖ : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n), W (g * h.out) =
      √(RamanujanSelberg.q v) ^ (i * (n - i)) * (AutomorphicRepresentationsGL.ms α).esymm i * W g) : IsCasselmanShalika ψ α W := by
  classical
  have hK' : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, W (g * k) = W g := RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL (v := v) (n := n) ▸ hK
  refine RankinSelbergTheory.cs_of hK' hN fun μ => ?_
  rw [shintani hψ h0 hK' hN (fun T g => ?_) μ, h1, one_mul]
  have hj : T.card ≤ n := by simpa using T.card_le_univ
  obtain ⟨k1, k2, J, a, b, e, hJ⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := n) (unif v) val_unif T.card hj
  have sum : ∑ x ∈ J, W (g * x) = δnh v (ind (Lj n T.card)) * es T.card α * W g := by
    have := he (unif v) val_unif T.card hj g
    rw [RamanujanSelberg.HeckeCosetSatake.orbit_eq a b e hJ, finsum_mem_coe_finset, sum_image (RamanujanSelberg.HeckeCosetSatake.inj_on hJ), Finset.esymm_map_val] at this
    rw [RamanujanSelberg.HeckeCosetSatake.delta _ hj, Complex.ofReal_pow]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) this
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) x
    rw [hk, ← mul_assoc, hK _ k.2]
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hJ
  have perm (f : GLv (Fin n) v → ℂ) (hf : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), f (g * k) = f g) :
      ∫ k : IntegralGLSubgroup v (Fin n), f (k * tμ n v (ind (Lj n T.card))) ∂normalizedHaar _ Set.univ = ∫ k : IntegralGLSubgroup v (Fin n), f (k * tμ n v (ind T)) ∂normalizedHaar _ Set.univ := by
    obtain ⟨σ, hσ⟩ := ind_perm (card_Lj hj)
    rw [← hσ, ← tμ_perm, ← integral_mul_right_eq_self _ (⟨permGL _ σ, permGL_mem σ⟩ : IntegralGLSubgroup v (Fin n))]
    simp only [Subgroup.coe_mul, ← mul_assoc, hf _ _ (permGL_mem σ), mul_inv_cancel_right]
  have iW : ∀ x, ∀ k ∈ IntegralGLSubgroup v (Fin n), W (g * (x * k)) = W (g * x) := fun x k hk => by rw [← mul_assoc, hK' k hk]
  have fa := UnitarySimilitudeShimura.HeckePolynomialTransfer.fib hJ (fun x => W (g * x)) iW
  have fb := UnitarySimilitudeShimura.HeckePolynomialTransfer.fib hJ _ fun g k hk => integralCosetIndicator_mul_right (tμ n v (ind (Lj n T.card))) g hk
  rw [perm (fun x => W (g * x)) iW, sum] at fa
  rw [sum_integralCosetIndicator hJ, perm _ fun g k hk => integralCosetIndicator_mul_right _ g hk, integral_eq_CT_mul_sum_powersetCard T _ (fun k hk g => integralCosetIndicator_mul_right _ g hk) fun u hu S => integralCosetIndicator_unipotent_mul hu S,
    sum_eq_single (Lj n T.card) (fun S hS ne => by
      simp only [integralCosetIndicator]; rw [if_neg fun h => ne (eq_lastIndices_of_mem_integralGL (v := v) (u := 1) UnitarySimilitudeShimura.HeckePolynomialTransfer.unitriangular_one (by simpa using h)), mul_zero])
    (fun h => (h (mem_powersetCard.2 ⟨subset_univ _, card_Lj hj⟩)).elim)] at fb
  simp only [integralCosetIndicator, inv_mul_cancel, one_mem, if_true, mul_one, Complex.ofReal_inv] at fb
  have d0 : (δnh v (ind (Lj n T.card)) : ℂ) ≠ 0 := by exact_mod_cast (δnh_pos _).ne'
  have alg (d e w κ I C : ℂ) (d0 : d ≠ 0) (fa : d * e * w = κ * I) (fb : 1 = κ * (C * d⁻¹)) : I = C * e * w := by
    field_simp at fb
    apply mul_left_cancel₀ d0
    linear_combination I * fb - C * fa
  exact alg _ _ _ _ _ _ d0 fa fb

end ArtinSoluble.X.A12.Norm

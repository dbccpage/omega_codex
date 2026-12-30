import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.NormPrincipalUnits
import Gln.ArtinConjecture.GaloisFields.LocalFields.NormOfUnits.NormScaling
import Gln.ArtinConjecture.GaloisFields.LocalFields.NormOfUnits.MinpolyCoefficients
import Gln.ArtinConjecture.GaloisFields.LocalFields.NormOfUnits.NormCongruence
set_option autoImplicit false
noncomputable section
open ArtinGaloisProofs.normUnit in
theorem ArtinGalois.PrincipalUnitNorms.normUnit_holds : ArtinGalois.PrincipalUnitNorms.NormUnit := by
  unfold ArtinGalois.PrincipalUnitNorms.NormUnit
  intro z M j ϖz ϖM l hz _ hl m c hc
  unfold ArtinGalois.EllipticPrimeRank.Congr at hc ⊢
  let _ : Algebra z.K M.K := j.f.toAlgebra
  have hnm : j.nm c = Algebra.norm z.K c := rfl
  rw [hnm]
  by_cases hfin : Module.Finite z.K M.K
  swap
  · rw [Algebra.norm_eq_one_of_not_module_finite hfin, sub_self, norm_zero]
    exact norm_nonneg _
  obtain ⟨hρ, hd⟩ := unif_facts z ϖz hz
  have hϖ0 : (ϖz : z.K) ≠ 0 := ϖz.ne_zero
  have hlt : ∀ y : z.K, ‖y‖ < 1 → ‖j.f y‖ < 1 := fun y hy => map_lt_one j.f j.cont hy
  obtain ⟨β, hβ, hext⟩ := exists_rpow j.f hlt hϖ0 hρ hd
  have ht1 : ‖(ϖz : z.K) ^ m‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hρ.le
  have hft : j.f ((ϖz : z.K) ^ m) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ hϖ0)
  have hc' : ‖c - 1‖ ≤ ‖j.f ((ϖz : z.K) ^ m)‖ := by
    rw [map_pow, norm_pow, hl, ← norm_pow, ← pow_mul]; exact hc
  have hu : ‖(c - 1) / j.f ((ϖz : z.K) ^ m)‖ ≤ 1 := by
    rw [norm_div]; exact div_le_one_of_le₀ hc' (norm_nonneg _)
  have hcu : c = 1 + algebraMap z.K M.K ((ϖz : z.K) ^ m) * ((c - 1) / j.f ((ϖz : z.K) ^ m)) := by
    rw [RingHom.algebraMap_toAlgebra, mul_div_cancel₀ _ hft]; ring
  have hcoeff := coeff_le_one hϖ0 hρ hβ (fun a => by rw [RingHom.algebraMap_toAlgebra]; exact hext a) hu
  rw [hcu]
  exact norm_one_add _ hcoeff ht1

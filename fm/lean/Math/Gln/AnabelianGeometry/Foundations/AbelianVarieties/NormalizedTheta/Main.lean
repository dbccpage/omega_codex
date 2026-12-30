import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.MultiplierRationality
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.PowerExpansion
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.MaximalValuation

noncomputable section
open Classical

namespace PadicSections.G.ZarhinThetaJacobians
open PadicSections.G.ThetaVarieties

theorem lFunctionRoots_of_theta_inputs (hQq : Qq) (hC0 : C0) (hS0a : S0a) (hS3 : S3) (hDv : Dv) : NormalisedThetaValuesBounded := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT
  haveI : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hcl, -⟩ := hC0 p K k Ω hp hU
  haveI : IsAlgClosed (k0 K k Ω) := hcl.1
  have hcx := (hQq p K k Ω hp hU h T hT).1
  have hQ := (hQq p K k Ω hp hU h T hT).2
  have hN2 : 2 ≤ p + 1 := by have := hp.two_le; omega
  have hNp : ¬ p ∣ p + 1 := fun hd => hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).1 hd)
  haveI : Finite (T.TorsionQuotient (p + 1)) := (hDv p K k Ω hp hU h T hT (p + 1) hNp).2.1
  letI : Fintype (T.TorsionQuotient (p + 1)) := Fintype.ofFinite _
  obtain ⟨b, a, hb, ha, hexp⟩ := LiftExpansion.expand hp hU hC0 hS0a hS3 hDv hT hN2 hNp
  have hq' : ∀ x, ∃ q' : Ω, q' ∈ k0 K k Ω ∧ q' ^ ((p + 1) ^ 2) = T.cx ((p + 1) • b x) := by
    intro x
    have hm := FixedPointsNsmul.thetaMultiplier_mem_base_of_galoisFixed₂ hp hU hC0 hT (show (p + 1) • b x ∈ T.Λ from (hb x).1)
      (FixedPointsNsmul.galoisFixed_nsmul₄ (hb x).2 (p + 1))
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨_, hm⟩ : k0 K k Ω)
      (by positivity : 0 < (p + 1) ^ 2)
    exact ⟨r, r.2, by simpa using congrArg (fun t : k0 K k Ω => (t : Ω)) hr⟩
  choose q' hq'k hq'e using hq'
  have hQb : ∀ x, IsNormalisingRoot p T (b x) (q' x) := fun x => ⟨p + 1, hNp, (hb x).1, hq'e x⟩
  have hN1 : 0 < (p + 1) ^ 2 - 1 := by
    have : 4 ≤ (p + 1) ^ 2 := by nlinarith
    omega
  have hγ : ∀ x, ∃ γ : Ω, γ ∈ k0 K k Ω ∧ γ ^ ((p + 1) ^ 2 - 1) = a x * q' x := by
    intro x
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
      (⟨_, mul_mem (ha x) (hq'k x)⟩ : k0 K k Ω) hN1
    exact ⟨r, r.2, by simpa using congrArg (fun t : k0 K k Ω => (t : Ω)) hr⟩
  choose γ hγk hγe using hγ
  refine ⟨Finset.univ.image γ, ?_, ?_⟩
  · intro z hz
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
    obtain ⟨x, rfl⟩ := hz
    exact hγk x
  intro w X q hXq
  obtain ⟨n, hn, hnX, -⟩ := id hXq
  have hm : ¬ p ∣ n * (p + 1) := fun hd => (hp.dvd_mul.1 hd).elim hn hNp
  haveI : Finite (T.TorsionQuotient (n * (p + 1))) := (hDv p K k Ω hp hU h T hT _ hm).2.1
  obtain ⟨Z0, q0, hZ0m, hZ0, hmax⟩ := MaximalExistence.max_exists hp hT.o1 hcx hQ w hm
  have hXm : X ∈ T.TorsionPreimageSubgroup (n * (p + 1)) := by
    show (n * (p + 1)) • X ∈ T.Λ
    rw [mul_comm, mul_smul]; exact T.Λ.nsmul_mem hnX _
  have hbm : ∀ x, b x ∈ T.TorsionPreimageSubgroup (n * (p + 1)) := by
    intro x
    show (n * (p + 1)) • b x ∈ T.Λ
    rw [mul_smul]; exact T.Λ.nsmul_mem (hb x).1 _
  have hX := hmax X q hXm hXq
  obtain ⟨x1, hx1⟩ := Finite.exists_max (fun x => w.valuation (a x * q' x))
  have hq0 := LatticeCharacterShift.q_ne hZ0
  have key : (T.ϑ Z0 / q0) ^ ((p + 1) ^ 2) = ∑ x, (a x * q' x) *
      (T.ϑ ((p + 1) • Z0 + b x) / (q0 ^ ((p + 1) ^ 2) * q' x * T.χx ((p + 1) • b x) Z0)) := by
    rw [div_pow, hexp Z0, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := LatticeCharacterShift.q_ne (hQb x)
    have h2 := LatticeCharacterShift.χx_ne T ((p + 1) • b x) Z0
    have h3 : q0 ^ ((p + 1) ^ 2) ≠ 0 := pow_ne_zero _ hq0
    field_simp
  have hbound : w.valuation (T.ϑ Z0 / q0) ^ ((p + 1) ^ 2) ≤
      w.valuation (a x1 * q' x1) * w.valuation (T.ϑ Z0 / q0) := by
    rw [← map_pow, key]
    apply Valuation.map_sum_le
    intro x _
    rw [map_mul]
    have hQx := hQ (p + 1) Z0 (b x) q0 (q' x) hZ0 (hQb x) (hb x).1
    have hmem : (p + 1) • Z0 + b x ∈ T.TorsionPreimageSubgroup (n * (p + 1)) :=
      (T.TorsionPreimageSubgroup _).add_mem ((T.TorsionPreimageSubgroup _).nsmul_mem hZ0m _) (hbm x)
    exact mul_le_mul' (hx1 x) (hmax _ _ hmem hQx)
  refine ⟨γ x1, Finset.mem_image_of_mem γ (Finset.mem_univ x1), le_trans hX ?_⟩
  by_cases hM : w.valuation (T.ϑ Z0 / q0) = 0
  · rw [hM]; exact zero_le'
  have hsplit : w.valuation (T.ϑ Z0 / q0) ^ ((p + 1) ^ 2 - 1) * w.valuation (T.ϑ Z0 / q0) ≤
      w.valuation (a x1 * q' x1) * w.valuation (T.ϑ Z0 / q0) := by
    rw [pow_sub_one_mul (by positivity)]; exact hbound
  have h4 := mul_le_mul' hsplit (le_refl (w.valuation (T.ϑ Z0 / q0))⁻¹)
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hM, mul_one, mul_one] at h4
  apply LatticeCharacterShift.pow_le_of (Nat.pos_iff_ne_zero.1 hN1)
  rw [← map_pow w.valuation (γ x1), hγe x1]
  exact h4

end PadicSections.G.ZarhinThetaJacobians

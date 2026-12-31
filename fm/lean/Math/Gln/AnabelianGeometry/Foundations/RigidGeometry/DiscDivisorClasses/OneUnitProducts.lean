import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.OneUnits
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ParameterNonvanishing
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace LinearFactorCoefficients
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
theorem coeff_linearFactor (X : DiscExpansionDatum M k τ r) {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K) (ex : F →+* K)
    (hex : ∀ a, C.co (ex a) = X.e a) (j : Fin (r + 1)) (z : Ω) (hta : X.ta j ≠ 0) :
    C.co (ex ((X.ta j - algebraMap Ω F z) / X.ta j)) j = C.co (C.pt j (b.j z)) j := by
  have e1 : (X.ta j - algebraMap Ω F z) / X.ta j = 1 - algebraMap Ω F z * (X.ta j)⁻¹ := by field_simp
  have hT : C.co (ex (X.ta j)) j = Pi.single (1 : ℤ) 1 := by rw [hex]; exact (X.pl.2.2.2 j).2.2.2
  have hinv : C.co (ex (X.ta j)⁻¹) j = Pi.single (-1 : ℤ) 1 :=
    OneUnitCoefficients.coinv C.toLr j _ _ hT (by rw [← map_mul, mul_inv_cancel₀ hta, map_one])
  have hz : C.co (ex (algebraMap Ω F z)) j = fun i => if i = 0 then b.j z else 0 := by
    rw [hex]; exact congrFun (X.xp.1 z) j
  have hm : C.co (ex (algebraMap Ω F z) * ex (X.ta j)⁻¹) j = Pi.single (-1 : ℤ) (b.j z) := by
    funext n
    have h1 := C.mu (ex (algebraMap Ω F z)) (ex (X.ta j)⁻¹) j n
    rw [hz, hinv] at h1
    have h2 := hasSum_single (f := fun i : ℤ => (if i = 0 then b.j z else 0) * (Pi.single (-1 : ℤ) (1 : ℂ_[l]) : ℤ → ℂ_[l]) (n - i))
      (0 : ℤ) (fun i hi => by rw [if_neg hi, zero_mul])
    rw [h1.unique h2]
    simp only [if_true, sub_zero, Pi.single_apply]
    split_ifs <;> simp
  funext i
  rw [e1, map_sub, map_one, map_mul, map_sub, Pi.sub_apply, Pi.sub_apply, congrFun hm i, OneUnitCoefficients.coeff_pt, OneUnitCoefficients.co1]
  simp
theorem coeff_pt_of_ne {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K) (j j' : Fin (r + 1)) (z : ℂ_[l])
    (h : j ≠ j') : C.co (C.pt j' z) j = C.co 1 j := by
  rw [OneUnitCoefficients.coeff_pt, OneUnitCoefficients.co1]
  funext i
  simp [Pi.single_eq_of_ne h]
theorem dvP (Q : Fin (r + 1) → Ω → HPlace Ω F) (m : DiscPoint b r →₀ ℤ) (P : HPlace Ω F) :
    DiscPointDivisor Q m P = ∑ p ∈ m.support, m p * ((if Q p.1.1 p.1.2 = P then 1 else 0) - (if Q p.1.1 0 = P then 1 else 0)) := by
  unfold DiscPointDivisor
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro p _
  simp [Finsupp.single_apply]
theorem prod_toNat_mul_inv_eq_prod_zpow {ι G : Type} [CommGroup G] (m : ι →₀ ℤ) (a : ι → G) :
    (m.prod fun p n => a p ^ n.toNat) * (m.prod fun p n => a p ^ (-n).toNat)⁻¹ = m.prod fun p n => a p ^ n := by
  simp only [Finsupp.prod]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
  congr 1
  omega
theorem isOneUnit_pow {K : Type} [NormedCommRing K] (C : Ce K) (u : Kˣ) (hu : U1 (u : K)) (n : ℕ) : U1 ((u ^ n : Kˣ) : K) := by
  induction n with
  | zero => simp [U1]
  | succ n ih => rw [pow_succ, Units.val_mul]; exact OneUnitCoefficients.isOneUnit_mul C ih hu
theorem u1prod {ι K : Type} [NormedCommRing K] (C : Ce K) (s : Finset ι) (a : ι → Kˣ) (g : ι → ℕ) (h : ∀ i, U1 (a i : K)) :
    U1 ((∏ i ∈ s, a i ^ g i : Kˣ) : K) := by
  induction s using Finset.induction_on with
  | empty => simp [U1]
  | insert i s hi ih => rw [Finset.prod_insert hi, Units.val_mul]; exact OneUnitCoefficients.isOneUnit_mul C (isOneUnit_pow C _ (h i) _) ih
theorem prod_zpow_eq_zpow_sum₂ {ι G : Type} [CommGroupWithZero G] (a : G) (ha : a ≠ 0) (s : Finset ι) (g : ι → ℤ) :
    ∏ i ∈ s, a ^ g i = a ^ (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]
end LinearFactorCoefficients
end PadicSections.G.LocalCurveModels

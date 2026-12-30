import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingNorm.Closedness
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3O1
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem tilt_pow_prime_bijective (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : Function.Bijective (fun a : B => a ^ l) :=
  (Classical.choose_spec D.uf.2.1).perf

def TiltFrobeniusInv (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : B →+* B where
  toFun := Function.surjInv (tilt_pow_prime_bijective D).2
  map_one' := by
    apply (tilt_pow_prime_bijective D).1
    simp only [Function.surjInv_eq (tilt_pow_prime_bijective D).2, one_pow]
  map_mul' a b := by
    apply (tilt_pow_prime_bijective D).1
    simp only [Function.surjInv_eq (tilt_pow_prime_bijective D).2, mul_pow]
  map_zero' := by
    apply (tilt_pow_prime_bijective D).1
    simp only [Function.surjInv_eq (tilt_pow_prime_bijective D).2, zero_pow (Fact.out : l.Prime).ne_zero]
  map_add' a b := by
    have := tilt_charP D
    apply (tilt_pow_prime_bijective D).1
    simp only [Function.surjInv_eq (tilt_pow_prime_bijective D).2, add_pow_char]

theorem tiltFrobeniusInv_pow (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (y : B) : TiltFrobeniusInv D y ^ l = y :=
  Function.surjInv_eq (tilt_pow_prime_bijective D).2 y

theorem tiltFrobeniusInv_iterate_mem (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (n : ℕ) (x : B) (hx : x ∈ O) : (⇑(TiltFrobeniusInv D))^[n] x ∈ O := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  have hl : l.Prime := Fact.out
  rw [hT.mem]
  have h := (hT.mem x).1 hx
  have e : ‖sh ((⇑(TiltFrobeniusInv D))^[n] x)‖ ^ (l ^ n) = ‖sh x‖ := by
    rw [← norm_pow, ← map_pow, iterate_root_pow_eq_self _ (tiltFrobeniusInv_pow D)]
  rw [← e] at h
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hl.ne_zero)).1 h

def IntegralFrobeniusInvPow (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (n : ℕ) : O →+* O :=
  ((TiltFrobeniusInv D ^ n).comp O.subtype).codRestrict O (fun x => by
    rw [RingHom.comp_apply, RingHom.coe_pow]; exact tiltFrobeniusInv_iterate_mem D n x x.2)

theorem integralFrobeniusInvPow_coe (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (n : ℕ) (b : O) : ((IntegralFrobeniusInvPow D n b : O) : B) = (⇑(TiltFrobeniusInv D))^[n] b := by
  simp [IntegralFrobeniusInvPow, RingHom.coe_pow]

theorem integralFrobeniusInvPow_add_pow (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (i m : ℕ) (b : O) : IntegralFrobeniusInvPow D (i + m) b ^ (l ^ m) = IntegralFrobeniusInvPow D i b := by
  apply Subtype.ext
  simp only [SubmonoidClass.coe_pow, integralFrobeniusInvPow_coe]
  exact iterate_root_add_pow _ (tiltFrobeniusInv_pow D) i m _

theorem integralFrobeniusInvPow_zero (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (b : O) : IntegralFrobeniusInvPow D 0 b = b := by
  apply Subtype.ext; simp [integralFrobeniusInvPow_coe]

theorem coe_teichmuller_zero (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) :
    ((te 0 : D.A) : R) = 0 := by
  have hw1 : ‖(ϖ : ℂ_[l])‖ < 1 := D.uf.1.2.1
  have h0 : ‖sh ((0 : O) : B)‖ ≤ ‖(ϖ : ℂ_[l])‖ := by simp
  have h1 : ∀ n : ℕ, ‖((te 0 : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) := by
    intro n
    have e : te (0 : O) = te 0 ^ (n + 1) := by rw [← map_pow, zero_pow (Nat.succ_ne_zero n)]
    have e2 : ((te 0 : D.A) : R) = ((te 0 : D.A) : R) ^ (n + 1) := by
      conv_lhs => rw [e]
      simp
    rw [e2]
    exact (norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_teichmuller_le_of_norm_sharp_le D te θ hB 0 h0) _)
  have hlim : Tendsto (fun n : ℕ => ‖(ϖ : ℂ_[l])‖ ^ (n + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hw1).comp (tendsto_add_atTop_nat 1)
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim (Eventually.of_forall h1))

theorem exists_prime_eq_uniformiser_mul (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : ∃ u ∈ D.A, ((l : ℕ) : R) = D.al ϖ * u := by
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  have hcn : ‖((((l : ℕ) : k.1) / ϖ : k.1) : ℂ_[l])‖ ≤ 1 := by
    have e : (((((l : ℕ) : k.1) / ϖ : k.1)) : ℂ_[l]) = ((l : ℕ) : ℂ_[l]) / (ϖ : ℂ_[l]) := by simp
    rw [e, norm_div]
    have hw : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast hϖ)
    rw [div_le_one hw]
    exact norm_prime_le_norm_uniformizer D
  obtain ⟨hcA, -⟩ := D.cst _ hcn
  refine ⟨_, hcA, ?_⟩
  rw [← map_mul, mul_div_cancel₀ _ hϖ]
  simp

theorem al_uniformiser_mem (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : D.al ϖ ∈ D.A :=
  (D.cst ϖ D.uf.1.2.1.le).1
end P3O1
end PadicSections.G.LocalCurveModels

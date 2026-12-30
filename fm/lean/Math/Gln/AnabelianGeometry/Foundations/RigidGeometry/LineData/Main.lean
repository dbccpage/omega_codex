import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineData.DenominatorInverse
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineData.Reduction
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem Gc_holds (hL3 : L3) : AllTermsHaveIntegralCoeffs := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' a ε E T W
  have hAc : IsClosed (S.C.A : Set S.K) := isClosed_subring_A₂ S.C.toCe
  have hBc : IsClosed (S.C.B : Set S.K) := S.C.um.2.2.2
  have hcS := fun s => (hL3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C).2.1 s 1
  have hcW := fun s => (hL3 r' (IntegerSubring₃ k) S.K W.K S'.D W.C).2.1 s 1
  obtain ⟨hSh, hp0A, hp0A', hp1B, -, hp1B', hp2c, hp2c'⟩ := T.sh
  obtain ⟨hxA, hyA, hxn, hyn, -, hxj⟩ := hSh
  have hcr : ∀ {s : S.K}, s ∈ S.C.c.range → s ∈ S.C.B := by rintro s ⟨t, rfl⟩; exact (hcS t).2.1
  have hpTR : ∀ i : Fin 3, i ≠ 0 → (T.p i).1 ∈ IntegralRationalCoeffSubring S S.C.B ∧ (T.p i).2 ∈ IntegralRationalCoeffSubring S S.C.B := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact ⟨⟨hp1B, (T.on 1).1⟩, ⟨hp1B', (T.on 1).2.1⟩⟩
    · exact ⟨⟨hcr hp2c, (T.on 2).1⟩, ⟨hcr hp2c', (T.on 2).2.1⟩⟩
  have hU : ∀ i : Fin 3, i ≠ 0 → ∀ j, T.e j = 0 → Un S.C.B ((T.p i).1 - S.C.c (S'.C.co T.x j 0)) := by
    intro i hi j hj
    have := (T.on i).2.2.2.2 j hj
    rwa [if_neg hi] at this
  have hU0 : ∀ j, T.e j = 0 → Un S.C.A ((T.p 0).1 - S.C.c (S'.C.co T.x j 0)) := by
    intro j hj
    have := (T.on 0).2.2.2.2 j hj
    rwa [if_pos rfl] at this
  obtain ⟨y0, hy0, e0⟩ := termDenominator_inv T W 0 S.C.A hAc (fun s => (hcS s).1) hU0 ⟨hp0A, (T.on 0).1⟩
  obtain ⟨y1, hy1, e1⟩ := termDenominator_inv T W 1 S.C.B hBc (fun s => (hcS s).2.1) (hU 1 (by decide)) (hpTR 1 (by decide)).1
  obtain ⟨y2, hy2, e2⟩ := termDenominator_inv T W 2 S.C.B hBc (fun s => (hcS s).2.1) (hU 2 (by decide)) (hpTR 2 (by decide)).1
  have hxk : ∀ j n, S'.C.co T.x j n ∈ k.1 := fun j n => ((hxj j).1 n).1
  have hyk : ∀ j n, S'.C.co T.y j n ∈ k.1 := fun j n => ((hxj j).1 n).2.1
  refine ⟨fun i => ?_, ?_, ?_, ?_, psi_mem_of_rational_coeff_of_norm_le_one W _ hAc (fun s => (hcS s).1) hxk hxn, psi_mem_of_rational_coeff_of_norm_le_one W _ hAc (fun s => (hcS s).1) hyk hyn,
    psi_mem_of_rational_coeff_of_norm_le_one W _ hBc (fun s => (hcS s).2.1) hxk hxn, psi_mem_of_rational_coeff_of_norm_le_one W _ hBc (fun s => (hcS s).2.1) hyk hyn,
    const_mem_K_of_mem_integralRationalCoeffSubring W _ hAc ⟨hp0A, (T.on 0).1⟩, const_mem_K_of_mem_integralRationalCoeffSubring W _ hAc ⟨hp0A', (T.on 0).2.1⟩,
    fun i hi => ⟨const_mem_K_of_mem_integralRationalCoeffSubring W _ hBc (hpTR i hi).1, const_mem_K_of_mem_integralRationalCoeffSubring W _ hBc (hpTR i hi).2⟩,
    psi_mem_A hL3 W hxA, psi_mem_A hL3 W hyA, fun i => ⟨(hcW _).1, (hcW _).1⟩⟩
  · fin_cases i
    · exact IsUnit.of_mul_eq_one y0 e0
    · exact IsUnit.of_mul_eq_one y1 e1
    · exact IsUnit.of_mul_eq_one y2 e2
  · rw [ring_inverse_eq_of_mul_eq_one e0]; exact hy0
  · rw [ring_inverse_eq_of_mul_eq_one e1]; exact hy1
  · rw [ring_inverse_eq_of_mul_eq_one e2]; exact hy2
theorem Ga_of_unitFactorisation_of_idealsPointwise (hL3 : L3) (hEx : ProductPowerUnitFactorisation) (hP : ProductIdealsPointwise) : ExponentialIdealsStatement := modelCondition_of_hypotheses hEx (Id_of (Gc_holds hL3) hP)
end PadicSections.G.LocalCurveModels.Q

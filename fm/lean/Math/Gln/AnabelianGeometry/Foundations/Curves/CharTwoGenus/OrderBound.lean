import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.ExponentBound

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem valuation_pow_mul_le_unif_zpow (V : HPlace K Y) {t z f : Y} (ht : IsUnif V t) {A L : ℤ} (N : ℕ)
    (hz : V.1.valuation z = V.1.valuation t ^ A) (hf : V.1.valuation f ≤ V.1.valuation t ^ L) :
    V.1.valuation (z ^ N * f) ≤ V.1.valuation t ^ (A * N + L) := by
  rw [map_mul, map_pow, hz, ← zpow_natCast, ← zpow_mul, zpow_add₀ (Voc_unif_ne_zero V ht)]
  gcongr

theorem lSp_kloostermanPoleDivisor_le_span_kloostermanMonomial [IsAlgClosed K] [CharP K 2] {a : K} {z y : Y} (hz : Transcendental K z)
    (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (hgen : ∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y))
    (hrk : Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = 2)
    {P0 Pi : HPlace K Y} (hd : IsKloostermanPolePair K z y P0 Pi) (m : ℤ) :
    LSp (KloostermanPoleDivisor P0 Pi m) ≤
      Submodule.span K (Set.range fun x : (KloostermanExponentSet m) => KloostermanMonomial z y x) := by
  classical
  have hF := isFunField_of_kloosterman_equation hz hy hgen
  have hz0 : z ≠ 0 := by rintro rfl; exact hz isAlgebraic_zero
  rw [LSp, Submodule.span_le]
  intro f hf
  have hfL : InL (KloostermanPoleDivisor P0 Pi m) f := hf
  obtain ⟨N, r, s, hNs⟩ := laurent_decomp_of_integralWhereUnit hz hy hgen hrk (integralWhereUnit_of_mem_riemannRoch hF hd m hfL)
  have hsum := aeval_add_aeval_mul_eq_sum_kloostermanMonomial z y r s (max r.natDegree s.natDegree + 1) (by omega) (by omega)
  rw [hsum] at hNs
  set S := Finset.range (max r.natDegree s.natDegree + 1) ×ˢ (Finset.univ : Finset (Fin 2))
  obtain ⟨hne, -, -, -, -, hvPi, hvP0⟩ := hd
  have hunif := (PadicSections.V.CBaseT_base K Y hF).2.1
  obtain ⟨t, ht⟩ := hunif Pi
  obtain ⟨t0, ht0⟩ := hunif P0
  have hDPi : KloostermanPoleDivisor P0 Pi m Pi = 2 * m := by simp [KloostermanPoleDivisor, hne]
  have hDP0 : KloostermanPoleDivisor P0 Pi m P0 = 2 * m := by simp [KloostermanPoleDivisor, hne]
  have hb1 := valuation_pow_mul_le_unif_zpow Pi ht N (hvPi t ht).1 (by have := hfL Pi t ht; rwa [hDPi] at this)
  have hb2 := valuation_pow_mul_le_unif_zpow P0 ht0 N (hvP0 t0 ht0).1 (by have := hfL P0 t0 ht0; rwa [hDP0] at this)
  rw [hNs] at hb1 hb2
  have hinjPi : Function.Injective fun k : ℕ × Fin 2 => MonomialOrderAtInfty ((k.1 : ℤ), k.2) := by
    intro k k' h
    have := monomialOrderAtInfty_inj h
    simp only [Prod.mk.injEq, Nat.cast_inj] at this
    exact Prod.ext this.1 this.2
  have hinj0 : Function.Injective fun k : ℕ × Fin 2 => MonomialOrderAtZero ((k.1 : ℤ), k.2) := by
    intro k k' h
    have := monomialOrderAtZero_inj h
    simp only [Prod.mk.injEq, Nat.cast_inj] at this
    exact Prod.ext this.1 this.2
  have hP1 := le_order_of_valuation_sum_smul_le Pi ht (fun k : ℕ × Fin 2 => KloostermanMonomial z y ((k.1 : ℤ), k.2))
    (fun k => MonomialOrderAtInfty ((k.1 : ℤ), k.2)) hinjPi
    (fun k => valuation_kloostermanMonomial Pi ht (hvPi t ht).1 (hvPi t ht).2 _) S (PolyPairCoeff r s) _ hb1
  have hP2 := le_order_of_valuation_sum_smul_le P0 ht0 (fun k : ℕ × Fin 2 => KloostermanMonomial z y ((k.1 : ℤ), k.2))
    (fun k => MonomialOrderAtZero ((k.1 : ℤ), k.2)) hinj0
    (fun k => valuation_kloostermanMonomial P0 ht0 (hvP0 t0 ht0).1 (hvP0 t0 ht0).2 _) S (PolyPairCoeff r s) _ hb2
  have hfe : f = (z ^ N)⁻¹ * (z ^ N * f) := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz0), one_mul]
  show f ∈ Submodule.span K (Set.range fun x : (KloostermanExponentSet m) => KloostermanMonomial z y x)
  rw [hfe, hNs, Finset.mul_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [mul_smul_comm]
  by_cases hck : PolyPairCoeff r s k = 0
  · rw [hck, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hT := shifted_mem_kloostermanExponentSet (N := N) (m := m) k (hP1 k hk hck) (hP2 k hk hck)
  refine ⟨⟨_, hT⟩, ?_⟩
  show KloostermanMonomial z y ((k.1 : ℤ) - N, k.2) = _
  unfold KloostermanMonomial
  rw [sub_eq_add_neg, zpow_add₀ hz0, zpow_neg, zpow_natCast, zpow_natCast]
  ring

end G
end PadicSections

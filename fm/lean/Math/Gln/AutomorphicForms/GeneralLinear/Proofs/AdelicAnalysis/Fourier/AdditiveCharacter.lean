import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.Different

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicAdditiveCharacter₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem archAddChar_add (x y : EE k) : ee (x + y) = ee x * ee y := by
  simp only [ee, map_add, Complex.ofReal_add]
  rw [← Complex.exp_add]; congr 1; ring

theorem archAddChar_zero : ee (0 : EE k) = 1 := by simp [ee]

theorem norm_archAddChar (x : EE k) : ‖ee x‖ = 1 := by
  rw [ee, show 2 * (Real.pi : ℂ) * I * (Algebra.trace ℝ (EE k) x : ℂ) =
    ((2 * Real.pi * Algebra.trace ℝ (EE k) x : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_archAddChar : Continuous (ee (k := k)) :=
  Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (LinearMap.continuous_of_finiteDimensional _)))

theorem archAddChar_mixedEmbedding_integer (o : 𝓞 k) : ee (mixedEmbedding k (o : k)) = 1 := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace (L := ℚ) (R := ℤ) (RingOfIntegers.isIntegral_coe o))
  rw [ee, GeneralLinearForms.Proofs₂.AdelicFourierDifferent.tr_mix, ← hn]
  have : (((algebraMap ℤ ℚ n : ℚ) : ℝ) : ℂ) = (n : ℂ) := by simp
  rw [this, show 2 * (Real.pi : ℂ) * I * n = n * (2 * Real.pi * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem integralAdele_zero : IsIntegralAdele₂ (0 : Ad k) := fun v => by simp

theorem add_integralAdele (B : AdeleComponentProperties k) {x y : Ad k} (hx : IsIntegralAdele₂ x) (hy : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x + y) := fun v => by
  rw [map_add]; exact ((B.nrm v _).2.2 _).2.trans (max_le (hx v) (hy v))

theorem integral_adele_sub (B : AdeleComponentProperties k) {x y : Ad k} (hx : IsIntegralAdele₂ x) (hy : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x - y) := by
  rw [sub_eq_add_neg]; exact add_integralAdele B hx (GeneralLinearForms.Proofs₂.AdelicFourierDifferent.integralAdele_neg hy)

theorem psi_eq (B : AdeleComponentProperties k) {x : Ad k} {ξ : k} (h : IsIntegralAdele₂ (x - algebraMap k _ ξ)) :
    psi x = ee (pinf (x - algebraMap k _ ξ)) := by
  have hex : ∃ ξ : k, IsIntegralAdele₂ (x - algebraMap k _ ξ) := ⟨ξ, h⟩
  rw [psi, dif_pos hex]
  have hη : IsIntegralAdele₂ (x - algebraMap k _ hex.choose) := hex.choose_spec
  have hd : IsIntegralAdele₂ (algebraMap k (Ad k) (ξ - hex.choose)) := by
    have : algebraMap k (Ad k) (ξ - hex.choose) = (x - algebraMap k _ hex.choose) - (x - algebraMap k _ ξ) := by
      rw [map_sub]; ring
    rw [this]; exact integral_adele_sub B hη h
  obtain ⟨o, ho⟩ := ((B.alg _).2.2).1 hd
  have : x - algebraMap k _ hex.choose = (x - algebraMap k _ ξ) + algebraMap k _ (ξ - hex.choose) := by
    rw [map_sub]; ring
  rw [this, map_add, archAddChar_add, (B.alg _).1, ← ho, archAddChar_mixedEmbedding_integer, mul_one]

theorem psi_cont (B : AdeleComponentProperties k) (hS : ∀ x : Ad k, ∃ ξ : k, IsIntegralAdele₂ (x - algebraMap k _ ξ)) :
    Continuous (psi (k := k)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨ξ, hξ⟩ := hS x
  have hU : {y : Ad k | IsIntegralAdele₂ (y - algebraMap k _ ξ)} ∈ 𝓝 x :=
    (B.opn.isOpen.preimage (continuous_id.sub continuous_const)).mem_nhds hξ
  have hc : Continuous fun y : Ad k => ee (pinf (y - algebraMap k _ ξ)) :=
    continuous_archAddChar.comp (B.cont.1.comp (continuous_id.sub continuous_const))
  exact hc.continuousAt.congr (Filter.mem_of_superset hU fun y hy => (psi_eq B hy).symm)

theorem main : St_bas → St_sa → St_psi := by
  intro hB hsa k _ _
  have B := hB k
  have hS : ∀ x : Ad k, ∃ ξ : k, IsIntegralAdele₂ (x - algebraMap k _ ξ) := fun x => by
    obtain ⟨ξ, hξ, -⟩ := (hsa k).1 x
    refine ⟨-ξ, ?_⟩
    rw [map_neg, sub_neg_eq_add, add_comm]; exact hξ.2
  refine ⟨fun x y => ?_, fun x => ?_, psi_cont B hS, fun ξ => ?_, fun x hx => ?_⟩
  · obtain ⟨ξ, hξ⟩ := hS x
    obtain ⟨η, hη⟩ := hS y
    have h : IsIntegralAdele₂ (x + y - algebraMap k _ (ξ + η)) := by
      rw [show x + y - algebraMap k _ (ξ + η) = (x - algebraMap k _ ξ) + (y - algebraMap k _ η) by
        rw [map_add]; ring]
      exact add_integralAdele B hξ hη
    rw [psi_eq B h, psi_eq B hξ, psi_eq B hη, ← archAddChar_add, ← map_add]
    congr 2; rw [map_add]; ring
  · obtain ⟨ξ, hξ⟩ := hS x; rw [psi_eq B hξ, norm_archAddChar]
  · rw [psi_eq B (ξ := ξ) (by rw [sub_self]; exact integralAdele_zero), sub_self, map_zero, archAddChar_zero]
  · rw [psi_eq B (ξ := 0) (by rw [map_zero, sub_zero]; exact hx), map_zero, sub_zero]

end GeneralLinearForms.Proofs₂.AdelicAdditiveCharacter₃

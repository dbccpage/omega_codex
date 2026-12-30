import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.IndependentRowsCount
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.Statement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.Reduction
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory LtL_P2_A LtL_P4_T LtL_P4_R TeichmullerExpansionApprox ScalarTeichmullerLimits PadicTeichmullerRoots FrobeniusFixedElements UniformiserPowerComponents IndependentRowsCount

theorem fixedFieldOfFrobeniusSq_holds : FixedFieldOfFrobeniusSq := by
  intro l _ B _ O sh k ϖ q R _ D te θ R₀ φ₃ e hB he hR₀ hφc phi_te_eq_pow I n _ y ε h1 h2
  have hR₀' : R₀ = (S0 D te).topologicalClosure := hR₀
  subst hR₀'
  have hfree := (p3_holds l e B O sh k ϖ q R D te θ _ hB he rfl).1
  obtain ⟨hkc, -, -⟩ := PadicSections.G.LocalFieldUniformizerData.U0_of l k
  obtain ⟨g, hg, hT⟩ := approxT k ϖ D.uf.1
  have E : Env D te θ φ₃ e g := ⟨hB, hφc, phi_te_eq_pow, he, hfree, hkc, hg, hT⟩
  obtain ⟨d₀, hd₀k, hspan⟩ := exists_eq_padic_add_padic_mul_of_fixed E
  obtain ⟨J, hJ, hrep⟩ := exists_maximal_independent_rows_span D.al (fun i a => ((y i a : (S0 D te).topologicalClosure) : R))
  refine ⟨J, ?_, hJ⟩
  choose γ hγ using hrep
  have hcg := fun i j => exists_uniformiser_pow_expansion E ((γ i j : k.1) : ℂ_[l]) (γ i j).2
  choose cm hcm hcmR hcmeq using hcg
  have he0 := e_pos E
  have hγal : ∀ i j, D.al (γ i j) = ∑ m ∈ Finset.range e, D.al ϖ ^ m * D.al ⟨cm i j m, hcm i j m⟩ := by
    intro i j
    have : γ i j = ∑ m ∈ Finset.range e, (⟨cm i j m, hcm i j m⟩ : k.1) * ϖ ^ m := Subtype.ext (by
      rw [hcmeq i j]; push_cast; rfl)
    conv_lhs => rw [this]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_pow, mul_comm]
  have hβ : ∀ i a, ((y i a : (S0 D te).topologicalClosure) : R) =
      ∑ j ∈ J, D.al ⟨cm i j 0, hcm i j 0⟩ * ((y j a : (S0 D te).topologicalClosure) : R) := by
    intro i a
    let z : Fin e → (S0 D te).topologicalClosure := fun m =>
      (∑ j ∈ J, (⟨_, hcmR i j m⟩ : (S0 D te).topologicalClosure) * y j a) - if (m : ℕ) = 0 then y i a else 0
    have hzc : ∀ m : Fin e, (z m : R) = (∑ j ∈ J, D.al ⟨cm i j m, hcm i j m⟩ * (y j a : R)) -
        (if (m : ℕ) = 0 then (y i a : R) else 0) := fun m => by
      simp only [z]; push_cast; split_ifs <;> simp
    have hA : ∑ m : Fin e, D.al ϖ ^ (m : ℕ) * ∑ j ∈ J, D.al ⟨cm i j m, hcm i j m⟩ * ((y j a : (S0 D te).topologicalClosure) : R) =
        ((y i a : (S0 D te).topologicalClosure) : R) := by
      rw [Fin.sum_univ_eq_sum_range (fun m => D.al ϖ ^ m * ∑ j ∈ J, D.al ⟨cm i j m, hcm i j m⟩ * ((y j a : (S0 D te).topologicalClosure) : R)), hγ i a]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hγal, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hB0 : ∑ m : Fin e, D.al ϖ ^ (m : ℕ) * (if (m : ℕ) = 0 then ((y i a : (S0 D te).topologicalClosure) : R) else 0) =
        ((y i a : (S0 D te).topologicalClosure) : R) := by
      rw [Fin.sum_univ_eq_sum_range (fun m => D.al ϖ ^ m * (if m = 0 then ((y i a : (S0 D te).topologicalClosure) : R) else 0)),
        Finset.sum_eq_single 0 (fun b _ hb => by rw [if_neg hb, mul_zero]) (fun h => absurd (Finset.mem_range.mpr he0) h)]
      rw [if_pos rfl, pow_zero, one_mul]
    have hz : ∑ m : Fin e, D.al ϖ ^ (m : ℕ) * (z m : R) = 0 := by
      simp only [hzc, mul_sub, Finset.sum_sub_distrib]
      rw [hA, hB0, sub_self]
    have h0 := congrFun (hfree z hz) ⟨0, he0⟩
    have h0' := congrArg Subtype.val h0
    rw [hzc] at h0'
    simp only [if_true, Pi.zero_apply, ZeroMemClass.coe_zero, sub_eq_zero] at h0'
    exact h0'.symm
  have hτ : ∀ i j, ∃ c'' : ℂ_[l], ∃ h'' : c'' ∈ k.1,
      ((φ₃ (φ₃ ⟨_, hcmR i j 0⟩) : (S0 D te).topologicalClosure) : R) = D.al ⟨c'', h''⟩ := by
    intro i j
    obtain ⟨c', hc', hφ1⟩ := sig E _ _ (hcmR i j 0)
    have hR' : D.al ⟨c', hc'⟩ ∈ (S0 D te).topologicalClosure := hφ1 ▸ (φ₃ ⟨_, hcmR i j 0⟩).2
    obtain ⟨c'', hc'', hφ2⟩ := sig E c' hc' hR'
    refine ⟨c'', hc'', ?_⟩
    have : φ₃ ⟨_, hcmR i j 0⟩ = ⟨_, hR'⟩ := Subtype.ext hφ1
    rw [this, hφ2]
  choose τ hτk hτφ using hτ
  have hβR : ∀ i a, y i a = ∑ j ∈ J, (⟨_, hcmR i j 0⟩ : (S0 D te).topologicalClosure) * y j a := fun i a =>
    Subtype.ext (by push_cast; exact hβ i a)
  have hεε : ((ε : ℤ) : R) * ((ε : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hcan : ∀ x z : R, ((ε : ℤ) : R) * ((l : R) * x) = ((ε : ℤ) : R) * ((l : R) * z) → x = z := by
    intro x z h
    calc x = (D.al (l : k.1)⁻¹ * (l : R)) * (((ε : ℤ) : R) * ((ε : ℤ) : R)) * x := by
          rw [linv, hεε, one_mul, one_mul]
      _ = D.al (l : k.1)⁻¹ * (((ε : ℤ) : R) * (((ε : ℤ) : R) * ((l : R) * x))) := by ring
      _ = D.al (l : k.1)⁻¹ * (((ε : ℤ) : R) * (((ε : ℤ) : R) * ((l : R) * z))) := by rw [h]
      _ = (D.al (l : k.1)⁻¹ * (l : R)) * (((ε : ℤ) : R) * ((ε : ℤ) : R)) * z := by ring
      _ = z := by rw [linv, hεε, one_mul, one_mul]
  have hφβ : ∀ i a, ((y i a : (S0 D te).topologicalClosure) : R) =
      ∑ j ∈ J, D.al ⟨τ i j, hτk i j⟩ * ((y j a : (S0 D te).topologicalClosure) : R) := by
    intro i a
    have h := congrArg (fun w => ((φ₃ (φ₃ w) : (S0 D te).topologicalClosure) : R)) (hβR i a)
    simp only [map_sum, map_mul, h1] at h
    push_cast at h
    simp only [hτφ, zsmul_eq_mul, nsmul_eq_mul] at h
    apply hcan
    rw [h, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hfixβ : ∀ i, ∀ j ∈ J, cm i j 0 = τ i j := by
    intro i j hj
    have := hJ (fun j => (⟨cm i j 0, hcm i j 0⟩ : k.1) - ⟨τ i j, hτk i j⟩) (fun a => by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← hβ i a, ← hφβ i a, sub_self]) j hj
    exact congrArg Subtype.val (sub_eq_zero.mp this)
  have hab : ∀ i j, ∃ a b : ℚ_[l], j ∈ J →
      cm i j 0 = algebraMap ℚ_[l] ℂ_[l] a + algebraMap ℚ_[l] ℂ_[l] b * d₀ := by
    intro i j
    by_cases hj : j ∈ J
    · obtain ⟨a, b, hab⟩ := hspan (cm i j 0) (hcm i j 0) (hcmR i j 0) (by
        rw [hτφ]; congr 1; exact Subtype.ext (hfixβ i j hj).symm)
      exact ⟨a, b, fun _ => hab⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose a b hab using hab
  refine count D.al (fun i a => ((y i a : (S0 D te).topologicalClosure) : R)) J
    (fun i j => ⟨cm i j 0, hcm i j 0⟩) ⟨d₀, hd₀k⟩ a b (fun i j hj => Subtype.ext ?_) hβ h2
  show cm i j 0 = _
  rw [hab i j hj]
  push_cast
  rfl

theorem P4_holds : P4 := P4_of fixedFieldOfFrobeniusSq_holds
end PadicSections.G.LocalCurveModels

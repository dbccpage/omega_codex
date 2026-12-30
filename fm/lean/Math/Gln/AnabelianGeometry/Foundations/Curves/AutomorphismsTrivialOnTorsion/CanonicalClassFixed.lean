import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.Reduction
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.CanonicalClassInvariant
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections.G

open B V O

theorem genRigOneF1 : AutPreservesCanonicalClass := by
  intro k F _ _ _ p l g β hyp
  obtain ⟨hk, hF, -, -, -, -, -, hg2, hg, hβ, -⟩ := hyp
  have := hk
  have hB : CurveBasicProperties.{0} := CBaseT_base
  have hRR : RiemannRochAlgClosed.{0} := K.riemannRoch_by_repartitions
  obtain ⟨-, hu, hdiv, hL0, -, -, -⟩ := hB k F hF
  have hdeg : ∀ V : HPlace k F, V.deg = 1 := CPDeg1_all k F hF
  have hdp : PrincipalDivisorDegreeZero₄.{0} := principalDegreeZeroOfBaseFacts_holds hB hRR
  have hd0 : HDiv.deg (0 : HDiv k F) = 0 := by simp [HDiv.deg]
  have hg0 : 0 ≤ g := by omega
  obtain ⟨K, hK⟩ := hRR k F hF g.toNat (by rwa [Int.toNat_of_nonneg hg0])
  have hK' : ∀ D : HDiv k F, (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) =
      HDiv.deg D + 1 - g := fun D => by
    have := hK D
    rwa [Int.toNat_of_nonneg hg0] at this
  have h0 := hK' 0
  have hKK := hK' K
  rw [sub_zero, hL0, hd0] at h0
  rw [sub_self, hL0] at hKK
  refine ⟨K, hK', ?_⟩
  have hKp := hK' (HDiv.push β K)
  rw [finrank_riemannRochSpace_push_of_fixes_constants β hβ hg, divisor_deg_push_of_place_deg_one hdeg] at hKp
  have hl1 : Module.finrank k (LSp (K - HDiv.push β K)) = 1 := by omega
  have hne : LSp (K - HDiv.push β K) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hl1
    omega
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨X, hX⟩ := hdiv f hf0
  have hXle := le_of_InL hu hX (inL_of_mem_LSp₂ hf)
  have hdX : HDiv.deg X = 0 := hdp k F hF X ⟨f, hf0, hX⟩
  have hdsum : HDiv.deg (X + (K - HDiv.push β K)) = 0 := by
    have e : HDiv.deg (X + (K - HDiv.push β K)) = degHom k F (X + (K - HDiv.push β K)) := rfl
    rw [e, map_add, map_sub]
    change HDiv.deg X + (HDiv.deg K - HDiv.deg (HDiv.push β K)) = 0
    rw [divisor_deg_push_of_place_deg_one hdeg, hdX]
    ring
  have hz := divisor_eq_zero_of_nonneg_of_deg_eq_zero₇ hdeg hXle hdsum
  have e : HDiv.push β K - K = X := by
    rw [← neg_sub]
    exact (eq_neg_of_add_eq_zero_left hz).symm
  rw [e]
  exact ⟨f, hf0, hX⟩

end PadicSections.G

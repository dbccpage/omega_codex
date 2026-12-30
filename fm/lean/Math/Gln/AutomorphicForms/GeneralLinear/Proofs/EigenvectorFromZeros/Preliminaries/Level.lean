import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.ClosureUnderAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.MirabolicDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.ClosureUnderTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.CongruenceNeighbourhoods

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem eps (S : Finset (Pl k)) (f : Pl k → ℝ) (hf : ∀ u, 0 < f u) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ u ∈ S, ε ≤ f u := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨1 / 2, by norm_num, by norm_num, fun u hu => absurd hu (Finset.notMem_empty u)⟩
  · obtain ⟨u₀, _, h⟩ := S.exists_min_image f hS
    exact ⟨min (1 / 2) (f u₀), lt_min (by norm_num) (hf u₀), (min_le_left _ _).trans_lt (by norm_num), fun u hu => (min_le_right _ _).trans (h u hu)⟩

theorem main : AdelicBasicFactsHold → TranslateSumOnSetLevel := by
  intro kit k _ _ n S M μ hM hμ
  have C := kit.cmp k n
  have B := kit.bas k
  obtain ⟨Mu, -, hMu⟩ := ClassClosureUnderAction.lvl_univ C M μ fun y hy => (hμ y hy).1
  obtain ⟨ε, h0, h1, hε⟩ := eps S (fun u => ‖pv u Mu.val‖) fun u => norm_pos_iff.2 fun e => by
    have h2 : pv u Mu.val * pv u Mu.inv = 1 := by rw [← map_mul, Mu.val_inv, map_one]
    rw [e, zero_mul] at h2; exact zero_ne_one h2
  obtain ⟨M₃, hM₃, hs⟩ := MirabolicCongruenceInvariance.exists_modulus_norm_le B S ε h0
  refine ⟨M₃, hM₃, fun u hu => (hs u hu).trans_lt h1, fun Φ hΦ κ g hκ => ?_⟩
  obtain ⟨κ₁, i1, f1⟩ := C.ex 1 (fun u => if u ∈ S then gv u κ else 1) (by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with u hu
    rw [if_neg (by simpa using hu)]; exact one_mem _)
  have n1 : Near Set.univ 0 Mu κ₁ := ⟨by rw [i1, Units.val_one, sub_self, norm_zero], fun u hu => absurd (Set.mem_univ u) hu, fun u => by
    by_cases hu : u ∈ S
    · rw [f1, if_pos hu]; exact ⟨(hκ.2.2 u).1, fun a b => ((hκ.2.2 u).2 a b).trans ((hs u hu).trans (hε u hu))⟩
    · rw [f1, if_neg hu]; exact ⟨one_mem _, fun a b => by simp⟩⟩
  have n2 : Near Set.univ 0 M (κ₁⁻¹ * κ) := ⟨by rw [map_mul, map_inv, i1, infinite_component_eq_one_of_near_zero hκ]; simp, fun u hu => absurd (Set.mem_univ u) hu, fun u => by
    by_cases hu : u ∈ S
    · rw [map_mul, map_inv, f1, if_pos hu, inv_mul_cancel]; exact ⟨one_mem _, fun a b => by simp⟩
    · rw [map_mul, map_inv, f1, if_neg hu, inv_one, one_mul]
      refine ⟨(hκ.2.2 u).1, fun a b => ?_⟩
      rw [hM.2.2 u (by simpa using hu)]
      exact ((hκ.2.2 u).2 a b).trans (hM₃.2.1 u)⟩
  have e : g * κ = g * κ₁ * (κ₁⁻¹ * κ) := by group
  have c2 : ∀ x, act μ Φ (x * (κ₁⁻¹ * κ)) = act μ Φ x := fun x => by
    rw [ClosurePreservation.act_eq, ClosurePreservation.act_eq]
    refine Finset.sum_congr rfl fun y hy => ?_
    have cm : κ₁⁻¹ * κ * y = y * (κ₁⁻¹ * κ) := ClosurePreservation.comm kit.cmp (Or.inr (hμ y hy).1) fun w => by
      by_cases hw : w ∈ S
      · exact Or.inl (by rw [map_mul, map_inv, f1, if_pos hw, inv_mul_cancel])
      · exact Or.inr ((hμ y hy).2 w (by simpa using hw))
    rw [mul_assoc x, cm, ← mul_assoc, hΦ _ _ n2]
  rw [e, c2, hMu Φ hΦ κ₁ g n1]

end GeneralLinearForms.Proofs₂.EigenvectorLevel

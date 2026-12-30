import Gln.ArtinConjecture.GaloisFields.Topology.PeriodExactness.StraightSimplexPeriods
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PeriodExactness
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinSoluble.Z.K (cob)

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def ofFace (F : FiniteAdelicGeneralLinear₂ K N → (Fin X.q → X.H) → X.δ → ℂ) : ArtinGalois.DeRhamListComparison.Coc X := fun s a =>
  if h : s.length = X.q then F a (fun i => ptγ X (s.get ⟨i.val, by have := i.isLt; omega⟩)) else 0

theorem ofFace_kills (F : FiniteAdelicGeneralLinear₂ K N → (Fin X.q → X.H) → X.δ → ℂ) (hq : 0 < X.q)
    (hF : ∀ (g : GL (Fin N) K) a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
      F (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ (!true) g *ᵥ F a y) :
    ∀ r ∈ R X, pr X (ofFace X F) r = 0 := by
  intro r hr
  induction hr using Submodule.span_induction with
  | mem r hr =>
    rcases hr with (⟨γ, s, a, v, rfl⟩ | ⟨u, hu, s, a, v, rfl⟩) | ⟨a, v, rfl⟩
    · rw [map_sub, vectorChainPairing_single, vectorChainPairing_single, sub_eq_zero]
      simp only [ofFace, List.length_map]
      split_ifs with h
      · simp only [List.get_eq_getElem, List.getElem_map, ArtinGaloisProofs.HeckeTermCochains.ptγ_mul]
        have hy : ∀ i : Fin X.q, ptγ X (s[i.val]'(by have := i.isLt; omega)) ∈ X.cone :=
          fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _
        have e := hF γ a 1 X.U.one_mem _ hy
        rw [mul_one] at e
        rw [e, mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
        exact dotProduct_comm _ _
      · simp
    · rw [map_sub, vectorChainPairing_single, vectorChainPairing_single, sub_eq_zero]
      simp only [ofFace]
      split_ifs with h
      · have hy : ∀ i : Fin X.q, ptγ X (s.get ⟨i.val, by have := i.isLt; omega⟩) ∈ X.cone :=
          fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _
        have e1 := hF 1 a u hu _ hy
        have e2 := hF 1 a 1 X.U.one_mem _ hy
        simp only [map_one, one_mul, mul_one, ArtinGaloisProofs.StabilizerFiniteness.act_one] at e1 e2
        rw [e1, ← e2]
      · rfl
    · rw [vectorChainPairing_single]
      simp only [ofFace, List.length_nil]
      rw [dif_neg (by omega)]
      simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

theorem pairing_coboundary_ofFace (F : FiniteAdelicGeneralLinear₂ K N → (Fin X.q → X.H) → X.δ → ℂ) (w : W X) :
    pr X (cob (ofFace X F)) w = (toStraightChain X w).sum fun c v =>
      ∑ i : Fin (X.q + 1), (-1 : ℂ) ^ i.val * (F c.1 (c.2 ∘ i.succAbove) ⬝ᵥ v) := by
  induction w using Finsupp.induction_linear with
  | zero => simp [toStraightChain]
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add, toChain_add, h₁, h₂, Finsupp.sum_add_index' (fun c => by simp)
      (fun c v₁ v₂ => by simp [dotProduct_add, mul_add, Finset.sum_add_distrib])]
  | single x v =>
    rw [vectorChainPairing_single, toChain_single, cob_eq, Finset.sum_apply, dot_sum]
    by_cases h : x.1.length = X.q + 1
    · rw [dif_pos h, Finsupp.sum_single_index (by simp),
        show Finset.range x.1.length = Finset.range (X.q + 1) by rw [h], ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hlen : (x.1.eraseIdx k).length = X.q := by
        rw [List.length_eraseIdx, if_pos (by omega)]; omega
      rw [Pi.smul_apply, smul_dotProduct, zsmul_eq_mul]
      push_cast
      congr 1
      simp only [ofFace]
      rw [dif_pos hlen]
      congr 2
      funext i
      simp only [vt, Function.comp_apply, List.get_eq_getElem]
      congr 1
      by_cases hik : i.val < k.val
      · rw [Fin.succAbove_of_castSucc_lt k i (by rw [Fin.lt_def]; simpa using hik)]
        simp [List.getElem_eraseIdx, hik]
      · rw [Fin.succAbove_of_le_castSucc k i (by rw [Fin.le_def]; simp; omega)]
        simp [List.getElem_eraseIdx, hik]
    · rw [dif_neg h, Finsupp.sum_zero_index]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hlen : (x.1.eraseIdx k).length ≠ X.q := by
        rw [List.length_eraseIdx, if_pos hk]; omega
      simp [ofFace, hlen]

theorem cycle_toChain_of_boundary_mem (w : W X) (hw : bd X w ∈ R X) : X.Cycle true (toStraightChain X w) := by
  refine ⟨toChain_support_mem_cone X w, fun F hq hF => ?_⟩
  rw [← pairing_coboundary_ofFace, ← vectorChainPairing_boundary]
  exact ofFace_kills X F hq hF _ hw

theorem perCob (β : X.ValuedDifferentialForm X.q) (hβ : X.Closed0 false β)
    (hz : ∀ z : X.SimplexChains X.q, X.Cycle true z → X.simplexChainIntegral β z = 0) :
    ∃ ψ, ArtinGalois.DeRhamListComparison.IsInvariantCochain X ψ ∧ dRγ X β = cob ψ :=
  cob_of_per X _ fun w hw => by rw [← intZ_toChain_eq_pairing X β hβ w]; exact hz _ (cycle_toChain_of_boundary_mem X w hw)

theorem dRγ_zero {n : ℕ} : dRγ X (0 : X.ValuedDifferentialForm n) = 0 := by
  funext s a
  unfold dRγ Setup.straightSimplexDeRhamMap
  split_ifs <;> simp
end

theorem periodExact_of_deRhamInjective (h : ArtinGalois.DeRhamListComparison.DeRhamInjectiveAllDegrees) : ArtinGalois.PoincarePairingNondegeneracy.PerExact := by
  unfold ArtinGalois.PoincarePairingNondegeneracy.PerExact
  intro K _ _ N X hS β hβ hz
  obtain ⟨ψ, hψ, he⟩ := perCob X β hβ hz
  exact h K N X hS β 0 hβ (ArtinGaloisProofs.PoincareDualCycleSplit.c0_zero X false) ψ hψ (by rw [dRγ_zero, sub_zero, he])
end ArtinGaloisProofs.PeriodExactness

import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.WittVectorMap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem uniformiserPowersFree_isAwayFromConstantTerms (hO : WittLiftExists) (hR : WittLiftTranslatesOrthogonal) : UniformiserPowersFree := by
  intro l e _ B _ O sh k ϖ q R _ D te θ R₀ hB he hR0 y hy
  obtain ⟨om, hom⟩ := hO l B O sh k ϖ q R D te θ hB
  have hU := D.uf.2.2.2
  have hl : l.Prime := Fact.out
  have hl0 : ((l : ℕ) : k.1) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hw0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast D.uf.1.1)
  have hw1 : ‖(ϖ : ℂ_[l])‖ < 1 := D.uf.1.2.1
  set a : R := D.al ((l : ℕ) : k.1)⁻¹ with ha
  have hla : a * ((l : ℕ) : R) = 1 := by
    rw [ha, ← map_natCast D.al l, ← map_mul, inv_mul_cancel₀ hl0, map_one]
  have homl : om ((l : ℕ) : WittVector l O) = ((l : ℕ) : R) := map_natCast om l
  have raise : ∀ (M N : ℕ) (x : WittVector l O),
      a ^ M * om x = a ^ (M + N) * om (((l : ℕ) : WittVector l O) ^ N * x) := by
    intro M N x
    rw [map_mul, map_pow, homl, pow_add]
    calc a ^ M * om x = a ^ M * ((a * ((l : ℕ) : R)) ^ N) * om x := by rw [hla, one_pow, mul_one]
      _ = _ := by ring
  let S : Subring R :=
    { carrier := {z | ∃ (M : ℕ) (x : WittVector l O), z = a ^ M * om x}
      mul_mem' := by
        rintro _ _ ⟨M, x, rfl⟩ ⟨M', x', rfl⟩
        exact ⟨M + M', x * x', by rw [map_mul, pow_add]; ring⟩
      one_mem' := ⟨0, 1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨M, x, rfl⟩ ⟨M', x', rfl⟩
        refine ⟨M + M', ((l : ℕ) : WittVector l O) ^ M' * x + ((l : ℕ) : WittVector l O) ^ M * x', ?_⟩
        rw [raise M M' x, raise M' M x', map_add, mul_add, Nat.add_comm M' M]
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨M, x, rfl⟩
        exact ⟨M, -x, by rw [map_neg]; ring⟩ }
  have hgen : Subring.closure (insert a (Set.range fun b => ((te b : D.A) : R))) ≤ S := by
    rw [Subring.closure_le]
    intro z hz
    rcases hz with rfl | ⟨b, rfl⟩
    · exact ⟨1, 1, by simp⟩
    · exact ⟨0, WittVector.teichmuller l b, by rw [hom.2.1]; simp⟩
  have hR0S : ∀ z ∈ R₀, z ∈ closure (S : Set R) := by
    intro z hz
    rw [hR0] at hz
    have h1 : (Subring.closure (insert a (Set.range fun b => ((te b : D.A) : R)))).topologicalClosure ≤
        S.topologicalClosure :=
      Subring.topologicalClosure_minimal _ (hgen.trans (Subring.le_topologicalClosure S))
        (Subring.isClosed_topologicalClosure S)
    have h2 := h1 hz
    exact h2
  funext i
  have key : ∀ ε > 0, ‖D.al ϖ ^ (i : ℕ) * (y i : R)‖ ≤ ε := by
    intro ε hε
    have happ : ∀ j : Fin e, ∃ (M : ℕ) (x : WittVector l O), ‖(y j : R) - a ^ M * om x‖ < ε := fun j => by
      obtain ⟨z, hzS, hz⟩ := Metric.mem_closure_iff.1 (hR0S _ (y j).2) ε hε
      obtain ⟨M, x, rfl⟩ := hzS
      exact ⟨M, x, by rwa [dist_eq_norm] at hz⟩
    choose M x hMx using happ
    obtain ⟨N, hN⟩ : ∃ N, N = ∑ j, M j := ⟨_, rfl⟩
    have hMN : ∀ j, M j ≤ N := fun j => by
      rw [hN]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    let x' : Fin e → WittVector l O := fun j => ((l : ℕ) : WittVector l O) ^ (N - M j) * x j
    have hs : ∀ j, a ^ M j * om (x j) = a ^ N * om (x' j) := fun j => by
      rw [raise (M j) (N - M j), Nat.add_sub_cancel' (hMN j)]
    have hor := hR l B O sh k ϖ q R D te θ hB e he om hom x' i
    have hsc : ∀ v : R, ‖a ^ N * v‖ = ‖((((l : ℕ) : k.1)⁻¹ ^ N : k.1) : ℂ_[l])‖ * ‖v‖ := fun v => by
      rw [ha, ← map_pow, (D.nr v).1]
    have h1 : ‖D.al ϖ ^ (i : ℕ) * (a ^ N * om (x' i))‖ ≤ ‖∑ j : Fin e, D.al ϖ ^ (j : ℕ) * (a ^ N * om (x' j))‖ := by
      have e1 : D.al ϖ ^ (i : ℕ) * (a ^ N * om (x' i)) = a ^ N * (D.al ϖ ^ (i : ℕ) * om (x' i)) := by ring
      have e2 : ∑ j : Fin e, D.al ϖ ^ (j : ℕ) * (a ^ N * om (x' j)) = a ^ N * ∑ j : Fin e, D.al ϖ ^ (j : ℕ) * om (x' j) := by
        rw [Finset.mul_sum]; congr 1; funext j; ring
      rw [e1, e2, hsc, hsc]
      gcongr
    have hj : ∀ j : Fin e, ‖D.al ϖ ^ (j : ℕ) * ((y j : R) - a ^ N * om (x' j))‖ ≤ ε := fun j => by
      rw [integralSubringIsClosed_alN, ← hs j]
      calc ‖(ϖ : ℂ_[l])‖ ^ (j : ℕ) * ‖(y j : R) - a ^ M j * om (x j)‖ ≤ 1 * ε :=
            mul_le_mul (pow_le_one₀ hw0.le hw1.le) (hMx j).le (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    have h2 : ‖∑ j : Fin e, D.al ϖ ^ (j : ℕ) * (a ^ N * om (x' j))‖ ≤ ε := by
      have e3 : ∑ j : Fin e, D.al ϖ ^ (j : ℕ) * (a ^ N * om (x' j)) =
          -∑ j : Fin e, D.al ϖ ^ (j : ℕ) * ((y j : R) - a ^ N * om (x' j)) := by
        rw [← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib, ← hy]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [e3, norm_neg]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le (fun j _ => hj j)
    have e4 : D.al ϖ ^ (i : ℕ) * (y i : R) = D.al ϖ ^ (i : ℕ) * (a ^ N * om (x' i)) +
        D.al ϖ ^ (i : ℕ) * ((y i : R) - a ^ N * om (x' i)) := by ring
    rw [e4]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans h2) (hj i))
  have h0 : ‖D.al ϖ ^ (i : ℕ) * (y i : R)‖ ≤ 0 := le_of_forall_pos_le_add (fun ε hε => by simpa using key ε hε)
  rw [integralSubringIsClosed_alN] at h0
  have h5 : ‖((y i : R₀) : R)‖ = 0 := by
    have h6 : 0 < ‖(ϖ : ℂ_[l])‖ ^ (i : ℕ) := pow_pos hw0 _
    nlinarith [norm_nonneg ((y i : R₀) : R)]
  exact Subtype.ext (norm_eq_zero.1 h5)
end PadicSections.G.LocalCurveModels

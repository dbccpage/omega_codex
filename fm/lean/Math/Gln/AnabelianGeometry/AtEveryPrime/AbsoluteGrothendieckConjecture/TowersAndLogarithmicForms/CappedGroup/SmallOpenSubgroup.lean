import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.SmallOpenSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.StableCuspClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_small_subgroup_four_doubleCosets_atEveryPrime (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F)
    (hne : Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0)) :
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ (c = c0 → ∀ n ∈ N, n * t ∉ Cyc (X.x c0)) ∧
      ∃ (c1 : Fin X.n) (s : Fin 4 → X.F), ∀ j k : Fin 4, ∀ u ∈ N, ∀ a ∈ Cyc (X.x c1), s k = u * s j * a → j = k := by
  have h1 : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ (c = c0 → ∀ n ∈ N, n * t ∉ Cyc (X.x c0)) := by
    by_cases hc : c = c0
    · subst hc
      have ht : t ∉ Cyc (X.x c) := by
        intro ht
        apply hne
        rw [mul_comm_of_mem_procyclic₄ _ (continuous_cuspParametrization_atEveryPrime A c) _ (cuspParametrization_one_atEveryPrime A c) ht (mem_procyclic_self₃ _), mul_inv_cancel_right]
      have hO : IsOpen {n : X.F | n * t ∉ (Cyc (X.x c) : Set X.F)} :=
        (cyc_closed _).isOpen_compl.preimage (continuous_id.mul continuous_const)
      obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO (by simpa using ht)
      exact ⟨M.toSubgroup, M.isOpen', fun _ n hn => hM hn⟩
    · exact ⟨⊤, isOpen_univ, fun h => absurd h hc⟩
  obtain ⟨N1, hN1, hN1t⟩ := h1
  obtain ⟨τ, c1, a, hτ, hτx, hτa⟩ := exists_hom_zmod_sq_trivial_at_cusp X.α X.β X.x X.hyp.2.1
  have hk : IsOpen (τ.ker : Set X.F) := hτ {1}
  refine ⟨N1 ⊓ τ.ker, hN1.inter hk, fun h n hn => hN1t h n hn.1, c1, fun j => a ^ (j : ℕ), ?_⟩
  intro j k u hu b hb h
  have hb' : τ b = 1 := procyclic_le_of_isClosed₂ (W := τ.ker) (Subgroup.isClosed_of_isOpen _ hk) hτx hb
  have hu' : τ u = 1 := hu.2
  have h2 := congrArg τ h
  simp only [map_mul, map_pow, hb', hu', hτa, one_mul, mul_one, ← ofAdd_nsmul, nsmul_one] at h2
  have h3 : ((k : ℕ) : ZMod (p ^ 2)) = ((j : ℕ) : ZMod (p ^ 2)) := Multiplicative.ofAdd.injective h2
  have h4 : 4 ≤ p ^ 2 := by
    have := (Fact.out : p.Prime).two_le
    nlinarith
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  exact Fin.ext h3.symm

theorem exists_ne_one_mem_procyclic_cusp_inf_atEveryPrime (hCus : Cus_Cut_atEveryPrime p) (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (U : Subgroup X.F) (hU : IsOpen (U : Set X.F))
    (c1 : Fin X.n) (s : Fin 4 → X.F)
    (hs : ∀ j k : Fin 4, ∀ u ∈ U, ∀ a ∈ Cyc (X.x c1), s k = u * s j * a → j = k) (c : Fin X.n) (r : X.F) :
    ∃ d : X.F, d ≠ 1 ∧ d ∈ Cyc (r * X.x c * r⁻¹) ⊓ U := by
  classical
  obtain ⟨-, N, cc, tt, hcov, hy⟩ := hCus X A U hU
  obtain ⟨hcyc, -, hl⟩ := hy _ fun i => rfl
  obtain ⟨i, ⟨hi, v, hv, a, ha, hr⟩, -⟩ := hcov c r
  have hj : ∃ j, j ≠ i := by
    by_contra h
    push Not at h
    obtain ⟨i0, ⟨-, v0, hv0, a0, ha0, h0⟩, -⟩ := hcov c1 (s 0)
    obtain ⟨i1, ⟨-, v1, hv1, a1, ha1, h1⟩, -⟩ := hcov c1 (s 1)
    rw [h i0] at h0
    rw [h i1] at h1
    have := hs 0 1 (v1 * v0⁻¹) (U.mul_mem hv1 (U.inv_mem hv0)) (a0⁻¹ * a1)
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ ha0) ha1) (by rw [h0, h1]; group)
    exact absurd this (by decide)
  obtain ⟨j, hj⟩ := hj
  obtain ⟨⟨l, hlh, hlv⟩, -⟩ := hl (Pi.single i 1 - Pi.single j 1) (by simp [Finset.sum_sub_distrib])
  have hli := hlv i
  have hm := mem_procyclic_self₃ ((tt i * X.x (cc i) * (tt i)⁻¹) ^ U.relIndex (Cyc (tt i * X.x (cc i) * (tt i)⁻¹)))
  rw [hcyc i] at hm
  generalize (tt i * X.x (cc i) * (tt i)⁻¹) ^ U.relIndex (Cyc (tt i * X.x (cc i) * (tt i)⁻¹)) = y at hli hm
  subst hi
  refine ⟨v * y * v⁻¹, fun h => ?_, ?_, U.mul_mem (U.mul_mem hv hm.2) (U.inv_mem hv)⟩
  · have hy1 : y = 1 := by simpa using h
    have h0 := hlh.2 1 U.one_mem 1 U.one_mem
    rw [mul_one] at h0
    rw [hy1, left_eq_add.1 h0] at hli
    simp [Pi.single_eq_of_ne hj.symm] at hli
  · rw [conj_eq_conj_conj_of_commute hr (mul_comm_of_mem_procyclic₄ _ (continuous_cuspParametrization_atEveryPrime A _) _ (cuspParametrization_one_atEveryPrime A _) ha (mem_procyclic_self₃ _))]
    exact cyc_conj_mem v hm.1

end

end AbsoluteGrothendieck.CrossedProductTowers.GM

import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.WhittakerGrowth
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.WhittakerGrowthAlongRay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {J : ℕ}

theorem co_smul [AdeleTopologyProperties k] {n : ℕ} {c : k} (h1 : CoefficientOperatorProperties k n c) (ψ : G k n → ℂ) (hc : Continuous ψ) (C : ℝ) (hb : ∀ g, ‖ψ g‖ ≤ C) (t : ℂ) (p : ℕ) :
    co c p (t • ψ) = t • co c p ψ := by
  obtain ⟨L, -, hL⟩ := h1.clm p
  have a := hL (t • BoundedContinuousFunction.ofNormedAddCommGroup ψ hc C hb)
  have b := hL (BoundedContinuousFunction.ofNormedAddCommGroup ψ hc C hb)
  rw [map_smul] at a
  funext g
  have a' := congrFun a g
  have b' := congrFun b g
  rw [BoundedContinuousFunction.coe_smul] at a'
  have a2 : t • (L (BoundedContinuousFunction.ofNormedAddCommGroup ψ hc C hb)) g =
    co c p (⇑(t • BoundedContinuousFunction.ofNormedAddCommGroup ψ hc C hb)) g := a'
  rw [b'] at a2
  exact a2.symm

theorem up_e1 (hm : ReductionTheory.St_mat) {R : Type} [CommRing R] (hJ : 0 < J) (ϖ : Rˣ) (j : ℕ) :
    (up J.le_succ (dg fun i => ϖ ^ (e1 J j i)) : GL (Fin (J + 1)) R) = blockScalarDiagonal 1 (ϖ ^ j) := by
  apply Units.ext
  ext a b
  rw [((hm R (J + 1)).up J J.le_succ _).2.2.2.2 a b]
  show _ = (diagonal fun a : Fin (J + 1) => if a.val < 1 then ((ϖ ^ j : Rˣ) : R) else 1) a b
  by_cases hab : a = b
  · subst hab
    rw [diagonal_apply_eq]
    by_cases ha : a.val < J
    · rw [dif_pos ⟨ha, ha⟩]
      show (diagonal fun i : Fin J => ((ϖ ^ (e1 J j i) : Rˣ) : R)) _ _ = _
      rw [diagonal_apply_eq]
      by_cases h0 : a.val = 0
      · simp [e1, h0]
      · have : ¬ a.val < 1 := by omega
        simp [e1, h0, this]
    · rw [dif_neg (fun h => ha h.1), if_pos rfl, if_neg (by omega)]
  · rw [diagonal_apply_ne _ hab]
    by_cases ha : a.val < J ∧ b.val < J
    · rw [dif_pos ha]
      show (diagonal fun i : Fin J => ((ϖ ^ (e1 J j i) : Rˣ) : R)) _ _ = _
      rw [diagonal_apply_ne _ (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))]
    · rw [dif_neg ha, if_neg hab]

theorem exp_e1 (hJ : 0 < J) (j : ℕ) : twoRhoPairing (e1 J j) + ∑ i, e1 J j i = ((j * (J + 1 - 1) : ℕ) : ℤ) := by
  have s1 : ∑ i, e1 J j i = j := by
    rw [Finset.sum_eq_single (⟨0, hJ⟩ : Fin J)]
    · simp [e1]
    · intro i _ hi; simp only [e1]; rw [if_neg (fun h => hi (Fin.ext h))]
    · simp
  have s2 : twoRhoPairing (e1 J j) = ((J : ℤ) - 1) * j := by
    unfold twoRhoPairing
    rw [Finset.sum_eq_single (⟨0, hJ⟩ : Fin J)]
    · simp [e1]
    · intro i _ hi; simp only [e1]; rw [if_neg (fun h => hi (Fin.ext h)), mul_zero]
    · simp
  rw [s1, s2]; push_cast; ring

theorem sq_eq [AdeleTopologyProperties k] (hm : ReductionTheory.St_mat) (hJ : 0 < J) (u : Pl k) (c : k) (ϖ : (u.adicCompletion k)ˣ) (ψ : G k (J + 1) → ℂ) (y : G k (J + 1)) (j : ℕ) :
    RecurrencesAndSeparation.sq u c ϖ ψ y j = NormalizedWhittakerSequence u c ϖ ψ y (e1 J j) := by
  unfold RecurrencesAndSeparation.sq NormalizedWhittakerSequence
  rw [up_e1 hm hJ, exp_e1 hJ, zpow_natCast]

theorem fixA (K : AdelicBasicFacts) (hJ : 0 < J) (u : Pl k) (ψ : G k (J + 1) → ℂ)
    (h : ∀ x ∈ KO u (J + 1), IsUnipotentFromRow J x → ∀ y, ψ (y * finitePlaceEmbedding u x) = ψ y) : IsFixedByDiagonalUnits u ψ := by
  intro t ht g
  have n1 : ‖(t : u.adicCompletion k)‖ = 1 := by
    have := (((K.bas k).nrm u t.val).2.1 0).mp (by simpa using ht)
    simpa using this
  have n2 : ‖((t⁻¹ : (u.adicCompletion k)ˣ) : u.adicCompletion k)‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, n1, inv_one]
  refine h _ (((K.cmp k (J + 1)).ko u _).mpr fun a b => ⟨?_, ?_⟩) (fun a b ha hb => ?_) g
  · show ‖(diagonal fun a : Fin (J + 1) => if a.val < 1 then (t : u.adicCompletion k) else 1) a b‖ ≤ 1
    rw [diagonal_apply]; split_ifs <;> simp [n1]
  · show ‖(diagonal fun a : Fin (J + 1) => if a.val < 1 then ((t⁻¹ : (u.adicCompletion k)ˣ) : u.adicCompletion k) else 1) a b‖ ≤ 1
    rw [diagonal_apply]; split_ifs <;> simp [n1]
  · show (diagonal fun a : Fin (J + 1) => if a.val < 1 then (t : u.adicCompletion k) else 1) a b = _
    rw [diagonal_apply, if_neg (by omega : ¬ a.val < 1)]

theorem normalisingFactor_ne_zero_ray (K : AdelicBasicFacts) (u : Pl k) (J i : ℕ) : nt u J i ≠ 0 := by
  have hq := (K.q1 k).1 u
  have h0 : 0 < q u := by linarith
  unfold nt
  refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h0.ne')) (pow_ne_zero _ ?_)
  exact_mod_cast (Real.sqrt_pos.mpr h0).ne'

end GeneralLinearForms.Proofs₂.WhittakerGrowthAlongRay

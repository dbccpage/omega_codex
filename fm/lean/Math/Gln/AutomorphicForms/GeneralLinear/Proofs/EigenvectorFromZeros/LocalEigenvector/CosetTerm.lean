import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.TorusConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem lastEntry_eq_last {α : Type} [AddCommMonoid α] (f : Fin (m + 1) → α) : lastEntry f = f (Fin.last m) := by
  unfold lastEntry
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro b _ hb
    rw [if_neg]; intro e; exact hb (Fin.ext (by simpa using e))
  · simp

theorem diagonal_zpow_zero {R : Type} [CommRing R] (ϖ : Rˣ) : (dg fun i : Fin n => ϖ ^ (0 : Fin n → ℤ) i) = 1 := by
  apply Units.ext
  show (diagonal fun i : Fin n => ((ϖ ^ (0 : Fin n → ℤ) i : Rˣ) : R)) = 1
  simp

theorem neg [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} {c : k} (hϖ : Unif v ϖ) (hU : IsUnramifiedCharacterOff c {v}ᶜ)
    {F : G k (m + 1 + 1) → ℂ} (hF : Continuous F) (hI : IsInvariantRationalUnipotentFromRow (m + 1 + 1) F)
    (hK : ∀ b : Fin (m + 1) → v.adicCompletion k, (∀ i, ‖b i‖ ≤ 1) → ∀ g, F (g * finitePlaceEmbedding v (col (m + 1) b)) = F g)
    {y : G k (m + 1 + 1)} (hy : gv v y = 1) (l : Fin (m + 1) → ℤ) (hl : l (Fin.last m) < 0) : co c 0 F (y * pw v ϖ l) = 0 := by
  have h := mt (dif_iff K.bas K.dif hU (ϖ ^ l (Fin.last m) : (v.adicCompletion k)ˣ).val).1 (not_le.2 (norm_pi_gt K.bas K.q1 hϖ hl))
  push Not at h
  obtain ⟨x, hx, hne⟩ := h
  have e := eval K hC (ϖ := ϖ) (c := c) hF hI hy l 0 (fun a => if a = Fin.last m then x else 0)
    (x := 1) ((((K.mat _ _).z0 1).2.1).2 ((K.mat _ _).zs 0).1)
  rw [diagonal_zpow_zero, mul_one, map_one, mul_one, mul_one, mul_inv_cancel, sup_one K.mat, add_zero, add_zero, lastEntry_eq_last, if_pos rfl,
    ← (K.co1 k (m + 1 + 1) c).rt 0 F] at e
  have e2 : (fun z => F (z * finitePlaceEmbedding v (col (m + 1) fun a => if a = Fin.last m then x else 0))) = F :=
    funext fun z => hK _ (fun i => by split_ifs <;> simp [hx]) z
  rw [e2] at e
  by_contra h0
  exact hne (mul_right_cancel₀ h0 (by rw [one_mul]; exact e.symm))

theorem sal_add_eq_pow_mul_sal (β : ℂ) (l ν : Fin (m + 1) → ℤ) (j : ℕ) (hl : 0 ≤ l) (hν : 0 ≤ ν) (hs : ∑ i, ν i = j) (h : ∀ i, i ≠ 0 → ν i = 0) :
    firstCoordPowerSequence β (l + ν) = β ^ j * firstCoordPowerSequence β l := by
  unfold firstCoordPowerSequence
  by_cases hc : ∀ i : Fin (m + 1), i.val ≠ 0 → l i = 0
  · rw [if_pos ⟨add_nonneg hl hν, fun i hi => by
      rw [Pi.add_apply, hc i hi, h i (fun e => hi (by rw [e]; rfl)), add_zero]⟩, if_pos ⟨hl, hc⟩]
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg fun i _ => hl i)
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [hs, ha, ← Nat.cast_add, zpow_natCast, zpow_natCast, pow_add, mul_comm]
  · rw [if_neg, if_neg (fun e => hc e.2), mul_zero]
    intro e
    refine hc fun i hi => ?_
    have := e.2 i hi
    rwa [Pi.add_apply, h i (fun e => hi (by rw [e]; rfl)), add_zero] at this

theorem shape (ν : Fin (m + 1) → ℤ) (j : ℕ) (hν : 0 ≤ ν) (hs : ∑ i, ν i = j) : ν 0 = j ↔ ∀ i, i ≠ 0 → ν i = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))] at hs
  constructor
  · intro h i hi
    have h0 : ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), ν i = 0 := by omega
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hν i).1 h0 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
  · intro h
    rw [Finset.sum_eq_zero fun i hi => h i (Finset.mem_erase.1 hi).1, add_zero] at hs
    exact hs

theorem term [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} {c : k} (hϖ : Unif v ϖ) (hU : IsUnramifiedCharacterOff c {v}ᶜ)
    {F : G k (m + 1 + 1) → ℂ} (hF : Continuous F) (hI : IsInvariantRationalUnipotentFromRow (m + 1 + 1) F) (β : ℂ)
    {y : G k (m + 1 + 1)} (hy : gv v y = 1) (h3 : ∀ l, co c 0 F (y * pw v ϖ l) = firstCoordPowerSequence β l * co c 0 F y)
    (l : Fin (m + 1) → ℤ) (hl : Antitone l) (hl0 : 0 ≤ l) (j : ℕ) (b : Fin (m + 1) → v.adicCompletion k)
    (x : GL (Fin (m + 1)) (v.adicCompletion k)) (ν : Fin (m + 1) → ℤ) (hb : ∀ i, ‖b i‖ ≤ 1) (hx : Uni x) (hν : 0 ≤ ν)
    (hs : ∑ i, ν i = j) (hk : (∀ i, i ≠ 0 → ν i = 0) → x ∈ KO v (m + 1)) :
    co c 0 F (y * pw v ϖ l * finitePlaceEmbedding v (RankinSelbergDefinitions.col (m + 1) b * up (m + 1).le_succ (x * dg fun i => ϖ ^ ν i))) =
      if ν 0 = j then β ^ j * (firstCoordPowerSequence β l * co c 0 F y) else 0 := by
  rw [eval K hC hF hI hy l ν b hx, h3]
  by_cases hj : ν 0 = j
  · have hsh := (shape ν j hν hs).1 hj
    have hko := ((K.cmp k (m + 1)).ko v x).1 (hk hsh)
    rw [if_pos hj, sal_add_eq_pow_mul_sal β l ν j hl0 hν hs hsh]
    have hp := (dif_iff K.bas K.dif hU 1).2 (by rw [norm_one])
    simp only [one_mul] at hp
    rw [hp, one_mul, mul_assoc]
    refine norm_add_le1 K.bas ?_ ?_
    · rw [lastEntry_eq_last, norm_mul]
      exact mul_le_one₀ (norm_pi_le K.bas K.q1 hϖ (hl0 _)) (norm_nonneg _) (hb _)
    · unfold SymmetricFunctions.sup
      refine norm_sum_le K.bas _ _ fun a _ => norm_sum_le K.bas _ _ fun a' _ => ?_
      split_ifs with hc
      · rw [diagonal_conj_apply₃]
        have e : (ϖ ^ l a : (v.adicCompletion k)ˣ).val * x.val a a' * ((ϖ ^ l a')⁻¹ : (v.adicCompletion k)ˣ).val =
            (ϖ ^ (l a - l a') : (v.adicCompletion k)ˣ).val * x.val a a' := by
          rw [_root_.zpow_sub, Units.val_mul]; ring
        rw [e, norm_mul]
        refine mul_le_one₀ (norm_pi_le K.bas K.q1 hϖ ?_) (norm_nonneg _) (hko a a').1
        have : l a' ≤ l a := hl (by rw [Fin.le_def]; omega)
        omega
      · simp
  · rw [if_neg hj]
    have hsh := mt (shape ν j hν hs).2 hj
    push Not at hsh
    obtain ⟨i, hi, hi'⟩ := hsh
    have : firstCoordPowerSequence β (l + ν) = 0 := by
      unfold firstCoordPowerSequence
      rw [if_neg]
      intro e
      have e1 := e.2 i (fun e => hi (Fin.ext e))
      have e2 := hl0 i
      have e3 := hν i
      simp only [Pi.add_apply, Pi.zero_apply] at e1 e2 e3
      omega
    rw [this, zero_mul, mul_zero]

end GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

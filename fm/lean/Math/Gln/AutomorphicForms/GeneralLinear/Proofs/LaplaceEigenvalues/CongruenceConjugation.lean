import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.ConjugatedBlockUnipotents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CongruenceSubgroupConjugation₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.Proofs₂.ConjugatedBlockUnipotents

variable {n : ℕ}

theorem key (hB : AdeleComponentProperties ℚ) (M : (Ad ℚ)ˣ) (y : G ℚ n) (N1 N2 N3 : ℕ)
    (H1 : ∀ p : Fin n × Fin n, IsIntegralAdele₂ ((N1 : Ad ℚ) * (y⁻¹ : G ℚ n).val p.1 p.2))
    (H2 : ∀ p : Fin n × Fin n, IsIntegralAdele₂ ((N2 : Ad ℚ) * y.val p.1 p.2))
    (H3 : IsIntegralAdele₂ ((N3 : Ad ℚ) * ((M⁻¹ : (Ad ℚ)ˣ) : Ad ℚ)))
    (v : Pl ℚ) (X : Matrix (Fin n) (Fin n) (v.adicCompletion ℚ))
    (hX : ∀ c d, ‖X c d‖ ≤ ‖((N1 * N2 * N3 : ℕ) : v.adicCompletion ℚ)‖) (a b : Fin n) :
    ‖((gv v y⁻¹).val * X * (gv v y).val) a b‖ ≤ min 1 ‖pv v M.val‖ := by
  have hr : (0 : ℝ) ≤ min 1 ‖pv v M.val‖ := le_min zero_le_one (norm_nonneg _)
  rw [Matrix.mul_apply]
  refine sum_le hB v _ _ _ hr fun d _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine sum_le hB v _ _ _ hr fun c _ => ?_
  have p1 : ‖(N1 : v.adicCompletion ℚ)‖ * ‖(gv v y⁻¹).val a c‖ ≤ 1 := by
    have h := H1 (a, c) v
    rw [map_mul, map_natCast, norm_mul] at h
    exact h
  have p2 : ‖(N2 : v.adicCompletion ℚ)‖ * ‖(gv v y).val d b‖ ≤ 1 := by
    have h := H2 (d, b) v
    rw [map_mul, map_natCast, norm_mul] at h
    exact h
  have p3 : ‖(N3 : v.adicCompletion ℚ)‖ ≤ min 1 ‖pv v M.val‖ := by
    refine le_min ?_ ?_
    · have h := itg_natCast hB N3 v
      rwa [map_natCast] at h
    · have h := H3 v
      rw [map_mul, map_natCast, norm_mul] at h
      have hm : ‖pv v M.val‖ * ‖pv v ((M⁻¹ : (Ad ℚ)ˣ) : Ad ℚ)‖ = 1 := by
        rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
      calc ‖(N3 : v.adicCompletion ℚ)‖ = (‖(N3 : v.adicCompletion ℚ)‖ * ‖pv v ((M⁻¹ : (Ad ℚ)ˣ) : Ad ℚ)‖) * ‖pv v M.val‖ := by
            rw [mul_assoc, mul_comm ‖pv v ((M⁻¹ : (Ad ℚ)ˣ) : Ad ℚ)‖, hm, mul_one]
        _ ≤ 1 * ‖pv v M.val‖ := by gcongr
        _ = _ := one_mul _
  have hx := hX c d
  rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul] at hx
  rw [norm_mul, norm_mul]
  calc ‖(gv v y⁻¹).val a c‖ * ‖X c d‖ * ‖(gv v y).val d b‖
      ≤ ‖(gv v y⁻¹).val a c‖ * (‖(N1 : v.adicCompletion ℚ)‖ * ‖(N2 : v.adicCompletion ℚ)‖ * ‖(N3 : v.adicCompletion ℚ)‖) * ‖(gv v y).val d b‖ := by gcongr
    _ = (‖(N1 : v.adicCompletion ℚ)‖ * ‖(gv v y⁻¹).val a c‖) * (‖(N2 : v.adicCompletion ℚ)‖ * ‖(gv v y).val d b‖) * ‖(N3 : v.adicCompletion ℚ)‖ := by ring
    _ ≤ 1 * 1 * ‖(N3 : v.adicCompletion ℚ)‖ := by gcongr
    _ ≤ _ := by rw [one_mul, one_mul]; exact p3

theorem conjugation₂ (v : Pl ℚ) (y z : G ℚ n) :
    (gv v (y⁻¹ * z * y)).val - 1 = (gv v y⁻¹).val * ((gv v z).val - 1) * (gv v y).val := by
  have hPQ : (gv v y⁻¹).val * (gv v y).val = 1 := by rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ]

theorem le1 (hB : AdeleComponentProperties ℚ) (v : Pl ℚ) (W : Matrix (Fin n) (Fin n) (v.adicCompletion ℚ)) (a b : Fin n) (h : ‖(W - 1) a b‖ ≤ 1) : ‖W a b‖ ≤ 1 := by
  have e : W a b = (W - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion ℚ)) a b := by rw [Matrix.sub_apply, sub_add_cancel]
  rw [e]
  refine ((hB.nrm v _).2.2 _).2.trans (max_le h ?_)
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem main : ConverseTheoremPreliminaries.St_base → CongruenceSubgroupConjugateIntoLevel := by
  intro hb n M y
  have hB := hb.bas ℚ
  have hC := hb.cmp ℚ n
  obtain ⟨N1, h1, H1⟩ := den_fin hB (fun p : Fin n × Fin n => (y⁻¹ : G ℚ n).val p.1 p.2)
  obtain ⟨N2, h2, H2⟩ := den_fin hB (fun p : Fin n × Fin n => y.val p.1 p.2)
  obtain ⟨N3, h3, H3⟩ := hB.den ((M⁻¹ : (Ad ℚ)ˣ) : Ad ℚ)
  refine ⟨N1 * N2 * N3, mul_ne_zero (mul_ne_zero h1 h2) h3, fun κ hκ hk => ?_⟩
  refine ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
  · rw [map_mul, map_mul, hκ, mul_one, ← map_mul, inv_mul_cancel, map_one, Units.val_one, sub_self, norm_zero]
  have bK : ∀ c d, ‖((gv v κ).val - 1) c d‖ ≤ ‖((N1 * N2 * N3 : ℕ) : v.adicCompletion ℚ)‖ := (hk v).2
  have bK' : ∀ c d, ‖((gv v κ⁻¹).val - 1) c d‖ ≤ ‖((N1 * N2 * N3 : ℕ) : v.adicCompletion ℚ)‖ := by
    intro c d
    have e : (gv v κ⁻¹).val - 1 = -((gv v κ⁻¹).val * ((gv v κ).val - 1)) := by
      rw [Matrix.mul_sub, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.mul_one, neg_sub]
    rw [e, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
    refine sum_le hB v _ _ _ (norm_nonneg _) fun x _ => ?_
    rw [norm_mul]
    have hi : ‖(gv v κ⁻¹).val c x‖ ≤ 1 := by
      have := ((hC.ko v _).1 (hk v).1 c x).2
      rw [map_inv]; exact this
    calc _ ≤ 1 * ‖((N1 * N2 * N3 : ℕ) : v.adicCompletion ℚ)‖ := by gcongr; exact bK x d
      _ = _ := one_mul _
  have E : ∀ a b, ‖((gv v (y⁻¹ * κ * y)).val - 1) a b‖ ≤ min 1 ‖pv v M.val‖ := fun a b => by
    rw [conjugation₂]; exact key hB M y N1 N2 N3 H1 H2 H3 v _ bK a b
  have E' : ∀ a b, ‖((gv v (y⁻¹ * κ⁻¹ * y)).val - 1) a b‖ ≤ min 1 ‖pv v M.val‖ := fun a b => by
    rw [conjugation₂]; exact key hB M y N1 N2 N3 H1 H2 H3 v _ bK' a b
  refine ⟨(hC.ko v _).2 fun a b => ⟨le1 hB v _ a b ((E a b).trans (min_le_left _ _)), ?_⟩, fun a b => (E a b).trans (min_le_right _ _)⟩
  have ei : (gv v (y⁻¹ * κ * y)).inv = (gv v (y⁻¹ * κ⁻¹ * y)).val := by
    have : y⁻¹ * κ⁻¹ * y = (y⁻¹ * κ * y)⁻¹ := by group
    rw [this, map_inv]; rfl
  rw [ei]
  exact le1 hB v _ a b ((E' a b).trans (min_le_left _ _))

end GeneralLinearForms.Proofs₂.CongruenceSubgroupConjugation₂

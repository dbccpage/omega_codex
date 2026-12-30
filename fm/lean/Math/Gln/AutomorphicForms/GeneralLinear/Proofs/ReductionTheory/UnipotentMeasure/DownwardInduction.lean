import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.HaarMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicUnipotentMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem sum_id {n : ℕ} (L : Fin n → ℝ) : (∑ a : Fin n, ∑ b : Fin n, if a < b ∧ 0 ≤ b.val then L a - L b else 0) =
    ∑ i : Fin n, ((n : ℝ) - 1 - 2 * i.val) * L i := by
  have e1 : ∀ a : Fin n, (∑ b : Fin n, if a < b then L a else 0) = ((n : ℝ) - 1 - a.val) * L a := by
    intro a
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun b : Fin n => a < b) = Finset.Ioi a := by ext; simp
    rw [this, Fin.card_Ioi]
    have := a.2
    have h1 : a.val ≤ n - 1 := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have e2 : ∀ b : Fin n, (∑ a : Fin n, if a < b then L b else 0) = (b.val : ℝ) * L b := by
    intro b
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun a : Fin n => a < b) = Finset.Iio b := by ext; simp
    rw [this, Fin.card_Iio]
  have e3 : (∑ a : Fin n, ∑ b : Fin n, if a < b ∧ 0 ≤ b.val then L a - L b else 0) =
      (∑ a : Fin n, ∑ b : Fin n, if a < b then L a else 0) - ∑ b : Fin n, ∑ a : Fin n, if a < b then L b else 0 := by
    rw [Finset.sum_comm (f := fun b a => if a < b then L b else 0), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a < b <;> simp [h]
  rw [e3, Finset.sum_congr rfl fun a _ => e1 a, Finset.sum_congr rfl fun b _ => e2 b, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem chain (h0 : DiracMeasureTrivialSubgroup) (hS : ColumnMeasureInductionStep) : ∀ d l, l + d = n →
    ∃ (ν : Measure (G k n)) (B : Set (G k n)), UnipotentHaarMeasureProperties l ν B ∧
      (l < n → ∃ ν' B', UnipotentHaarMeasureProperties (l + 1) ν' B' ∧ ν = columnStepMeasure l ν' ∧ B = columnStepDomain l B') := by
  intro d
  induction d with
  | zero => intro l hl; exact ⟨_, _, h0 k n l (by omega), fun h => by omega⟩
  | succ d ih =>
    intro l hl
    obtain ⟨ν', B', h', -⟩ := ih (l + 1) (by omega)
    exact ⟨_, _, hS k n l ν' B' (by omega) h', fun _ => ⟨ν', B', h', rfl, rfl⟩⟩

theorem map_conj_rational_eq_self (hln : AllIdeleLogNormProperties) (hm : St_mat) {l : ℕ} {ν : Measure (G k n)} {B : Set (G k n)} (hZ : UnipotentHaarMeasureProperties l ν B) (hl : l ≤ n)
    (γ : GL (Fin n) k) (hγ : IsUnipotentFromRow l γ) : ν.map (fun y => (rat γ)⁻¹ * y * rat γ) = ν := by
  obtain ⟨y, a, hy, rfl⟩ := ((hm k n).qz l hl γ).1 hγ
  have hY : IsUnipotentTrivialColumns₂ l (rat y : G k n) := (((hm k n).map (Ad k) (algebraMap k (Ad k))).2.2.2 y).2.2.2 l hy
  have hY' : IsUnipotentTrivialColumns₂ l ((rat y : G k n)⁻¹) := ((hm (Ad k) n).zs l).2.2 _ hY
  have hU : (rat (up hl a) : G k n) = up hl (rat a) := ((hm k n).map (Ad k) (algebraMap k (Ad k))).2.1 l hl a
  have hdet : lnd (rat a : G k l) = 0 := by
    rw [lnd, rat, Matrix.GeneralLinearGroup.map_det]; exact (hln k).rat _
  have e : (fun x : G k n => (rat (y * up hl a))⁻¹ * x * rat (y * up hl a)) =
      (fun x => (up hl (rat a))⁻¹ * x * up hl (rat a)) ∘ ((· * rat y) ∘ ((rat y)⁻¹ * ·)) := by
    funext x; simp only [Function.comp, map_mul, hU, _root_.mul_inv_rev]; group
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) (by fun_prop),
    hZ.left _ hY', hZ.right _ hY, hZ.cjU hl, hdet]
  simp

theorem glue (hln : AllIdeleLogNormProperties) (hm : St_mat) (h0 : DiracMeasureTrivialSubgroup) (hA : ColumnStepIteratedIntegral) (hS : ColumnMeasureInductionStep) : St_uni := by
  intro k _ _ _ n l
  by_cases hl : l < n
  · obtain ⟨ν, B, hZ, hst⟩ := chain (k := k) (n := n) h0 hS (n - l) l (by omega)
    refine ⟨ν, B, hZ.sf, hZ.ae, fun z hz => ⟨hZ.left z hz, hZ.right z hz⟩, hZ.inv, map_conj_rational_eq_self hln hm hZ hl.le, ?_, hZ.mB, hZ.one,
      hZ.om, hZ.uq, ?_⟩
    · rintro rfl t
      have := sum_id (fun i => ln (t i)); try simp only at this
      rw [hZ.cjT t, this]
    · intro hl f hf hf'
      obtain ⟨ν', B', h', rfl, rfl⟩ := hst hl
      exact (hA k n l ν' B' hl h').2.2.2.2.2.2 f hf hf'
  · have hZ := h0 k n l (by omega)
    refine ⟨_, _, hZ.sf, hZ.ae, fun z hz => ⟨hZ.left z hz, hZ.right z hz⟩, hZ.inv, fun γ _ => ?_, ?_, hZ.mB, hZ.one,
      hZ.om, hZ.uq, fun h => absurd h hl⟩
    · rw [Measure.map_dirac' (by fun_prop)]; simp
    · rintro rfl t
      have := sum_id (fun i => ln (t i)); try simp only at this
      rw [hZ.cjT t, this]

end GeneralLinearForms.Proofs₂.AdelicUnipotentMeasure

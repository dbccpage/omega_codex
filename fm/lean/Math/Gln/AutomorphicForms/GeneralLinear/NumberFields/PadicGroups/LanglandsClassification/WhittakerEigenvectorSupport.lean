import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.JacquetLemma
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.BigCell
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace WhittakerEigenvectorOnLevi
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n k : ℕ} {L : Place v} {π : Adm v n} {e : Level v} {x : π.V} {c : ℂ} {Λ : Module.Dual ℂ π.V}

theorem avg_pow (h : π.Eigenvector L k c e x) (j : ℕ) : π.avg e (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x) = (c / half v n k) ^ j • x := by
  induction j with
  | zero => simpa using π.avg_of_fixed e h.fixed
  | succ j H =>
    have : π.avg e (π.ρ (blockScalarDiagonal k L.ϖ) x) = (c / half v n k) • x := by
      rw [div_eq_inv_mul, mul_smul, ← h.2.2, π.T_eq, inv_smul_smul₀ half_ne_zero]
    rw [← JacquetExponents.fixed_step L π e h.fixed, H, map_smul, map_smul, this, smul_smul, pow_succ]
theorem ray (hΛ : π.Whittaker L Λ) (h : π.Eigenvector L k c e x) {y} (hy : y ∈ diagBlocks k) (h0 : Λ (π.ρ y x) ≠ 0) (j : ℕ) :
    Λ (π.ρ (blockScalarDiagonal k L.ϖ ^ j * y) x) = (c / half v n k) ^ j * Λ (π.ρ y x) := by
  have a (u) (hu : u ∈ upper k) (z) : Λ (π.ρ y (π.ρ u z)) = L.ψ (sup 0 (y * u * y⁻¹)) * Λ (π.ρ y z) := by
    rw [← hΛ _ _ (uni_of_upper (upper_conj (mem_diagBlocks.1 hy).1 hu)), ← rep_mul, ← rep_mul, inv_mul_cancel_right]
  rw [← smul_eq_mul (_ ^ j : ℂ), ← map_smul, ← map_smul, ← avg_pow h, JacquetExponents.avg_eq π e (JacquetExponents.fixed_pow L π e h.fixed j), JacquetExponents.pow_comm L hy, rep_mul]
  refine (apply_mean π.smooth (JacquetExponents.isCompact_level_inf_upperGroup e) (Λ ∘ₗ π.ρ y) fun u hu => (a u hu.2 _).trans ?_).symm
  have := a u hu.2 x
  rw [h.fixed u hu.1, eq_comm, mul_eq_right₀ h0] at this
  rw [this, one_mul]; rfl
theorem charOn {c d : (kv v)ˣ} (h : L.Scale c d) : CharOn (Pairs.congr v n d.val) fun κ => L.ψ (c * sup 0 κ) := by
  refine ⟨fun a i b j => by simpa using Pairs.Howe.char_mul h.neg i j, ?_⟩
  have : Continuous fun u : GLv v n => c * sup 0 u := by
    simp only [Pairs.sup_eq_trace]; exact continuous_const.mul (continuous_const.matrix_mul Units.continuous_val).matrix_trace
  exact ((L.self.locallyConstant.comp_continuous this).eventually_eq 1).mono fun u e _ => by simpa [Pairs.sup_one] using e
theorem exists_scale (hΛ : π.Whittaker L Λ) (x : π.V) : ∃ c d, L.Scale c d ∧ ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n d.val,
    Λ (π.ρ (Pairs.torus n c * κ * (Pairs.torus n c)⁻¹) x) = L.ψ (c * sup 0 κ) * Λ x := by
  obtain ⟨s, hs⟩ := π.exists_level x
  have sp := norm_pos_iff.2 s.2.1
  have dp := norm_pos_iff.2 L.δ.ne_zero
  obtain ⟨c, d, h, he⟩ := L.exists_scale (lt_min sp dp)
  rw [le_min_iff] at he
  have hc : ‖c.val‖⁻¹ ≤ ‖s.1‖ := by
    rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.2 c.ne_zero)]
    refine le_of_mul_le_mul_right ?_ dp
    rw [one_mul, mul_right_comm, mul_comm]
    exact h.2.symm.trans_le (mul_le_mul_of_nonneg_left (sq ‖d.val‖ ▸ mul_le_mul he.1 he.2 (norm_nonneg _) sp.le) (norm_nonneg _))
  refine ⟨c, d, h, fun κ hκ => ?_⟩
  obtain ⟨u, hu, b, hb, u1, b1, rfl⟩ := Pairs.gauss h.1 hκ
  have b0 : sup 0 b = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun a => b1 i j (by omega)
  have := hs _ (Pairs.Howe.lower_conj s.2.2 hc (Pairs.mem_integralGL_iff_norm_det_eq_one.1 hb.1).1 (fun i => le_trans (by simpa using hb.2 i i) he.1) b1)
  rw [(charOn h).mul u hu b hb, b0, ← conj_mul, rep_mul, this, ← Pairs.Howe.sup_conj]
  simpa using hΛ (Pairs.torus n c * u * (Pairs.torus n c)⁻¹) x (Pairs.unipotent_diag_conj u1 _)
theorem zero [AdeleTopologyProperties K] (hΛ : π.Whittaker L Λ) (h : π.Eigenvector L k c e x) (h0 : ∀ y ∈ diagBlocks k, Λ (π.ρ y x) = 0) (g) : Λ (π.ρ g x) = 0 := by
  obtain ⟨c', d, hs, H⟩ := exists_scale hΛ (π.ρ g x)
  let D : Level v := ⟨d, d.ne_zero, hs.1⟩
  let l := (Λ ∘ₗ π.ρ (Pairs.torus n c')) ∘ₗ (charOn hs).mean π.ρ
  have l1 (κ) (a : κ ∈ D.grp n) (z) : l (π.ρ κ z) = L.ψ (c' * sup 0 κ) * l z :=
    (congrArg (Λ ∘ₗ π.ρ (Pairs.torus n c')) ((charOn hs).mean_move π.smooth (D.compact n) a z)).trans (map_smul ..)
  have fix {Ω} (a : IsCompact Ω) (b : Ω ⊆ lower k) : ∀ᶠ j : ℕ in atTop, Fixed π.ρ Ω (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x) :=
    (contract_lower (norm_unif_lt L.unif) e a b).mono fun j => h.fixed.move
  have l2 (y) : ∀ᶠ j : ℕ in atTop, l (π.ρ y (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x)) = 0 := by
    obtain ⟨u, hu, a, b⟩ | ⟨Ω, a, b, f⟩ := s_cell L n k c' d y hs
    · filter_upwards [fix isCompact_singleton (Set.singleton_subset_iff.2 hu)] with j hj
      have := l1 _ a (π.ρ y (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x))
      rw [← rep_mul, inv_mul_cancel_right, rep_mul, hj u rfl, eq_comm] at this
      exact by_contra fun z => b ((mul_eq_right₀ z).1 this)
    · filter_upwards [fix b a] with j hj
      refine (charOn hs).apply_mean_const π.smooth (D.compact n) (Λ ∘ₗ π.ρ (Pairs.torus n c')) fun κ hκ => ?_
      obtain ⟨u, hu, p, hp, u', hu', f⟩ := f κ hκ
      have := hΛ (Pairs.torus n c' * u * (Pairs.torus n c')⁻¹) (π.ρ (Pairs.torus n c' * p * blockScalarDiagonal k L.ϖ ^ j) x) (Pairs.unipotent_diag_conj (uni_of_upper hu) _)
      rw [h0 (Pairs.torus n c' * p * _) ((leviGrp k).mul_mem ((leviGrp k).mul_mem (diagonal_mem_diagBlocks _ k) hp) ((leviGrp k).pow_mem (dia_mem_diagBlocks_all k k _) j))] at this
      rw [← rep_mul, f, rep_mul, hj u' hu']
      simpa using this
  obtain ⟨S, -, hS⟩ := D.cover ((e.isCompact n).image (continuous_const_mul ((Pairs.torus n c')⁻¹ * g)))
  obtain ⟨j, hj⟩ := ((eventually_all_finset S).2 fun y _ => l2 y).exists
  have : (l ∘ₗ π.ρ ((Pairs.torus n c')⁻¹ * g)) (π.avg e (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x)) = 0 := apply_mean_const π.smooth (e.compact n) _ fun κ hκ => by
    obtain ⟨s, a, -, b⟩ := hS _ ⟨κ, hκ, rfl⟩
    have := l1 _ b (π.ρ s (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x))
    rwa [hj s a, mul_zero, ← rep_mul, inv_mul_cancel_right, rep_mul] at this
  rw [avg_pow h, map_smul, smul_eq_zero_iff_right (pow_ne_zero _ (div_ne_zero h.1 half_ne_zero))] at this
  refine Eq.trans (Eq.symm ?_) this
  exact (charOn hs).apply_mean_const π.smooth (D.compact n) (Λ ∘ₗ π.ρ (Pairs.torus n c')) (x := π.ρ _ x) fun κ hκ => by simpa using H κ hκ
end WhittakerEigenvectorOnLevi

theorem s_seen {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_seen L := by
  intro n π Λ k c e x g hΛ h h0
  obtain ⟨y, hy, a⟩ : ∃ y ∈ diagBlocks k, Λ (π.ρ y x) ≠ 0 := by
    by_contra! b
    exact h0 (WhittakerEigenvectorOnLevi.zero hΛ h b g)
  exact ⟨y, hy, a, WhittakerEigenvectorOnLevi.ray hΛ h hy a⟩

end GeneralLinearForms.LocalBijection

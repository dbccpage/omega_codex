import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.NeighbourhoodVolume.FinitePlaceNets
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.NeighbourhoodVolume.ArchimedeanNets

open NumberField IsDedekindDomain Filter Matrix Module RamanujanSelberg
open scoped Classical Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] (n : ℕ)

theorem cover (hq : ∀ v : Pl k, 1 < q v) (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) (hL : IdeleLogNormProperties k) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (ε : ℝ) (M : (Ad k)ˣ), 0 < ε → ε ≤ 1 / 2 → IsModulus₂ Set.univ M → ∃ F : Finset (G k n),
    (F.card : ℝ) * ε ^ finrank ℝ (Matrix (Fin n) (Fin n) (EE k)) * Real.exp ((n * n : ℕ) * ln M) ≤ C0 ∧
    ∀ y : G k n, Near Set.univ (1 / 2) 1 y → ∃ g ∈ F, Near Set.univ ε M (g⁻¹ * y) := by
  obtain ⟨Ci, hCi0, hCi⟩ := inf_net (k := k) n
  refine ⟨Ci, hCi0, fun ε M hε hε2 hM => ?_⟩
  obtain ⟨Fi, hFic, hFi⟩ := hCi ε hε hε2
  have hMv : ∀ v, ‖pv v M.val‖ ≤ 1 := hM.2.1
  have hMne : ∀ v, pv v M.val ≠ 0 := fun v h => by
    have := congrArg (pv v) M.mul_inv
    rw [map_mul, h, zero_mul, map_one] at this
    exact zero_ne_one this
  have h2 : ∀ᶠ v in cofinite, ¬ ‖pv v M.val‖ < 1 := (hB.ae (M⁻¹).val).mono fun v hv hlt => by
    have e : ‖pv v M.val‖ * ‖pv v (M⁻¹).val‖ = 1 := by
      rw [← norm_mul, ← map_mul, M.mul_inv, map_one, norm_one]
    nlinarith [norm_nonneg (pv v M.val), norm_nonneg (pv v (M⁻¹).val)]
  have hfin : {v : Pl k | ‖pv v M.val‖ < 1}.Finite := by simpa using Filter.eventually_cofinite.1 h2
  set S := hfin.toFinset
  have hS : ∀ v, v ∈ S ↔ ‖pv v M.val‖ < 1 := by simp [S]
  have hoff : ∀ v ∉ S, ‖pv v M.val‖ = 1 := fun v hv => le_antisymm (hMv v) (not_lt.1 ((hS v).not.1 hv))
  have hR := fun v : S => mat_net hB v.1 hC (hq v.1) (pv v.1 M.val) (hMne v.1) (hMv v.1)
  choose R hRK hRc hRcov using hR
  have hmk : ∀ (p : GL (Fin n) (EE k)) (ρ : ∀ v : S, GL (Fin n) (v.1.adicCompletion k)), ∃ g : G k n, glInfiniteComponent g = p ∧
      ∀ v, gv v g = if h : v ∈ S then ρ ⟨v, h⟩ else 1 := fun p ρ =>
    hC.ex p _ ((S.eventually_cofinite_notMem).mono fun v hv => by rw [dif_neg hv]; exact one_mem _)
  choose mk hmk1 hmk2 using hmk
  let F := (Fi ×ˢ Fintype.piFinset R).image fun pr => mk pr.1 pr.2
  refine ⟨F, ?_, ?_⟩
  · set D := finrank ℝ (Matrix (Fin n) (Fin n) (EE k))
    have hc : (F.card : ℝ) ≤ Fi.card * ∏ v : S, ((R v).card : ℝ) := by
      have := Finset.card_image_le (s := Fi ×ˢ Fintype.piFinset R) (f := fun pr => mk pr.1 pr.2)
      rw [Finset.card_product, Fintype.card_piFinset] at this
      exact_mod_cast this
    have hln : ln M = ∑ v ∈ S, Real.log ‖pv v M.val‖ := hL.fin M S hM.1 hoff
    have he : Real.exp ((n * n : ℕ) * ln M) = ∏ v : S, ‖pv v.1 M.val‖ ^ (n * n) := by
      rw [hln, Real.exp_nat_mul, Real.exp_sum, ← Finset.prod_pow, ← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [Real.exp_log (norm_pos_iff.2 (hMne v.1))]
    rw [he]
    calc (F.card : ℝ) * ε ^ D * ∏ v : S, ‖pv v.1 M.val‖ ^ (n * n)
        ≤ (Fi.card * ∏ v : S, ((R v).card : ℝ)) * ε ^ D * ∏ v : S, ‖pv v.1 M.val‖ ^ (n * n) := by gcongr
      _ = (Fi.card * ε ^ D) * ∏ v : S, (((R v).card : ℝ) * ‖pv v.1 M.val‖ ^ (n * n)) := by
        rw [Finset.prod_mul_distrib]; ring
      _ ≤ Ci * 1 := by
        have h0 : ∀ v ∈ (Finset.univ : Finset S), 0 ≤ ((R v).card : ℝ) * ‖pv v.1 M.val‖ ^ (n * n) :=
          fun v _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _)
        exact mul_le_mul hFic (Finset.prod_le_one₀ h0 fun v _ => hRc v) (Finset.prod_nonneg h0) hCi0
      _ = Ci := mul_one _
  · intro y hy
    obtain ⟨hy1, -, hyv⟩ := hy
    obtain ⟨p, hp, hpy⟩ := hFi (glInfiniteComponent y) hy1
    have hρ : ∀ v : S, ∃ r ∈ R v, r⁻¹ * gv v.1 y ∈ KO v.1 n ∧
        ∀ a b, ‖((r⁻¹ * gv v.1 y).val - 1) a b‖ ≤ ‖pv v.1 M.val‖ := fun v => hRcov v _ (hyv v.1).1
    choose ρ hρR hρK hρb using hρ
    refine ⟨mk p ρ, Finset.mem_image.2 ⟨(p, ρ), Finset.mem_product.2 ⟨hp, Fintype.mem_piFinset.2 hρR⟩, rfl⟩,
      ?_, fun v h => absurd (Set.mem_univ v) h, fun v => ?_⟩
    · rw [map_mul, map_inv, hmk1]; exact hpy
    · rw [map_mul, map_inv, hmk2]
      by_cases hv : v ∈ S
      · rw [dif_pos hv]; exact ⟨hρK ⟨v, hv⟩, hρb ⟨v, hv⟩⟩
      · rw [dif_neg hv, inv_one, one_mul, hoff v hv]
        refine ⟨(hyv v).1, fun a b => ?_⟩
        have hk := ((hC.ko v _).1 (hyv v).1 a b).1
        rw [Matrix.sub_apply, Matrix.one_apply]
        split_ifs
        · rw [sub_eq_add_neg]
          exact ((hB.nrm v _).2.2 (-1)).2.trans (max_le hk (by simp))
        · simpa using hk

end GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound

import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.CongruenceConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LinearEquationInLattice
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation GeneralLinearForms.Proofs₂.MirabolicTowerConvergence GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

open GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates

section loc
variable (B : AdeleComponentProperties k) (u : Pl k)
include B

theorem add_le (x y : u.adicCompletion k) {E : ℝ} (hx : ‖x‖ ≤ E) (hy : ‖y‖ ≤ E) : ‖x + y‖ ≤ E :=
  le_trans (((B.nrm u x).2.2 y).2) (max_le hx hy)

theorem vadd_le (x y : Fin n → u.adicCompletion k) {E : ℝ} (hE : 0 ≤ E) (hx : ‖x‖ ≤ E) (hy : ‖y‖ ≤ E) : ‖x + y‖ ≤ E :=
  (pi_norm_le_iff_of_nonneg hE).2 fun i => add_le B u _ _ (le_trans (norm_le_pi_norm x i) hx) (le_trans (norm_le_pi_norm y i) hy)

theorem mv_le (A : Matrix (Fin n) (Fin n) (u.adicCompletion k)) (y : Fin n → u.adicCompletion k) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hy : ∀ j, ‖y j‖ ≤ c) : ‖A *ᵥ y‖ ≤ a * c := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg ha hc)).2 fun i => ?_
  rw [mulVec, dotProduct]
  refine GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.sum_le B u _ _ (mul_nonneg ha hc) fun j _ => ?_
  rw [norm_mul]; exact mul_le_mul (hA i j) (hy j) (norm_nonneg _) ha

theorem solve (r d : Fin n → u.adicCompletion k) (c : u.adicCompletion k) (j0 : Fin n) (h0 : r j0 ≠ 0) (h : r ⬝ᵥ d = c) {E : ℝ} (hE : 0 ≤ E)
    (hc : ‖c‖ ≤ E) (hd : ∀ i, i ≠ j0 → ‖r i * d i‖ ≤ E) : ‖d j0‖ ≤ ‖(r j0)⁻¹‖ * E := by
  have e : d j0 = (r j0)⁻¹ * (c + -∑ i ∈ Finset.univ.erase j0, r i * d i) := by
    rw [← h, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0), add_neg_cancel_right, inv_mul_cancel_left₀ h0]
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_left (add_le B u _ _ hc ?_) (norm_nonneg _)
  rw [norm_neg]; exact GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.sum_le B u _ _ hE fun i hi => hd i (Finset.ne_of_mem_erase hi)

omit B in
theorem exists_local_solution_dotProduct (g : GL (Fin n) (u.adicCompletion k)) (r : Fin n → u.adicCompletion k) (c : u.adicCompletion k) (hc0 : c ≠ 0)
    (h : ‖c‖ ≤ ‖r ᵥ* g.val‖) : ∃ x : Fin n → u.adicCompletion k, ‖g⁻¹.val *ᵥ x‖ ≤ 1 ∧ r ⬝ᵥ x = c := by
  obtain ⟨j, hj⟩ : ∃ j, ‖c‖ ≤ ‖(r ᵥ* g.val) j‖ := by
    by_contra hh
    push Not at hh
    exact absurd h (not_le.2 ((pi_norm_lt_iff (norm_pos_iff.2 hc0)).2 hh))
  have hs : (r ᵥ* g.val) j ≠ 0 := fun h0 => by rw [h0, norm_zero] at hj; exact hc0 (norm_le_zero_iff.1 hj)
  refine ⟨g.val *ᵥ Pi.single j (c / (r ᵥ* g.val) j), ?_, ?_⟩
  · rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases hi : i = j
    · subst hi; rw [Pi.single_eq_same, norm_div]; exact div_le_one_of_le₀ hj (norm_nonneg _)
    · rw [Pi.single_eq_of_ne hi, norm_zero]; exact zero_le_one
  · rw [dotProduct_mulVec, dotProduct_single, mul_div_cancel₀ _ hs]

end loc

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ArchimedeanConverse.ChineseRemainderAtPlaces → ArchimedeanConverse.St_lin := by
  intro hB hC hcrt k _ _ n g ρ e hg he
  have B := hB k
  by_cases e0 : e = 0
  · refine ⟨0, fun u => ?_, by rw [e0, dotProduct_zero]⟩
    have : cw u (0 : Fin n → k) = 0 := by funext i; simp [ArchimedeanConverse.cw, ArchimedeanConverse.cv]
    rw [this, mulVec_zero, norm_zero]; exact zero_le_one
  have cvinv : ∀ u (x : k), cv u x⁻¹ = (cv u x)⁻¹ := fun u x => map_inv₀ ((pv u).comp (algebraMap k (Ad k))) x
  have cv0 : ∀ u (x : k), x ≠ 0 → cv u x ≠ 0 := fun u x hx => (map_ne_zero ((pv u).comp (algebraMap k (Ad k)))).2 hx
  obtain ⟨j0, hj0⟩ : ∃ j0, ρ j0 ≠ 0 := by
    by_contra hh
    push Not at hh
    obtain ⟨u⟩ : Nonempty (Pl k) := by
      obtain ⟨p, hp, hpp⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField k)
      exact ⟨⟨p, hpp, hp⟩⟩
    have : cw u ρ = 0 := by funext i; simp [ArchimedeanConverse.cw, ArchimedeanConverse.cv, hh i]
    have h1 := he u
    rw [this, zero_vecMul, norm_zero] at h1
    exact cv0 u e e0 (norm_le_zero_iff.1 h1)
  choose x hx1 hx2 using fun u => exists_local_solution_dotProduct u (g u) (cw u ρ) (cv u e) (cv0 u e e0) (he u)
  have hev : ∀ᶠ u in cofinite, g u ∈ KO u n ∧ ‖cv u (ρ j0)⁻¹‖ ≤ 1 ∧ ‖cv u e‖ ≤ 1 ∧ ∀ i, ‖cv u (ρ i)‖ ≤ 1 :=
    hg.and ((B.ae (algebraMap k (Ad k) (ρ j0)⁻¹)).and ((B.ae (algebraMap k (Ad k) e)).and
      (eventually_all.2 fun i => B.ae (algebraMap k (Ad k) (ρ i)))))
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl k), ∀ u ∉ S, g u ∈ KO u n ∧ ‖cv u (ρ j0)⁻¹‖ ≤ 1 ∧ ‖cv u e‖ ≤ 1 ∧ ∀ i, ‖cv u (ρ i)‖ ≤ 1 :=
    ⟨(Filter.eventually_cofinite.1 hev).toFinset, fun u hu => by_contra fun h => hu ((Set.Finite.mem_toFinset _).2 h)⟩
  obtain ⟨D1, h10, hD1⟩ := fb S (fun u (p : Fin n × Fin n) => ‖(g u)⁻¹.val p.1 p.2‖) fun _ _ => norm_nonneg _
  obtain ⟨D2, h20, hD2⟩ := fb S (fun u (i : Fin n) => ‖cv u (ρ i)‖) fun _ _ => norm_nonneg _
  obtain ⟨D3, h30, hD3⟩ := fb S (fun u (_ : Unit) => ‖(cv u (ρ j0))⁻¹‖) fun _ _ => norm_nonneg _
  have hp : 0 < (D1 + 1) * (D2 + 1) * (D3 + 1) := by positivity
  choose t ht1 ht2 using fun i => hcrt k S (fun u => x u i) ((D1 + 1) * (D2 + 1) * (D3 + 1))⁻¹ (inv_pos.2 hp)
  set b : Fin n → k := Function.update t j0 ((ρ j0)⁻¹ * (e - ∑ i ∈ Finset.univ.erase j0, ρ i * t i)) with hbdef
  have bi : ∀ i, i ≠ j0 → b i = t i := fun i hi => Function.update_of_ne hi _ _
  have hb : ρ ⬝ᵥ b = e := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
      Finset.sum_congr rfl (fun i hi => by rw [bi i (Finset.ne_of_mem_erase hi)]), hbdef, Function.update_self,
      mul_inv_cancel_left₀ hj0, sub_add_cancel]
  have hbu : ∀ u, cw u ρ ⬝ᵥ cw u b = cv u e := fun u => by
    rw [← hb]; simp [ArchimedeanConverse.cw, ArchimedeanConverse.cv, dotProduct, map_sum, map_mul]
  refine ⟨b, fun u => ?_, hb⟩
  by_cases hu : u ∈ S
  · have e1 : (g u)⁻¹.val *ᵥ cw u b = (g u)⁻¹.val *ᵥ (cw u b - x u) + (g u)⁻¹.val *ᵥ x u := by rw [← mulVec_add, sub_add_cancel]
    rw [e1]
    refine vadd_le B u _ _ zero_le_one ?_ (hx1 u)
    have hd : ∀ i, i ≠ j0 → ‖(cw u b - x u) i‖ ≤ ((D1 + 1) * (D2 + 1) * (D3 + 1))⁻¹ := fun i hi => by
      rw [Pi.sub_apply]; show ‖cv u (b i) - x u i‖ ≤ _
      rw [bi i hi]; exact ht1 i u hu
    have hj : ‖(cw u b - x u) j0‖ ≤ ‖(cw u ρ j0)⁻¹‖ * ((D2 + 1) * ((D1 + 1) * (D2 + 1) * (D3 + 1))⁻¹) :=
      solve B u (cw u ρ) _ 0 j0 (cv0 u _ hj0) (by rw [dotProduct_sub, hbu, hx2, sub_self]) (by positivity)
        (by rw [norm_zero]; positivity) fun i hi => by
          rw [norm_mul]
          exact mul_le_mul (le_trans (hD2 u hu i) (by linarith)) (hd i hi) (norm_nonneg _) (by positivity)
    have hall : ∀ i, ‖(cw u b - x u) i‖ ≤ (D1 + 1)⁻¹ := fun i => by
      by_cases hi : i = j0
      · rw [hi]
        refine le_trans hj (le_trans (mul_le_mul_of_nonneg_right (le_trans (hD3 u hu ()) (by linarith : D3 ≤ D3 + 1)) (by positivity)) ?_)
        apply le_of_eq; field_simp
      · refine le_trans (hd i hi) (inv_anti₀ (by positivity) ?_)
        rw [mul_assoc]
        exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
    have := mv_le B u (g u)⁻¹.val (cw u b - x u) (a := D1 + 1) (c := (D1 + 1)⁻¹) (by positivity) (by positivity)
      (fun i j => le_trans (hD1 u hu (i, j)) (by linarith)) hall
    rwa [mul_inv_cancel₀ (by positivity)] at this
  · obtain ⟨k1, k2, k3, k4⟩ := hS u hu
    have hall : ∀ i, ‖cw u b i‖ ≤ 1 := by
      have hd : ∀ i, i ≠ j0 → ‖cw u b i‖ ≤ 1 := fun i hi => by
        show ‖cv u (b i)‖ ≤ 1
        rw [bi i hi]; exact ht2 i u hu
      intro i
      by_cases hi : i = j0
      · rw [hi]
        have := solve B u (cw u ρ) (cw u b) _ j0 (cv0 u _ hj0) (hbu u) zero_le_one k3 fun i hi => by
          rw [norm_mul]; exact mul_le_one₀ (k4 i) (norm_nonneg _) (hd i hi)
        rw [mul_one] at this
        refine le_trans this ?_
        show ‖(cv u (ρ j0))⁻¹‖ ≤ 1
        rw [← cvinv]; exact k2
      · exact hd i hi
    have := mv_le B u (g u)⁻¹.val (cw u b) zero_le_one zero_le_one (fun i j => (((hC k n).ko u (g u)).1 k1 i j).2) hall
    rwa [mul_one] at this

end GeneralLinearForms.Proofs₂.LinearEquationInLattice

import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.RootExchange

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.SymmetricFunctions (Uni sup dg)
open GeneralLinearForms.GodementJacquet (muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs

namespace WhittakerShells
open RootExchange

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m₁ m₂ i l : ℕ} {t : kv v} (L : Place v) {W : GLv v n → ℂ}

theorem falls (hW : IsWhittaker L.ψ W) : ∃ D : ℕ, ∀ e : Fin n → ℤ, ∀ o ∈ KO v n, W (dg (fun i => L.ϖ ^ e i) * o) ≠ 0 → ∀ i p, i ≤ p → e p ≤ e i + D := by
  obtain ⟨C, H⟩ := Series.roots L hW
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt C (one_lt_q (v := v))
  have q0 := one_pos.trans (one_lt_q (v := v))
  refine ⟨n * D, fun e o ho h0 i p hp => ?_⟩
  have a (j : ℕ) : ∀ p : Fin n, i.val + j = p.val → e p ≤ e i + j * D := by
    induction j with
    | zero => exact fun p h => by simp [show i = p from Fin.ext h]
    | succ j ih =>
      intro p h
      have := (H _ o ho h0 ⟨i + j, by omega⟩ p h).trans (mul_le_mul_of_nonneg_right hD.le (norm_nonneg _))
      rw [Cell.norm_pow, Cell.norm_pow, ← zpow_natCast, ← zpow_add₀ q0.ne', zpow_le_zpow_iff_right₀ one_lt_q] at this
      have := ih ⟨i + j, by omega⟩ rfl
      push_cast; linarith
  refine (a (p - i) p (by omega)).trans ?_
  push_cast; gcongr; omega
theorem finite_above (D : ℕ) (k : ℤ) : {e : Fin m → ℤ | (∀ i, -D ≤ e i) ∧ ∑ i, e i = k}.Finite :=
  (Set.finite_Icc (fun _ => -(D : ℤ)) fun _ => k + m * D).subset fun e h => ⟨h.1, fun i => by
    have := Finset.single_le_sum (f := fun i => e i + D) (fun i _ => by linarith [h.1 i]) (Finset.mem_univ i)
    simp only [Finset.sum_add_distrib, h.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    beta_reduce; omega⟩
theorem finite_below (D : ℕ) (k : ℤ) : {e : Fin m → ℤ | (∀ i, e i ≤ D) ∧ ∑ i, e i = k}.Finite :=
  ((finite_above D (-k)).preimage neg_injective.injOn).subset fun e h => by simpa using h
theorem cells {S : Set (Fin m → ℤ)} (h : S.Finite) : ∃ C, IsCompact C ∧ ∀ e ∈ S, ∀ o ∈ KO v m, dg (fun i => L.ϖ ^ e i) * o ∈ C :=
  ⟨_, h.isCompact_biUnion fun e _ => isCompact_integralGL₇.image (continuous_const_mul (dg fun i => L.ϖ ^ e i)), fun _ he o ho => Set.mem_biUnion he ⟨o, ho, rfl⟩⟩

theorem double (h : m₁ + m₂ < n) (hW : IsWhittaker L.ψ W) : HasShells L fun (a : GLv v m₁) (b : GLv v m₂) => W (spot n 0 b * spot n (n - m₁) a) := fun i j => by
  obtain ⟨D, H⟩ := falls L hW
  obtain ⟨C₁, c₁, H₁⟩ := cells L (finite_below (m := m₁) D i)
  obtain ⟨C₂, c₂, H₂⟩ := cells L (finite_above (m := m₂) D j)
  obtain ⟨h1, t, ht, h2⟩ := hW
  have l₁ : n - m₁ + m₁ ≤ n := by omega
  have l₂ : 0 + m₂ ≤ n := by omega
  have c (a : GLv v m₁) (b : GLv v m₂) := spot_comm l₂ b l₁ (by omega) a
  have u₁ (a u : GLv v m₁) (b : GLv v m₂) (hu : Uni u) : W (spot n 0 b * spot n (n - m₁) (u * a)) = L.ψ (sup 0 u) * W (spot n 0 b * spot n (n - m₁) a) := by
    rw [c, spot_mul l₁, mul_assoc, h1 _ _ (uni_spot l₁ hu), sup_spot l₁, c]
  have u₂ (a : GLv v m₁) (b u : GLv v m₂) (hu : Uni u) : W (spot n 0 (u * b) * spot n (n - m₁) a) = L.ψ (sup 0 u) * W (spot n 0 b * spot n (n - m₁) a) := by
    rw [spot_mul l₂, mul_assoc, h1 _ _ (uni_spot l₂ hu), sup_spot l₂]
  have s (a : GLv v m₁) (b : GLv v m₂) (h0 : (if degree a = i ∧ degree b = j then W (spot n 0 b * spot n (n - m₁) a) else 0) ≠ 0) :
      (∃ u, Uni u ∧ u * a ∈ C₁) ∧ ∃ u, Uni u ∧ u * b ∈ C₂ := by
    obtain ⟨e, ⟨u, hu, o, ho, rfl⟩, -⟩ := iwasawa L a
    obtain ⟨e', ⟨u', hu', o', ho', rfl⟩, -⟩ := iwasawa L b
    rw [ite_ne_right_iff, degree_mul u, degree_mul u', degree_uni hu, degree_uni hu', degree_cell L ho, degree_cell L ho', zero_add, zero_add, u₁ _ _ _ hu, u₂ _ _ _ hu', spot_mul l₁, spot_mul l₂,
      mul_assoc, ← mul_assoc (spot n 0 o'), c, mul_assoc, ← mul_assoc (spot n 0 _), blockEmbedding_diagonal l₁, blockEmbedding_diagonal l₂, diag_mul_diag₂] at h0
    have := H (fun r => if h : r.val < m₂ then e' ⟨r, h⟩ else if h : n - m₁ ≤ r.val then e ⟨r - (n - m₁), by omega⟩ else 0) _ (mul_mem (blockEmbedding_mem_maximalCompact₂ l₂ ho') (blockEmbedding_mem_maximalCompact₂ l₁ ho)) (by
      convert right_ne_zero_of_mul (right_ne_zero_of_mul h0.2) using 4
      ext1 r; simp only [Pi.mul_apply]; split_ifs <;> first | omega | simp)
    refine ⟨⟨u⁻¹, uni_inv hu, (inv_mul_cancel_left u _).symm ▸ H₁ e ⟨fun r => ?_, h0.1.1⟩ o ho⟩, u'⁻¹, uni_inv hu', (inv_mul_cancel_left u' _).symm ▸ H₂ e' ⟨fun r => ?_, h0.1.2⟩ o' ho'⟩
    · simpa [show ¬n - m₁ + r < m₂ by omega, show ¬n ≤ m₂ + m₁ by omega] using this ⟨m₂, by omega⟩ ⟨n - m₁ + r, by omega⟩ (by simp; omega)
    · simpa [show ¬n ≤ m₂ + m₁ by omega, neg_le_iff_add_nonneg] using this ⟨r, by omega⟩ ⟨m₂, by omega⟩ r.2.le
  refine mem_tensors.2 ⟨t, ht, C₁, C₂, c₁, c₂, fun b => ⟨fun u a hu => ?_, fun k x y a => ?_, fun a h => (s a b h).1⟩, fun a => ⟨fun u b hu => ?_, fun k x y b => ?_, fun b h => (s a b h).2⟩⟩
  · simp [degree_mul, degree_uni hu, u₁ _ _ _ hu]
  · simp only [degree_mul, degree_eq_zero_of_mem_maximalCompact x, add_zero, spot_mul l₁, ← mul_assoc, smoothOfLevel_iff.1 h2 _ (spot_Kl l₁ ⟨x, y⟩)]
  · simp [degree_mul, degree_uni hu, u₂ _ _ _ hu]
  · simp only [degree_mul, degree_eq_zero_of_mem_maximalCompact x, add_zero, c]
    rw [spot_mul l₂, ← mul_assoc, smoothOfLevel_iff.1 h2 _ (spot_Kl l₂ ⟨x, y⟩)]

theorem near_self (h : m ≤ n) (W : GLv v n → ℂ) (a : GLv v m) : near L m m W a = absDet a (-((n : ℝ) - m) / 2) * W (spot n 0 a) := by
  rw [near, integral_empty L (by omega), elementaryBlock_zero (by omega), mul_one]
theorem far_act (h : m < n) (hW : IsWhittaker L.ψ W) : ∃ W' ∈ translates W, ∀ a : GLv v m, far L m m W a = absDet a (((n : ℝ) - m) / 2 - 1) * W' (spot n (n - m) a) := by
  obtain ⟨t, ht, h2⟩ := hW.2
  obtain ⟨r, H⟩ := cols_bound' L ht (le_refl m) (show m + 1 + (n - 1 - m) = n by omega)
  obtain ⟨ν, hν⟩ := ball_act L (n := n) (show 0 + m ≤ m + 1 ∨ m + 1 + (n - 1 - m) ≤ 0 by omega) ht r
  refine ⟨_, right_mem_translates ⟨ν, rfl⟩ 1 (signedCycle n ^ m), fun a => ?_⟩
  rw [far, integral_eq_ball L fun y => H W a y hW.1 h2, hν W h2, cycle_spot' h.le (i' := n - m) (by omega) (by omega), one_mul]
end WhittakerShells
open WhittakerShells

theorem s_shells {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_shells L := fun n W hW => ⟨fun _ _ h => double L h hW, fun m ⟨_, hm⟩ => by
  have le : 0 + m ≤ n := by omega
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨fun k => ?_, fun a h => ?_⟩, fun k => ?_, fun a h => ?_⟩
  · convert compacts_absDet (tensors_right (double L (show 0 + m < n by omega) hW 0 k) 1) (-((n : ℝ) - m) / 2) using 2 with a
    simp [Set.indicator, near_self L hm.le, degree_one, spot_one]
  · rw [near_self L hm.le, near_self L hm.le, absDet_mul, spot_mul le, neg_div, absDet_neg h]
    field_simp [absDet_ne_zero]
  · obtain ⟨W', a, b⟩ := far_act L hm hW
    convert compacts_absDet (tensors_left (double L (show m + 0 < n from hm) (whittaker_of_translates hW a) k 0) 1) (((n : ℝ) - m) / 2 - 1) using 2 with a
    simp [Set.indicator, b, degree_one, spot_one]
  · obtain ⟨l, rfl⟩ : ∃ l, n = m + 1 + l := ⟨n - (m + 1), by omega⟩
    rw [RootExchange.far_eq L rfl, RootExchange.far_eq L rfl, absDet_mul, spot_mul le]
    simp only [mul_assoc, spot_mul_elementaryBlock le h (show 0 + m ≤ m + 1 ∨ m + 1 + l ≤ 0 by omega)]
    rw [integral_left L h fun y => W (_ * (_ * (put _ 0 (m + 1) y * _))), mul_left_comm, ← mul_assoc (absDet h _), ← mul_assoc (_ * absDet h _), ← absDet_add, ← absDet_add]
    rw [show (((m + 1 + l : ℕ) : ℝ) - m) / 2 + ((((m + 1 + l : ℕ) : ℝ) - m) / 2 - 1) + -l = -1 + 1 by push_cast; ring, neg_add_cancel, absDet_zero, one_mul]⟩

end GeneralLinearForms.Deligne

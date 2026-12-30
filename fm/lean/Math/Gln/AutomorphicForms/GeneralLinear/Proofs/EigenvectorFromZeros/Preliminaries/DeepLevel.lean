import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.WeakApproximation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.MirabolicDecomposition
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.PrescribedWhittakerWeight
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeepLevelTriviality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.GeneralLinearWeakApproximation

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem psi_small (B : AdeleComponentProperties k) {D : (Ad k)ˣ} (hD : IsDif D) (c : k) (u : Pl k) (x : u.adicCompletion k)
    (hx : ‖x‖ ≤ ‖pv u D.val‖ / (‖pv u (algebraMap k (Ad k) c)‖ + 1)) : psi (algebraMap k (Ad k) c * ev u x) = 1 := by
  have hD0 : pv u D.val ≠ 0 := (D.isUnit.map (pv u)).ne_zero
  have key : D.val * ev u ((pv u D.val)⁻¹ * pv u (algebraMap k (Ad k) c) * x * 1) = algebraMap k (Ad k) c * ev u x := by
    refine B.ext _ _ ?_ fun w => ?_
    · rw [map_mul, map_mul, (B.ev u _).1, (B.ev u _).1, mul_zero, mul_zero]
    · rw [map_mul, map_mul]
      by_cases hw : w = u
      · subst hw
        rw [(B.ev w _).2.1, (B.ev w _).2.1]
        field_simp
      · rw [(B.ev u _).2.2 w hw, (B.ev u _).2.2 w hw, mul_zero, mul_zero]
  rw [← key]
  refine (hD.2.2 u _).2 ?_ 1 (by simp)
  have n0 : 0 < ‖pv u D.val‖ := norm_pos_iff.2 hD0
  have c0 : 0 ≤ ‖pv u (algebraMap k (Ad k) c)‖ := norm_nonneg _
  rw [norm_mul, norm_mul, norm_inv]
  calc ‖pv u D.val‖⁻¹ * ‖pv u (algebraMap k (Ad k) c)‖ * ‖x‖ ≤ ‖pv u D.val‖⁻¹ * ‖pv u (algebraMap k (Ad k) c)‖ * (‖pv u D.val‖ / (‖pv u (algebraMap k (Ad k) c)‖ + 1)) :=
        mul_le_mul_of_nonneg_left hx (mul_nonneg (inv_nonneg.2 n0.le) c0)
    _ = ‖pv u (algebraMap k (Ad k) c)‖ / (‖pv u (algebraMap k (Ad k) c)‖ + 1) := by field_simp
    _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith

theorem inJ_and_chi_eq_one_of_near_one (u₀ : Pl k) (δ ϖ₀ : (u₀.adicCompletion k)ˣ) (hm : 2 ≤ m) (hL : HasAddCharConductorMaximalIdeal u₀ δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ x : GL (Fin m) (u₀.adicCompletion k),
    (∀ a b, ‖(x.val - 1) a b‖ ≤ ε) → InJ u₀ δ 1 x ∧ chi u₀ δ ϖ₀ 1 x = 1 := by
  have d0 : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  have w0 : 0 < ‖ϖ₀.val‖ := norm_pos_iff.2 ϖ₀.ne_zero
  obtain ⟨e₁, he₁, h₁⟩ := pos_lb (Finset.univ : Finset (Fin m × Fin m)) (fun p => ‖δ.val‖ ^ ((p.2.val : ℤ) - p.1.val)) fun p _ => zpow_pos d0 _
  set E : ℝ := min (min (1 / 2) (e₁ / 2)) (min (‖δ.val‖ / 2) (‖δ.val‖ / 2 / (‖δ.val‖ ^ m / ‖ϖ₀.val‖))) with hE
  have E0 : 0 < E := lt_min (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (div_pos (by linarith) (div_pos (pow_pos d0 m) w0)))
  have E1 : E < 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have E2 : E < e₁ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have E3 : E < ‖δ.val‖ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have E4 : E * (‖δ.val‖ ^ m / ‖ϖ₀.val‖) < ‖δ.val‖ := by
    have := (min_le_right _ _).trans (min_le_right _ _) |>.trans_eq (rfl : _ = ‖δ.val‖ / 2 / (‖δ.val‖ ^ m / ‖ϖ₀.val‖)) |> fun h : E ≤ _ => h
    have p : 0 < ‖δ.val‖ ^ m / ‖ϖ₀.val‖ := div_pos (pow_pos d0 m) w0
    calc E * (‖δ.val‖ ^ m / ‖ϖ₀.val‖) ≤ ‖δ.val‖ / 2 / (‖δ.val‖ ^ m / ‖ϖ₀.val‖) * (‖δ.val‖ ^ m / ‖ϖ₀.val‖) := mul_le_mul_of_nonneg_right this p.le
      _ = ‖δ.val‖ / 2 := div_mul_cancel₀ _ p.ne'
      _ < ‖δ.val‖ := by linarith
  refine ⟨E, E0, fun x hx => ?_⟩
  have off : ∀ a b, a ≠ b → ‖x.val a b‖ ≤ E := fun a b hab => by
    have := hx a b
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hab, sub_zero] at this
  refine ⟨⟨norm_one, fun a b => ?_⟩, ?_⟩
  · have hp := h₁ (a, b) (Finset.mem_univ _)
    split_ifs with h1 h2
    · exact ((off a b h1.ne).trans E2.le).trans hp
    · subst h2
      have := hx a a
      rw [Matrix.sub_apply, Matrix.one_apply_eq] at this
      exact this.trans_lt E1
    · exact ((off a b h2).trans_lt E2).trans_le hp
  · unfold chi
    rw [div_one]
    set t : u₀.adicCompletion k := sup 0 x + ∑ a : Fin m, ∑ b : Fin m, if a.val + 1 = m ∧ b.val = 0 then x.val a b * δ ^ m / ϖ₀ else 0 with ht
    have n1 : ‖sup 0 x‖ < ‖δ.val‖ := by
      refine lt_of_le_of_lt ?_ E3
      unfold sup
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg E0.le fun a _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg E0.le fun b _ => ?_
      split_ifs with h
      · exact off a b fun e => by rw [e] at h; omega
      · rw [norm_zero]; exact E0.le
    have n2 : ‖∑ a : Fin m, ∑ b : Fin m, if a.val + 1 = m ∧ b.val = 0 then x.val a b * (δ : u₀.adicCompletion k) ^ m / ϖ₀ else 0‖ < ‖δ.val‖ := by
      refine lt_of_le_of_lt ?_ E4
      have p : 0 ≤ E * (‖δ.val‖ ^ m / ‖ϖ₀.val‖) := mul_nonneg E0.le (div_pos (pow_pos d0 m) w0).le
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun a _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun b _ => ?_
      split_ifs with h
      · rw [mul_div_assoc, norm_mul, norm_div, norm_pow]
        exact mul_le_mul_of_nonneg_right (off a b fun e => by rw [e] at h; omega) (div_pos (pow_pos d0 m) w0).le
      · rw [norm_zero]; exact p
    have n3 : ‖t‖ < ‖δ.val‖ := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt n1 n2)
    have := hL.1 (δ.val⁻¹ * t) (by rw [norm_mul, norm_inv, inv_mul_lt_iff₀ d0, mul_one]; exact n3)
    rwa [mul_inv_cancel_left₀ δ.ne_zero] at this

theorem main : AdelicBasicFactsHold → ConverseTheoremPreliminaries.SimpleSupercuspidalTypeExists → St_deep := by
  intro kit _ k _ _ m c S u₀ δ ϖ₀ hm hu hL _
  have B := kit.bas k
  obtain ⟨D, hD⟩ := kit.dif k
  obtain ⟨ε₀, h0, hty⟩ := inJ_and_chi_eq_one_of_near_one (m := m) u₀ δ ϖ₀ hm hL
  obtain ⟨e₁, he₁, h₁⟩ := pos_lb S (fun u => ‖pv u D.val‖ / (‖pv u (algebraMap k (Ad k) c)‖ + 1)) fun u _ =>
    div_pos (norm_pos_iff.2 (D.isUnit.map (pv u)).ne_zero) (by have := norm_nonneg (pv u (algebraMap k (Ad k) c)); linarith)
  have hε : 0 < min (1 / 2) (min ε₀ e₁) := lt_min (by norm_num) (lt_min h0 he₁)
  have gen : ∀ M₀ : (Ad k)ˣ, IsModulus₂ S M₀ → (∀ u ∈ S, ‖pv u M₀.val‖ ≤ min (1 / 2) (min ε₀ e₁)) → Deep c S u₀ δ ϖ₀ m M₀ := fun M₀ hM h =>
    ⟨hM, fun u hu' => ⟨((h u hu').trans (min_le_left _ _)).trans_lt (by norm_num), fun x hx =>
      psi_small B hD c u x ((hx.trans (h u hu')).trans (((min_le_right _ _).trans (min_le_right _ _)).trans (h₁ u hu')))⟩,
      fun x _ hx => hty x fun a b => (hx a b).trans ((h u₀ hu).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  obtain ⟨Ms, hMs, hs⟩ := MirabolicCongruenceInvariance.exists_modulus_norm_le B S _ hε
  exact ⟨Ms, gen Ms hMs hs, fun M₀ hM hle => gen M₀ hM fun u hu' => (hle u).trans (hs u hu')⟩

end GeneralLinearForms.Proofs₂.DeepLevelTriviality

import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Multiplicativity.Pair
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongElementIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.MaximalCompact

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis

namespace GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem transposeInv_transposeInv₆ {R : Type} [CommRing R] (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g := Units.ext (by simp [transposeInverse₃])

theorem transposeInv_one_eq_one {R : Type} [CommRing R] : transposeInverse₃ (1 : GL (Fin n) R) = 1 := Units.ext (by simp [transposeInverse₃])

theorem map_tt {R : Type} [CommRing R] (μ : GL (Fin n) R →₀ ℂ) : (μ.mapDomain transposeInverse₃).mapDomain transposeInverse₃ = μ := by
  rw [← Finsupp.mapDomain_comp]
  have : (transposeInverse₃ ∘ transposeInverse₃ : GL (Fin n) R → GL (Fin n) R) = id := funext transposeInv_transposeInv₆
  rw [this, Finsupp.mapDomain_id]

theorem act_one {H : Type} [Group H] (w : H → ℂ) : act (Finsupp.single 1 1) w = w := by
  funext g; simp [act]

theorem act_tr {H : Type} [Group H] (μ : H →₀ ℂ) (z : H) (w : H → ℂ) : act (μ.mapDomain (· * z)) w = act μ fun g => w (g * z) := by
  funext g
  unfold act
  rw [Finsupp.sum_mapDomain_index (by simp) (by intro a b c; ring)]
  simp [mul_assoc]

theorem theta_one_mem_maximalCompact (hc : St_cmp) (u : Pl k) : (th 1 : GL (Fin n) (u.adicCompletion k)) ∈ KO u n := by
  unfold th
  rw [transposeInv_one_eq_one, mul_one]
  refine (KO u n).mul_mem (GeneralLinearForms.Proofs₂.MirabolicFactorization.diagonalUnits_mem_maximalCompact (hc k n) u _ fun i => ?_) (GeneralLinearForms.Proofs₂.TriangularSubgroupsLongWeyl.wl_mem_KO u)
  simp

theorem norm_sum_le_of_norm_le (hb : AdeleComponentProperties k) (v : Pl k) {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (((hb.nrm v (f a)).2.2 _).2) (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem smoothOfLevel_mul_inv_maximalCompact (hb : St_bas) (hc : St_cmp) {u : Pl k} {t : u.adicCompletion k} {w : GL (Fin n) (u.adicCompletion k) → ℂ} (h : IsCongruenceRightInvariant u t w)
    {z : GL (Fin n) (u.adicCompletion k)} (hz : z ∈ KO u n) : IsCongruenceRightInvariant u t fun g => w (g * z⁻¹) := by
  intro κ hκ hk g
  have e : g * κ * z⁻¹ = g * z⁻¹ * (z * κ * z⁻¹) := by group
  show w (g * κ * z⁻¹) = w (g * z⁻¹)
  rw [e]
  refine h _ ((KO u n).mul_mem ((KO u n).mul_mem hz hκ) ((KO u n).inv_mem hz)) (fun a b => ?_) _
  have e2 : (z * κ * z⁻¹).val - 1 = z.val * (κ.val - 1) * z.inv := by
    have : z.val * z.inv = 1 := z.val_inv
    rw [mul_sub, sub_mul, mul_one, this]; rfl
  have hzz := ((hc k n).ko u z).1 hz
  rw [e2, Matrix.mul_apply]
  refine norm_sum_le_of_norm_le (hb k) u _ _ _ (norm_nonneg _) fun j _ => ?_
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (hzz j b).2 (norm_nonneg _)) ?_
  rw [mul_one, Matrix.mul_apply]
  refine norm_sum_le_of_norm_le (hb k) u _ _ _ (norm_nonneg _) fun i _ => ?_
  rw [norm_mul]
  calc ‖z.val a i‖ * ‖(κ.val - 1) i j‖ ≤ 1 * ‖t‖ := mul_le_mul (hzz a i).1 (hk i j) (norm_nonneg _) zero_le_one
    _ = ‖t‖ := one_mul _

theorem sml_of_sph {u : Pl k} {w : GL (Fin n) (u.adicCompletion k) → ℂ} (h : Sph u w) (t : u.adicCompletion k) : IsCongruenceRightInvariant u t w :=
  fun κ hκ _ g => h κ hκ g

theorem ci_apply (χ : (Ad k)ˣ →* ℂ) (z : (Ad k)ˣ) : ci χ z = (χ z)⁻¹ := by
  have : χ z⁻¹ * χ z = 1 := by rw [← map_mul]; simp
  exact eq_inv_of_mul_eq_one_left this

theorem cu_ci_eq_inv (χ : (Ad k)ˣ →* ℂ) (u : Pl k) (t : (u.adicCompletion k)ˣ) : cu (ci χ) u t = (cu χ u t)⁻¹ := ci_apply _ _

theorem chAt_ci_inv {χ : (Ad k)ˣ →* ℂ} {v : Pl k} {e : ℂ} (h : IsUnramifiedWithValueAt χ v e) : IsUnramifiedWithValueAt (ci χ) v e⁻¹ := by
  intro t j hj
  rw [ci_apply, h t j hj, _root_.inv_zpow]

theorem localCharacter_eq_one_of_norm_eq_one (hb : St_bas) {χ : (Ad k)ˣ →* ℂ} {v : Pl k} {e : ℂ} (h : IsUnramifiedWithValueAt χ v e) (x : (v.adicCompletion k)ˣ) (hx : ‖x.val‖ = 1) : cu χ v x = 1 := by
  have := h x 0 ((((hb k).nrm v x.val).2.1 0).2 (by simpa using hx))
  simpa [cu] using this

theorem char_ci {χ : (Ad k)ˣ →* ℂ} (h : IsChar χ) : IsChar (ci χ) where
  cont := h.cont.comp continuous_inv
  abs z := by rw [ci_apply, norm_inv, h.abs, inv_one]
  triv x := by rw [ci_apply, h.triv, inv_one]

theorem ram_ci {χ : (Ad k)ˣ →* ℂ} {l : Pl k} {N : ℕ} (h : Ram l N χ) (hm : m ≤ N) : Ram l m χ ∧ Ram l m (ci χ) := by
  refine ⟨fun i h0 hi => h i h0 (hi.trans hm), fun i h0 hi => ?_⟩
  obtain ⟨x, hx, hne⟩ := h i h0 (hi.trans hm)
  refine ⟨x, hx, fun hh => hne ?_⟩
  rw [cu_ci_eq_inv, inv_pow, inv_eq_one] at hh
  exact hh

theorem far {q : ℝ} (hq : 1 < q) {ρ : ℝ} (hρ : 0 < ρ) : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖ζ * (q : ℂ) ^ (-(s - 1 / 2))‖ < ρ := by
  have hq0 : 0 < q := by linarith
  refine ⟨1 / 2 - Real.log ρ / Real.log q, fun s hs ζ hζ => ?_⟩
  rw [norm_mul, hζ, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
  have hl : 0 < Real.log q := Real.log_pos hq
  have h1 : (-(s - 1 / 2)).re = -(s.re - 1 / 2) := by simp
  rw [h1, Real.rpow_def_of_pos hq0, ← Real.lt_log_iff_exp_lt hρ]
  have : -Real.log ρ / Real.log q < s.re - 1 / 2 := by rw [neg_div]; linarith
  rw [div_lt_iff₀ hl] at this
  nlinarith

end GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation

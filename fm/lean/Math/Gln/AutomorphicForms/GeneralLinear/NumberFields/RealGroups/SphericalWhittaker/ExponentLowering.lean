import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.PrincipalSeriesCalculus

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.ArchimedeanSphericalSigns Proj
namespace Lowering
variable {n : ℕ} {L : List CharacterEntry}

theorem even (L : List CharacterEntry) (k : ℤ) : NormalisedPrincipalSeries (𝕜 := ℝ) (n := n + 1) (sh1 L n (2 * k, 0)) = NormalisedPrincipalSeries L := by
  have l := jacquetFunctionals_lst_holds n L 0 0 (2 * k, 0) 0
  have c := modulus_character_kernel_rules ℝ
  have : ∀ (i : Fin (n + 1)) (t : ℝˣ), ArchimedeanWhittaker.ch ((sh1 L n (2 * k, 0)).getD i 0) t = ArchimedeanWhittaker.ch (L.getD i 0) t := fun i t => by
    rcases (Nat.le_of_lt_succ i.2).lt_or_eq with h | h
    · rw [l.2.2.2.2.1 i h]
    · rw [h, l.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1 _ _ (by simp [wt, dd]), mul_one]
  simp only [NormalisedPrincipalSeries, this]

theorem vv_mul_vv_mul_mem_II {f : GL (Fin (n + 1)) ℝ → ℂ} (hf : f ∈ NormalisedPrincipalSeries (sh1 L n (0, -2))) (a) : vv a * vv a * f ∈ NormalisedPrincipalSeries L := by
  have k1 := ((partition_of_unity_leibniz_rule ℝ n f hf.1).2.2.2 _ hf a).1
  have k2 := ((partition_of_unity_leibniz_rule ℝ n _ k1.1).2.2.2 _ k1 a).1
  have l := fun e e' => (jacquetFunctionals_lst_holds n L 0 0 e e').2.2.2.2.2.1
  rw [l, l, show ((0, -2) : CharacterEntry) + tau ℝ + tau ℝ = (2 * 1, 0) by simp [tau, dd]; norm_num, even] at k2
  rwa [mul_assoc]

theorem div_mem_principalSeries_shift {f : GL (Fin (n + 1)) ℝ → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) : (fun g => f g / nv g) ∈ NormalisedPrincipalSeries (sh1 L n (0, -2)) := by
  have v := partition_of_unity_leibniz_rule ℝ n
  have l := fun e e' => (jacquetFunctionals_lst_holds n L 0 0 e e').2.2.2.2.2.1
  have k : ∀ a, (fun g => ub a g * (ub a g * f g)) ∈ NormalisedPrincipalSeries (sh1 L n (0, -2)) := fun a => by
    have k1 := ((v f hf.1).2.2.2 _ hf a).2
    have k2 := ((v _ k1.1).2.2.2 _ k1 a).2
    rwa [l, show -tau ℝ + -tau ℝ = ((0, -2) : CharacterEntry) + (2 * -1, 0) by simp [tau, dd]; norm_num, ← l, even] at k2
  rw [show (fun g => f g / nv g) = ∑ a, fun g => ub a g * (ub a g * f g) from funext fun g => by
    rw [← one_mul (f g / _), ← (v f hf.1).2.1 g, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by simp [ub, vv, cc]; ring]
  exact Finset.sum_induction _ (· ∈ NormalisedPrincipalSeries _) (fun f f' h h' => by simpa using (s_JacquetFunctionals_St_k1d ℝ _ _ f f' h h').1 1) (zero_mem (k 0)) fun a _ => k a

theorem kill {l : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] ℂ} (hl : Ctk (NormalisedPrincipalSeries L) l) {f} (hf : f ∈ NormalisedPrincipalSeries L) (h : ∀ g, l (fun x => f (x * g)) = 0) (X) : l (li X f) = 0 := by
  obtain ⟨N, C, hN⟩ := hl
  obtain ⟨A, δ, hδ, hA⟩ := s_JacquetFunctionals_St_k6 ℝ n L 0 N
  obtain ⟨_, _, hk⟩ := s_JacquetFunctionals_St_k3 ℝ n L 0 (N + 2)
  obtain ⟨B, hB⟩ := (hk L (fun i _ => by simp) f hf).1
  have d := s_JacquetFunctionals_St_k1d ℝ n L
  let M := ‖fun a b => X a b‖
  have e1 : ∀ᶠ t : ℝ in 𝓝 0, (1 + t • X).det ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) (by simp)
  have e2 : ∀ᶠ t : ℝ in 𝓝 0, t * M < δ := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  have e3 : Tendsto (fun t : ℝ => C * (A * M ^ 2 * B) * t) (𝓝[>] 0) (𝓝 0) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine norm_le_zero_iff.1 (ge_of_tendsto e3 ?_)
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin] with t h1 h2 (h3 : 0 < t)
  let y := GeneralLinearGroup.mkOfDetNeZero _ h1
  have hy : y.val - 1 = t • X := add_sub_cancel_left _ _
  have := hA L (fun i _ => by simp) f hf B y (t * M) (by positivity) h2.le (fun a b => by
    rw [hy, Matrix.smul_apply, norm_smul, Real.norm_of_nonneg h3.le]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ b).trans (norm_le_pi_norm (fun a b => X a b) a)) h3.le) hB
  rw [show (fun x => f (x * y) - f x - li (y.val - 1) f x) = (-(t : ℂ)) • li X f + ((-1 : ℂ) • f + fun x => f (x * y)) from funext fun x => by
    simp [hy, li_eq_sum_single hf.1 (t • X), li_eq_sum_single hf.1 X, Finset.mul_sum, mul_assoc]; ring] at this
  have := hN _ ((d _ _ ((d f f hf hf).2.1 X) ((d _ _ hf (right_mem hf y)).1 (-1))).1 _) _ this
  rw [map_add, map_add, map_smul, map_smul, h, show l f = 0 by simpa using h 1] at this
  refine le_of_mul_le_mul_left (le_trans (by simp [abs_of_pos h3]) (this.trans_eq (by ring))) h3

end Lowering
open Lowering

theorem s_down (hp : St_proj) (hm : St_mul) : St_down := by
  intro μ m L e s hμ hS
  refine ⟨⟨div_mem_principalSeries_shift hS.1, fun o ho => ?_⟩, fun hA h0 => funext fun g => ?_⟩
  · simp [hS.2 o ho, show nv o = 1 by simpa [realDiagonalUnit_one] using last_row_norm_iwasawa ℝ m 1 1 o uni_one ho]
  have d := s_JacquetFunctionals_St_k1d ℝ (m + 1) L
  let U : Submodule ℂ (GL (Fin (m + 1)) ℝ → ℂ) :=
    { carrier := {f | f ∈ NormalisedPrincipalSeries L ∧ ∀ g, lam μ 1 L (fun x => f (x * g)) = 0}
      zero_mem' := ⟨zero_mem hS.1, fun _ => map_zero _⟩
      add_mem' := fun h h' => ⟨by simpa using (d _ _ h.1 h'.1).1 1, fun g => (map_add _ _ _).trans (by rw [h.2 g, h'.2 g, add_zero])⟩
      smul_mem' := fun c f h => ⟨smul_mem h.1 c, fun g => (map_smul _ c fun x => f (x * g)).trans (by rw [h.2 g, smul_zero])⟩ }
  have hU := hp.2 m L e U hA (fun f hf => ⟨hf.1, fun a b => ⟨(d f f hf.1 hf.1).2.2.1 a b, fun g => by
    rw [← kill (Proofs₂.ArchimedeanAveragedIntegral.ctk s_ArchimedeanWhittaker_St_lam jacquetFunctionals_lst_holds μ 1 L hμ one_ne_zero) (right_mem hf.1 g)
      (fun g' => by simpa only [mul_assoc] using hf.2 (g' * g)) (g.val * single a b 1 * g⁻¹.val), funext ((s_JacquetFunctionals_St_k1b ℝ _ _ _ hf.1.1 hf.1.1 _).2.1 g),
      ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, Units.inv_mul_cancel_right, entryDeriv_eq_lieDeriv_single]⟩⟩) s ⟨hS.1, congrFun h0⟩ hS
  have v := ((partition_of_unity_leibniz_rule ℝ m s hS.1.1).1 0).1
  have h1 := hm μ _ L _ (vv 0 * vv 0) hμ (s_JacquetFunctionals_St_k1 ℝ _ _ _ v v).2.2.2.1 (fun g u hu => by
    simp [vv, mul_apply, fun a => hu a 0 a.zero_le]) (fun f hf => vv_mul_vv_mul_mem_II hf 0) _ (right_mem (div_mem_principalSeries_shift hS.1) g)
  have h2 : ∀ x, vv 0 x = ∑ a, vv a (x * g) * g⁻¹.val a 0 := fun x => by
    have : x.val (Fin.last m) 0 = ∑ a, (x * g).val (Fin.last m) a * g⁻¹.val a 0 := by rw [← mul_apply, ← Units.val_mul, mul_inv_cancel_right]
    simp only [vv, cc, this]
    simp
  rw [show (vv 0 * vv 0 * fun x => s (x * g) / nv (x * g)) = ∑ a, ∑ b, (g⁻¹.val a 0 * g⁻¹.val b 0 : ℂ) • fun x => (vv a * ub b * s : _ → ℂ) (x * g) from funext fun x => by
    simp only [Pi.mul_apply, h2 x, Finset.sum_mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp [ub, vv, cc]; ring] at h1
  simp only [map_sum, map_smul, (hU _ _).2 g, smul_zero, Finset.sum_const_zero] at h1
  simpa [vv, cc, wl, Wf, one_apply] using h1.symm

end GeneralLinearForms.Least

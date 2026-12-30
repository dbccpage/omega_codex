import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.SphericalWhittakerBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GrowthBounds.FiniteIwasawa
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.WhittakerGauge.FinitePlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_gwY
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.GodementJacquet.FinitePlaceIwasawaHeight GeneralLinearForms.Proofs₂.WhittakerGaugeEstimate

theorem trF (hb : St_base) (hl : ExistsLocalLevelsAndUniformisers) (h1 : St_f1) (hiwa : LocalIwasawaDecomposition₃) (k : Type) [Field k] [NumberField k] (v : Pl k) (n r : ℕ)
    (W W₀ : GL (Fin n) (v.adicCompletion k) → ℂ) (y : GL (Fin n) (v.adicCompletion k)) (hWy : ∀ g, W g = W₀ (g * y))
    (hL0 : IsLocallyGaugeBounded v W₀ r 1 ‖W₀ 1‖) : ∃ c B, IsLocallyGaugeBounded v W r c B := by
  have hU := hb.mat (v.adicCompletion k) n
  have uni_mul : ∀ a b : GL (Fin n) (v.adicCompletion k), Uni a → Uni b → Uni (a * b) := fun a b ha hb =>
    ((hU.z0 (a * b)).2.1).mpr ((hU.zs 0).2.1 a b ((hU.z0 a).2.1.mp ha) ((hU.z0 b).2.1.mp hb))
  obtain ⟨δ, ϖ, hδϖ⟩ := hl k
  obtain ⟨Sl, hSl⟩ := exists_finset_iwasawa_exponents hiwa h1 v n (ϖ v) (hδϖ v).2 y
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ∑ l ∈ Sl, hgt (fun j => ϖ v ^ l j) := ⟨_, rfl⟩
  obtain ⟨cR, hcR⟩ : ∃ cR : ℝ, cR = ∑ l ∈ Sl, ∑ i : Fin n, ‖(rt (fun j => ϖ v ^ l j) i).val‖⁻¹ := ⟨_, rfl⟩
  refine ⟨cR, ‖W₀ 1‖ * H ^ r, fun y' t o hy' ho => ?_⟩
  obtain ⟨l, hl, y'', x, hy'', hx, hoy⟩ := hSl o ho
  set s : Fin n → (v.adicCompletion k)ˣ := fun j => ϖ v ^ l j with hs
  have e : W (y' * dg t * o) = W₀ ((y' * (dg t * y'' * (dg t)⁻¹)) * dg (t * s) * x) := by
    rw [hWy, ← dg_mul_dg, show y' * dg t * o * y = y' * dg t * (o * y) by group, hoy]
    group
  have hY : Uni (y' * (dg t * y'' * (dg t)⁻¹)) := uni_mul _ _ hy' (unipotent_conj_diagonalUnit t hy'')
  obtain ⟨hB, hC⟩ := hL0 _ (t * s) x hY hx
  have hHs : hgt s ≤ H := by
    rw [hH, hs]
    exact Finset.single_le_sum (f := fun l => hgt (fun j => ϖ v ^ l j)) (fun l _ => torusHeight_nonneg _) hl
  rw [e]
  constructor
  · calc _ ≤ ‖W₀ 1‖ * hgt (t * s) ^ r := hB
      _ ≤ ‖W₀ 1‖ * (hgt t * H) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (torusHeight_nonneg _)
          ((torusHeight_mul_le t s).trans (mul_le_mul_of_nonneg_left hHs (torusHeight_nonneg t))) r) (norm_nonneg _)
      _ = ‖W₀ 1‖ * H ^ r * hgt t ^ r := by ring
  · intro hne i hi
    have h1' := hC hne i hi
    rw [simpleRoot_mul₂, Units.val_mul, norm_mul] at h1'
    have hs0 : 0 < ‖(rt s i).val‖ := norm_pos_iff.mpr (rt s i).ne_zero
    have h2' : ‖(rt t i).val‖ ≤ ‖(rt s i).val‖⁻¹ := by
      calc ‖(rt t i).val‖ = ‖(rt t i).val‖ * ‖(rt s i).val‖ * ‖(rt s i).val‖⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hs0.ne', mul_one]
        _ ≤ 1 * ‖(rt s i).val‖⁻¹ := mul_le_mul_of_nonneg_right h1' (inv_nonneg.mpr hs0.le)
        _ = ‖(rt s i).val‖⁻¹ := one_mul _
    refine h2'.trans ?_
    rw [hcR]
    exact sum_le_of_mem Sl (fun l i => ‖(rt (fun j => ϖ v ^ l j) i).val‖⁻¹)
      (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) hl i

theorem finitePart_translate_bound (hB : St_base) (hsim : St_sim) (hl : ExistsLocalLevelsAndUniformisers) (h1 : St_f1) (hiwa : LocalIwasawaDecomposition₃) (hsh : ShintaniFormula₂) (hpb : PieriSolutionBound) (huq : PieriFunctionUniqueness) (k : Type) [Field k] [NumberField k] (n : ℕ) (T : Finset (Pl k)) (a : Sys k)
    (b : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k) → ℂ) (ha : ∀ v ∉ T, (a v).card = n ∧ ∀ z ∈ a v, (q v ^ 2)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q v ^ 2)
    (hb : ∀ v ∉ T, GodementJacquet.Sph v (a v) (b v) ∧ b v 1 = 1) (y₀ : G k n) :
    ∃ (r : ℕ) (M : (Ad k)ˣ) (B : ℝ), ∀ (y : G k n) (t : Fin n → (Ad k)ˣ) (o : G k n), Uni y → (∀ v, gv v o ∈ KO v n) →
      (∃ j, t j = 1) → (∀ j, ∀ v ∈ T, pv v (t j).val = 1) →
      ‖∏ᶠ v : {v // v ∉ T}, b v.1 (gv v.1 (y * dg t * o * y₀))‖ ≤ B * ∏ i : Fin n with i.val + 1 < n, ∏ᶠ v : Pl k, mx ‖pv v (rt t i).val‖ ^ r ∧
      (∏ᶠ v : {v // v ∉ T}, b v.1 (gv v.1 (y * dg t * o * y₀)) ≠ 0 → ∀ i : Fin n, i.val + 1 < n → IsIntegralAdele₂ (M.val * (rt t i).val)) := by
  obtain ⟨r0, hr0⟩ := gS2 hB hsh hsim hpb huq n
  have hf := Filter.eventually_cofinite.1 ((hB.cmp k n).ae y₀)
  have hin : ∀ v, v ∉ hf.toFinset → gv v y₀ ∈ KO v n := fun v hv => not_not.1 fun h => hv (hf.mem_toFinset.2 h)
  have heq : ∀ v, v ∉ T → v ∉ hf.toFinset → (fun x => b v (x * gv v y₀)) = b v := fun v hvT hv =>
    funext fun x => (hb v hvT).1.2.2.1 _ (hin v hv) x
  have := gauge_bound_finite_places hB hsim k n T hf.toFinset (fun v x => b v (x * gv v y₀)) r0
    (fun v hvT hv => by
      show IsLocallyGaugeBounded v (fun x => b v (x * gv v y₀)) r0 1 1
      rw [heq v hvT hv]
      have hl := hr0 k v (a v) (b v) (ha v hvT).1 (ha v hvT).2 (hb v hvT).1
      rwa [(hb v hvT).2, norm_one] at hl)
    (fun v hvT hv x hx => by
      show (fun x => b v (x * gv v y₀)) x = 1
      rw [heq v hvT hv, ← one_mul x, (hb v hvT).1.2.2.1 _ hx, (hb v hvT).2])
    (fun v => by
      by_cases hv : v ∈ T
      · exact ⟨0, 0, 0, fun h => absurd hv h⟩
      · obtain ⟨c, B, h⟩ := trF hB hl h1 hiwa k v n r0 (fun x => b v (x * gv v y₀)) (b v) (gv v y₀) (fun _ => rfl)
          (hr0 k v (a v) (b v) (ha v hv).1 (ha v hv).2 (hb v hv).1)
        exact ⟨r0, c, B, fun _ => h⟩)
  simpa only [← map_mul] using this

end GeneralLinearForms.Proofs₂.GammaPoleCount_gwY

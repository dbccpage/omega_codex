import Gln.AutomorphicForms.UnramifiedPlaces.GramMatrix
import Gln.AutomorphicForms.UnramifiedPlaces.HodgeRiemann
import Gln.AutomorphicForms.UnramifiedPlaces.PolarSum
import Gln.AutomorphicForms.UnramifiedPlaces.PowerSums
import Gln.GaussianModel.TensorProducts.Volume.Main
import Gln.GaussianModel.TensorProducts.FibreProduct.Main
import Gln.GaussianModel.Ramanujan.Automorphic.HeckeLatticeSums

noncomputable section
namespace UnramifiedPlaces
open GaussianTensorProducts GaussianTensorProducts.WeilInequalityCycles Grand Grand.Limit Real Theory Finset Filter Number

theorem neBot_large : (Polar.large fun r : ℝ => r).NeBot :=
  have : Tendsto (fun r : ℝ => r) atTop (Polar.large fun r : ℝ => r) := tendsto_comap_iff.2 (tendsto_atTop_mono le_big tendsto_id)
  this.neBot

theorem rough_bump {ι : Type} (R : ι → ℝ) (χ : ContDiffBump (0 : ℝ)) : WeilInequalityCycles.Rough R fun _ => ⇑χ := by
  obtain ⟨K, k⟩ := (χ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport χ.hasCompactSupport (by simp)
  refine ⟨fun _ => K, .const _, fun _ x => ⟨(abs_of_nonneg χ.nonneg).trans_le χ.le_one, fun s => (k.dist_le_mul s x).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (K : ℝ)]) (abs_nonneg _)

theorem exists_width (m : ℕ) : ∃ ρ > (0 : ℝ), ρ ≤ 1 / 10 ∧ 12 * ρ * (m + 1) ≤ 1 := by
  obtain ⟨ρ, r, l⟩ := exists_pos_mul_lt one_pos (12 * (m + 1 : ℝ))
  exact ⟨ρ, r, by nlinarith [m.cast_nonneg (α := ℝ)], by linarith⟩

theorem exists_trace_le {I : Type} (P : Type) {n : I → ℕ} [Fintype I] [Setting I n P] [Nonempty I] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
    {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {q M : ℕ} (vec : ∀ k, IsVector M (A k) (F k)) (pr : q.Prime) (out : ¬q ∣ 6 * M) :
    ∃ K : ℝ, ∀ᶠ j : ℕ in atTop, ‖Number.trace A q j‖ ≤ K := by
  classical
  obtain ⟨F, vec, v, pos, vol⟩ := exists_volume P vec
  have ne := (vec (Classical.arbitrary I)).level_ne
  obtain ⟨ρ, r, r', small⟩ := exists_width (Fintype.card (Bool × Slot n))
  let χ : ContDiffBump (0 : ℝ) := ⟨ρ / 4, ρ / 2, by linarith, by linarith⟩
  have ar : Number.Around (ρ / 2) 0 χ := fun s h => not_lt.1 fun l => h (χ.zero_of_le_dist l.le)
  have nz : ⇑χ ≠ 0 := fun e => by simpa [e] using χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
  obtain ⟨C, C₀, h⟩ := exists_signed P (φ := fun _ _ => χ) vec r r' small pr out fun _ => rough_bump (fun r : ℝ => r) χ
  have lq : 0 < log q := log_pos (Nat.one_lt_cast.2 pr.one_lt)
  have far := (tendsto_natCast_atTop_atTop.atTop_mul_const lq).eventually_ge_atTop C₀
  refine ⟨3 * Fintype.card (∀ k, Fin (n k)), far.mono fun j far => ?_⟩
  let T (σ : Bool) : ℝ := bif σ then j * log q else 0
  obtain ⟨𝒯, S, B, y, legs, h, s, mem⟩ := h (fun σ _ => T σ) (fun _ => .const _) (fun _ => rfl) fun _ => far
  have f : Forms (fun _ => M) 𝒯 F A ρ v := ⟨vec, vol, Hodge.mem_levels legs ne, r, by linarith, fun i => (legs i).trans five_le⟩
  have le : T false ≤ T true := mul_nonneg j.cast_nonneg lq.le
  have := neBot_large
  rw [trace_eq]
  refine norm_powerSum_le pr.two_le r' χ.continuous (fun _ => χ.nonneg) nz ar fun a b ha hb => ?_
  exact h.gram (T := T) (p := fun σ τ => polar q (eigen A q) (tilted χ (T σ)) (tilted χ (T τ))) f s pr mem pos ar (Lip.of_smooth χ.contDiff χ.hasCompactSupport) le (fun _ _ => rfl) ha hb

theorem tempered {n M q : ℕ} {A : GaussianFoundations.Ideles.Place ℚ → Fin n → ℂ} {F : GL (Fin n) 𝔸 → ℂ} (v : GaussianTensorProducts.IsVector M A F) (pr : q.Prime) (out : ¬q ∣ 6 * M) (i) :
    ‖A (place q) i‖ = 1 := by
  have prod := RamanujanBound.Cusp.norm_prod_eq_one v.isCuspForm (v.satake_place pr fun h => out (h.mul_left 6))
  obtain l | l := le_or_gt n 1
  · have := Fin.subsingleton_iff_le_one.2 l
    rw [← Fintype.prod_subsingleton (A (place q)) i, prod]
  obtain ⟨P, ⟨_⟩⟩ := exists_setting (fun _ : Unit => n) fun _ => l
  obtain ⟨K, h⟩ := exists_trace_le P (n := fun _ : Unit => n) (A := fun _ => A) (F := fun _ => F) (fun _ => v) pr out
  refine norm_eq_one_of_powerSums (K := K) (h.mono fun j h => ?_) prod i
  rwa [Number.trace, Fintype.prod_unique] at h

end UnramifiedPlaces

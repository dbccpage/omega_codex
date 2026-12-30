import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.RootMap
open Filter Topology
namespace PadicSections.G.LocalCurveModels
section
variable {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] {B : Type} [Field B]
variable {l : ℕ} [Fact l.Prime] [CharP B l]

theorem completeSpace_tiltNormedField (sh : B →*₀ C)
    (hadd : ∀ a b, ‖sh (a + b) - sh a - sh b‖ ≤ (l : ℝ)⁻¹ * max ‖sh a‖ ‖sh b‖)
    (hn : ‖(l : C)‖ = (l : ℝ)⁻¹) (hp : Function.Surjective fun a : B => a ^ l)
    (hsys : ∀ ξ : ℕ → C, (∀ n, ξ (n + 1) ^ l = ξ n) → ∃! a : B, ∀ n b, b ^ l ^ n = a → sh b = ξ n) :
    letI := TiltNormedField sh (norm_sharp_add_le_max (one_le_prime_cast_real sh hadd hn hp) sh hadd); CompleteSpace B := by
  letI := TiltNormedField sh (norm_sharp_add_le_max (one_le_prime_cast_real sh hadd hn hp) sh hadd)
  have hl1 := one_le_prime_cast_real sh hadd hn hp
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  set lam : ℝ := (l : ℝ)⁻¹ with hlam
  have hlam0 : 0 < lam := inv_pos.mpr (by linarith)
  have hlam1 : lam < 1 := inv_lt_one_of_one_lt₀ hl
  set rt := PerfectRootMap hp
  refine Metric.complete_of_convergent_controlled_sequences (fun N => lam ^ (l ^ N)) (fun N => pow_pos hlam0 _) ?_
  intro u hu
  have hu' : ∀ N k k', N ≤ k → N ≤ k' → ‖sh (u k - u k')‖ < lam ^ (l ^ N) := fun N k k' h1 h2 => hu N k k' h1 h2
  have hv1 : ∀ k, ‖sh (u k - u 0)‖ ≤ 1 := fun k => by
    have := hu' 0 k 0 (Nat.zero_le _) le_rfl
    simp only [pow_zero, pow_one] at this
    linarith
  let w : ℕ → ℕ → C := fun m k => sh (rt^[m] (u k - u 0))
  have hcau : ∀ m, CauchySeq (w m) := by
    intro m
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one hε hlam1
    refine ⟨n + m, fun k hk k' hk' => ?_⟩
    rw [dist_eq_norm]
    have hd := hu' (n + m) k k' hk hk'
    have hxy : ‖sh (rt^[m] (u k - u 0) - rt^[m] (u k' - u 0))‖ ≤ lam ^ (l ^ n) := by
      have e := norm_sh_iterate_root_sub_pow sh hadd hn hp m (u k - u 0) (u k' - u 0)
      rw [sub_sub_sub_cancel_right] at e
      rw [← e, pow_add, pow_mul] at hd
      exact ((pow_lt_pow_iff_left₀ (norm_nonneg _) (pow_nonneg hlam0.le _)
        (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)).mp hd).le
    calc ‖w m k - w m k'‖ ≤ lam ^ (n + 1) := norm_sharp_sub_sharp_le_inv_pow_succ sh hadd hn hp n
          (norm_sh_iterate_root_le_one sh hadd hn hp m (hv1 k)) (norm_sh_iterate_root_le_one sh hadd hn hp m (hv1 k')) hxy
      _ ≤ lam ^ n := pow_le_pow_of_le_one hlam0.le hlam1.le (Nat.le_succ n)
      _ < ε := hn'
  choose ξ hξ using fun m => cauchySeq_tendsto_of_complete (hcau m)
  have hcomp : ∀ n, ξ (n + 1) ^ l = ξ n := by
    intro n
    have h1 : Tendsto (fun k => w (n + 1) k ^ l) atTop (𝓝 (ξ (n + 1) ^ l)) := (hξ (n + 1)).pow l
    have e : (fun k => w (n + 1) k ^ l) = w n := by
      funext k
      simp only [w]
      rw [← map_pow, Function.iterate_succ_apply', perfectRootMap_pow]
    rw [e] at h1
    exact tendsto_nhds_unique h1 (hξ n)
  obtain ⟨β, hβ, -⟩ := hsys ξ hcomp
  have hβr : ∀ m, sh (rt^[m] β) = ξ m := fun m => hβ m _ (perfectRootMap_iterate_pow hp m β)
  have hβ1 : ‖sh β‖ ≤ 1 := by
    have e := hβr 0
    simp only [Function.iterate_zero, id] at e
    rw [e]
    refine le_of_tendsto' (hξ 0).norm (fun k => ?_)
    simp only [w, Function.iterate_zero, id]
    exact hv1 k
  refine ⟨β + u 0, ?_⟩
  have hv : Tendsto (fun k => u k - u 0) atTop (𝓝 β) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one hε hlam1
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hξ n) lam hlam0
    refine ⟨K, fun k hk => ?_⟩
    have h1 : ‖sh (rt^[n] (u k - u 0)) - sh (rt^[n] β)‖ ≤ lam := by
      rw [hβr n, ← dist_eq_norm]; exact (hK k hk).le
    have h2 := norm_sharp_sub_le_of_perfectRootMap_iterate sh hadd hn hp n (hv1 k) hβ1 h1
    show ‖sh ((u k - u 0) - β)‖ < ε
    calc _ ≤ lam ^ (l ^ n) := h2
      _ ≤ lam ^ n := pow_le_pow_of_le_one hlam0.le hlam1.le (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le
      _ < ε := hn'
  have := hv.add_const (u 0)
  simpa using this
end
end PadicSections.G.LocalCurveModels

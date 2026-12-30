import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part04
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part08
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.DerivativeOfLogarithm
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.LowCoefficientBound
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.LiftExistence

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf Filter
section
variable {l : ℕ} [Fact l.Prime]
theorem one_lt_prime_cast : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
theorem norm_root_prime_bounds {z : ℂ_[l]} {n : ℕ} (h : z ^ (n + 1) = l) : ‖z‖ ^ (n + 1) = (l : ℝ)⁻¹ ∧ 0 < ‖z‖ ∧ ‖z‖ ≤ 1 ∧ ‖z‖ ≠ 1 := by
  have hl : (1 : ℝ) < l := one_lt_prime_cast
  have hi0 : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hi1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
  have hn : ‖z‖ ^ (n + 1) = (l : ℝ)⁻¹ := by rw [← norm_pow, h, norm_prime_padicComplex₁₅]
  refine ⟨hn, (norm_nonneg _).lt_of_ne fun e => ?_, (pow_le_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).1 (by rw [hn]; exact hi1.le), fun e => ?_⟩
  · rw [← e, zero_pow (Nat.succ_ne_zero n)] at hn; exact hi0.ne hn
  · rw [e, one_pow] at hn; exact hi1.ne hn.symm
theorem inv_le_norm_sub_roots_prime {u : ℕ → ℂ_[l]} (hu : ∀ n, u n ^ (n + 1) = l) {a b : ℕ} (h : a ≠ b) : (l : ℝ)⁻¹ ≤ ‖u a - u b‖ := by
  obtain ⟨ha, ha0, ha1, han⟩ := norm_root_prime_bounds (hu a)
  have hb := (norm_root_prime_bounds (hu b)).1
  have hne : ‖u a‖ ≠ ‖u b‖ := fun e => by
    rw [← e, ← ha] at hb
    exact h (Nat.succ_injective (pow_right_injective₀ ha0 han hb)).symm
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg])]
  exact le_max_of_le_left (ha.symm.le.trans (pow_le_of_le_one (norm_nonneg _) ha1 (Nat.succ_ne_zero a)))
theorem exists_norm_le_notMem_finiteDimensional (W : Submodule ℚ_[l] ℂ_[l]) [FiniteDimensional ℚ_[l] W] : ∃ w : ℂ_[l], ‖w‖ ≤ ((l : ℝ) ^ 2)⁻¹ ∧ w ∉ W := by
  by_contra hc
  push_neg at hc
  have hl : (1 : ℝ) < l := one_lt_prime_cast
  have hl0 : (0 : ℝ) < l := by linarith
  have hex : ∀ n : ℕ, ∃ z : ℂ_[l], z ^ (n + 1) = l := fun n => IsAlgClosed.exists_pow_nat_eq _ (Nat.succ_pos n)
  choose u hu using hex
  have hw : ∀ n, ‖(l : ℂ_[l]) ^ 2 * u n‖ ≤ ((l : ℝ) ^ 2)⁻¹ := fun n => by
    rw [norm_mul, norm_pow, norm_prime_padicComplex₁₅, inv_pow]; exact mul_le_of_le_one_right (by positivity) (norm_root_prime_bounds (hu n)).2.2.1
  haveI : ProperSpace W := FiniteDimensional.proper ℚ_[l] W
  let x : ℕ → W := fun n => ⟨_, hc _ (hw n)⟩
  obtain ⟨a, -, ψ, hψ, ht⟩ := (isCompact_closedBall (0 : W) 1).tendsto_subseq (x := x) fun n => by
    rw [mem_closedBall_zero_iff]; exact (hw n).trans (inv_le_one_of_one_le₀ (one_le_pow₀ hl.le))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ht.cauchySeq (((l : ℝ) ^ 3)⁻¹) (by positivity)
  have h1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at h1
  have h2 : ‖(x ∘ ψ) N - (x ∘ ψ) (N + 1)‖ = ((l : ℝ) ^ 2)⁻¹ * ‖u (ψ N) - u (ψ (N + 1))‖ := by
    show ‖(l : ℂ_[l]) ^ 2 * u (ψ N) - (l : ℂ_[l]) ^ 2 * u (ψ (N + 1))‖ = _
    rw [← mul_sub, norm_mul, norm_pow, norm_prime_padicComplex₁₅, inv_pow]
  have h3 := inv_le_norm_sub_roots_prime hu (hψ (Nat.lt_succ_self N)).ne
  rw [h2] at h1
  have h4 : ((l : ℝ) ^ 3)⁻¹ ≤ ((l : ℝ) ^ 2)⁻¹ * ‖u (ψ N) - u (ψ (N + 1))‖ := by
    calc ((l : ℝ) ^ 3)⁻¹ = ((l : ℝ) ^ 2)⁻¹ * (l : ℝ)⁻¹ := by rw [← mul_inv, ← pow_succ]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  exact absurd h1 (not_lt.2 h4)
end
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cover_logarithm_takes_small_values : SecondAuxCondition₂ := by
  intro l _ Ω κ _ _ b a ε k Λ hfd
  have hl : (1 : ℝ) < l := one_lt_prime_cast
  let φ : Λ.E.toSv.Z →ₗ[ℚ_[l]] ℂ_[l] :=
    { toFun := fun z => Λ.P.θ (Λ.E.V.lg (0, 0) z)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by
        rw [((Λ.E.V.pe (0, 0)).1 x).2.1 c, map_mul, (Λ.P.cs _).1, RingHom.id_apply, Algebra.smul_def]; rfl }
  obtain ⟨w, hw, hn⟩ := exists_norm_le_notMem_finiteDimensional (LinearMap.range φ)
  apply hn
  have hw1 : ‖w‖ ≤ 1 := hw.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hl.le))
  obtain ⟨z0, hz0⟩ : ∃ z0 : Λ.E.K, z0 = ScaledDiscMonomial Λ.E.C.toLr (fun _ => 1) fun _ => w := ⟨_, rfl⟩
  have hco : ∀ j n, Λ.E.C.co z0 j n = if n = -1 then w else 0 := fun j n => by rw [hz0, coeff_scaledDiscMonomial _ _ _ fun _ => hw1]
  have hnz : ‖z0‖ ≤ ‖w‖ := (Λ.E.C.nr z0 _ (norm_nonneg w)).2 fun j n => by
    rw [hco]; split_ifs
    exacts [le_rfl, by simp]
  have hΓ : Λ.E.D.Γ = {(0, 0)} := Λ.E.ok.2.2.2.2.2.1.1
  have hh : Λ.E.C.h z0 = z0 := ((Λ.E.C.ft z0).2.2.2).2 ⟨fun j i hi => by rw [hco, if_neg (by omega)], fun p hp => by
    show Λ.E.C.co z0 p.1 (-((p.2 : ℤ) + 1)) = 0
    rw [hco, if_neg]
    intro e
    apply hp
    rw [hΓ, Finset.mem_singleton]
    exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (by
      have : (p.2 : ℤ) = 0 := by omega
      exact_mod_cast this)⟩
  have hl0 : (l : ℂ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hQl : Λ.E.C.toCe.IsScaledPrimeInvertible l := ⟨Fact.out, ⟨Λ.E.C.c (l : ℂ_[l])⁻¹, ((hL3 0 _ _ _ Λ.E.D Λ.E.C).2.1 _ 0).1, ((hL3 0 _ _ _ Λ.E.D Λ.E.C).2.1 _ 0).2.1, by
    rw [← map_natCast Λ.E.C.c, ← map_mul, mul_inv_cancel₀ hl0, map_one]⟩, fun x => by rw [norm_prime_mul_cover Λ.E.toSv x, div_eq_inv_mul]⟩
  obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := (hN3 l Λ.E.K Λ.E.C.toCe hQl).2.1 z0 (hnz.trans hw)
  have hU1 : U1 u := lt_of_le_of_lt (hu1.trans (hnz.trans hw)) (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hl two_ne_zero))
  obtain ⟨z, hz⟩ := exists_system_level_zero_eq Λ.E (g := Λ.E.C.toCe.cl u) (AddSubgroup.subset_closure ⟨u, ⟨hU1, hU1.le⟩, rfl⟩)
  refine ⟨z, ?_⟩
  show Λ.P.θ (Λ.E.V.lg (0, 0) z) = w
  rw [((Λ.E.V.pe (0, 0)).2 z).2.1, show Λ.E.C.toCe.at z 0 = _ from hz, Λ.E.V.md.2.2.1 u hU1, hu2, hh]
  show Λ.E.C.co z0 0 (-(((0 : ℕ) : ℤ) + 1)) = w
  rw [hco, if_pos (by norm_num)]
end ProPGrothendieck.ProPGrothendieckLemmas

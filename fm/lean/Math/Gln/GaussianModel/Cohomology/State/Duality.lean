import Gln.GaussianModel.Cohomology.State.SingleFactor
import Gln.GaussianModel.Cohomology.State.LongWindow
import Gln.GaussianModel.Cohomology.State.Restriction.Main
import Gln.GaussianModel.Cohomology.GenericBundles.Main
import Gln.GaussianModel.Cohomology.Lifting.Sections.ConstantFamily
import Gln.GaussianModel.Cohomology.Complexes.Limit.Main
import Mathlib.Analysis.Normed.Module.HahnBanach

namespace GaussianCohomology.State
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace Window
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
variable {k B : Type} [Field k] (X : Variety k) [X.Projective] [X.IsSmooth] [Ring B] [Algebra k B] [Module.Finite k B]

theorem exists_spectators {R : Type} [OpField R] [Algebra k R] (M : Wild k R) : ∃ (M' : Wild k R) (P : Pairing k R M M'),
    ∀ (x : ClassSpace X R) (y : ClassSpace X M), chi (cap M'.pair (.id X) x (ClassSpace.map P.right y)) = chi (cap M.pair (.id X) x y) := by
  let s := Pairing.sites k R
  let Q : Pairing k R (R ⊗[k] M) M.Joint := ⟨M.pair.left.comp s.left, (M.pair.comap s.right (.id k M)).both, fun x t => t.inductionOn
    (fun a c => ((s.commute x a).map M.pair.left).mul_right (M.pair.commute _ c)) fun _ _ a b => by rw [map_add]; exact a.add_right b⟩
  obtain ⟨M', φ, ψ, e₁, e₂⟩ := Q.exists_wild
  refine ⟨M', ⟨ψ.comp includeLeft, ψ.comp includeRight, fun a c => (by simp [Commute, SemiconjBy] : Commute (a ⊗ₜ[k] 1) (1 ⊗ₜ c)).map ψ⟩, fun x y => ?_⟩
  have : M'.pair.comap (.id k R) (ψ.comp includeRight) = (M.pair.comap s.left (.id k M)).map φ := by
    ext a; exacts [(e₁ a).symm, (e₂ _).symm.trans (by simp [Q])]
  conv_lhs => rw [← ClassSpace.map_id x, cap_map, this, ← map_cap, chi_map, ← cap_map, map_sites_left, ClassSpace.map_id]

theorem exists_functional (W : Window X B) : ∃ δ > (0 : ℝ), ∀ (R : Type) [OpField R] [Algebra k R] (μ : ClassSpace X R →L[ℝ] ℝ), ‖μ‖ ≤ 1 →
    ∃ (Λ N : NeumannAlg k) (P : Pairing k Λ R N) (T : _) (w : ClassSpace X Λ), W.Trial T w ∧ ∀ x, chi (cap P (.id X) w x) = δ * μ x := by
  obtain ⟨C, -, H⟩ := Lift.exists_wild_class X
  obtain ⟨ε, p, trial⟩ := W.exists_wild_trial
  obtain ⟨δ, dp, lt⟩ := exists_pos_mul_lt p C
  refine ⟨δ, dp, fun R _ _ μ b => ?_⟩
  obtain ⟨M, y, l, e⟩ := H R μ b
  obtain ⟨M₁, P, e₁⟩ := exists_spectators X M
  obtain ⟨M₂, Q, e₂⟩ := exists_spectators X M₁
  obtain ⟨T, hT⟩ := trial R M₁ M₂ Q (δ • ClassSpace.map P.right y)
    (by rw [norm_smul, Real.norm_of_nonneg dp.le]; nlinarith [norm_map_le P.right y])
  exact ⟨_, _, M₂.pair.symm, T, _, hT, fun x => by rw [← cap_comm, e₂, map_smul, map_smul, e₁, ← e, smul_eq_mul]⟩

theorem exists_dual_of_saturated : ∃ C : ℝ, ∀ (R : Type) [OpField R] [Algebra k R] [IsHard (lin R)] [Saturated R] (x : ClassSpace X R), x ≠ 0 →
    ∃ y : ClassSpace X R, ‖y‖ ≤ C ∧ ‖x‖ ≤ chi (x * y) := by
  obtain ⟨r, n, _, S, v, e, long, np⟩ := exists_long X
  obtain ⟨L, lt, H⟩ := exists_restricted v e long np
  have : NeZero L := ⟨by omega⟩
  obtain ⟨F, tester⟩ := Angles.exists_tester r L
  obtain ⟨C, H⟩ := H F
  obtain ⟨ε, ep, trial⟩ := long.window.exists_trial
  obtain ⟨δ, dp, wild⟩ := exists_functional X long.window
  obtain ⟨M, Mp, mul⟩ := exists_norm_mul_le X
  obtain ⟨A, Ap, size⟩ := long.window.exists_norm_cl_le
  refine ⟨2 * A * M / δ * C, fun R _ _ _ _ x nz => ?_⟩
  obtain ⟨K, c, cp, eK⟩ := tester k R
  obtain ⟨D, (bound : ‖D.t‖ * _ ≤ C)⟩ := H R K c cp eK
  obtain ⟨a, ap, l⟩ := exists_pos_mul_lt ep ‖x‖
  obtain ⟨G, hG⟩ := trial R (a • x) (by rw [norm_smul, Real.norm_of_nonneg ap.le]; linarith)
  obtain ⟨μ, b, eμ⟩ := exists_dual_vector'' ℝ (x * D.κ.1)
  obtain ⟨Λ, N, P, T, w, hT, ew⟩ := wild R (-μ) (by rwa [norm_neg])
  obtain ⟨ρ, u, reg, t, ⟨tp, tl⟩, le⟩ := D.exists_better lt np P hT hG
  refine ⟨(M * ‖(D.κ⁻¹).1‖ / δ) • ((2⁻¹ : ℝ) • long.window.cl D.right D.t - t • long.window.cl ρ u), ?_, ?_⟩
  · have : ‖(2⁻¹ : ℝ) • long.window.cl D.right D.t - t • long.window.cl ρ u‖ ≤ 2 * A * ‖D.t‖ := by
      refine (norm_sub_le ..).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg tp, Real.norm_of_nonneg (by simp)]
      linarith [size R D.right D.t (regular_prod.1 D.regular₂).2, mul_nonneg Ap (norm_nonneg D.t),
        mul_le_mul tl ((size R ρ u reg).trans (mul_le_of_le_one_right Ap (rank_le_one u))) (norm_nonneg _) (norm_nonneg _)]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ M * ‖(D.κ⁻¹).1‖ / δ * (2 * A * ‖D.t‖) := by gcongr
      _ = 2 * A * M / δ * (‖D.t‖ * ‖(D.κ⁻¹).1‖) := by ring
      _ ≤ _ := by gcongr
  · simp only [ew, smul_mul_assoc, map_smul, smul_eq_mul, neg_apply, eμ, RCLike.ofReal_real_eq_id, id] at le
    simp only [mul_smul_comm, mul_sub x, map_smul, map_sub, smul_eq_mul]
    calc _ ≤ M * ‖x * D.κ.1‖ * ‖(D.κ⁻¹).1‖ := by simpa only [Units.mul_inv_cancel_right] using mul R (x * D.κ.1) (D.κ⁻¹).1
      _ = M * ‖(D.κ⁻¹).1‖ / δ * (δ * ‖x * D.κ.1‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left (by linarith) ap) (by positivity)

end GaussianCohomology.State

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety GaussianFoundations.Laurent Filter

theorem exists_dual {k : Type} [Field k] (X : Variety k) [X.Projective] [X.IsSmooth] :
    ∃ C > (0 : ℝ), ∀ (R : Type) [OpField R] [Algebra k R] [IsHard (lin R)] (x : ClassSpace X R), ∃ y : ClassSpace X R, ‖y‖ ≤ C ∧ ‖x‖ ≤ chi (x * y) := by
  obtain ⟨C, H⟩ := State.exists_dual_of_saturated X
  obtain ⟨A, Ap, down⟩ := exists_norm_le_lim X
  obtain ⟨B, Bp, family⟩ := exists_family X
  refine ⟨max (2 * (A + 1) * (B * C)) 1, by simp, fun R _ _ _ x => ?_⟩
  have lim := Lim.const (U := hyperfilter ℕ) (π := ultraMk k R (hyperfilter ℕ)) (fun _ => .id k R) (toSat k R).alg (fun _ => rfl) x
  simp only [ClassSpace.map_id] at lim
  generalize map (toSat k R).alg x = z at lim
  have le : ‖x‖ ≤ A * ‖z‖ := le_of_forall_gt_imp_ge_of_dense fun c l => (down lim c l).exists.choose_spec
  obtain rfl | nz := eq_or_ne z 0
  · exact ⟨0, by simp, by simpa using le⟩
  obtain ⟨y, b, l⟩ := H (Sat R) z nz
  obtain ⟨u, lu, bu⟩ := family (hyperfilter ℕ) (ultraMk k R (hyperfilter ℕ)) y
  have pos := norm_pos_iff.2 nz
  obtain ⟨i, big⟩ := ((lim.mul lu).chi.eventually_const_le ((half_lt_self pos).trans_le l)).exists
  refine ⟨(2 * (A + 1)) • u i, le_max_of_le_left ?_, by rw [mul_smul_comm, map_smul, smul_eq_mul]; nlinarith⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr; exact (bu i).trans (by gcongr)

end GaussianCohomology.ClassSpace

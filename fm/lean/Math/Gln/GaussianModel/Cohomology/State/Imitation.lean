import Gln.GaussianModel.Cohomology.State.Marginal
import Gln.GaussianModel.Cohomology.State.LongWindow
import Gln.GaussianModel.Cohomology.State.Restriction.Main
import Gln.GaussianModel.Cohomology.GenericBundles.Main

namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent Window ClassSpace State
variable {k : Type} [Field k] (X : Variety k) [X.Projective] [X.IsSmooth]

theorem State.exists_imitable : ∃ (r n : ℕ) (S : X.System (Fin (r + 1))) (long : Long S n), 0 < n ∧
    ∀ (R : Type) [OpField R] [Algebra k R] [IsHard (lin R)] [Saturated R] [Nontrivial (ClassSpace X R)], ∃ (o o' : ClassSpace X R), ∃ η > (0 : ℝ), ∃ t > (0 : ℝ),
      ∀ (E : Type) [OpField E] [Algebra k E] (φ : R →ₒ[k] E) (w : ClassSpace X E), ‖w‖ ≤ η → ∃ μ v, long.window.Regular μ v ∧ Imitable long.window φ μ v ∧ 0 < ‖v‖ ∧
        long.window.cl μ v = t • (map φ.alg o + w) ∧ ‖v‖ = t * (1 + chi (w * map φ.alg o')) := by
  obtain ⟨r, n, _, S, v, e, long, np⟩ := exists_long X
  refine ⟨r, n, S, long, np, fun R _ _ _ _ _ => ?_⟩
  obtain ⟨L, lt, H⟩ := exists_restricted v e long np
  have : NeZero L := ⟨by omega⟩
  obtain ⟨K⟩ := Angles.nonempty_genericBundleRepresentationTester k R r L
  obtain ⟨D, -⟩ := (H K.hilbert).choose_spec R K 1 one_pos (one_smul ..).symm
  obtain ⟨t, tp, et⟩ : ∃ t > (0 : ℝ), ‖D.t‖ / 2 = t := ⟨_, half_pos <| norm_pos_iff.2 fun z => D.κ.ne_zero <| by
    obtain ⟨C, -, l⟩ := (long.window.prod long.window).exists_norm_cl_le
    have := norm_le_zero_iff.1 ((l _ _ D.t D.regular₂).trans (by simp [z]))
    simpa only [D.cl₂, push_push, Map.snd_pair, push_id, map_zero] using congr(push (X.snd X) $this), rfl⟩
  obtain ⟨ε, ep, trial⟩ := long.window.exists_trial
  obtain ⟨C, Cp, mul⟩ := exists_norm_mul_le X
  have small (x : ClassSpace X R) {δ : ℝ} (p : 0 < δ) : ∃ η > (0 : ℝ), ∀ (E : Type) [OpField E] [Algebra k E] (φ : R →ₒ[k] E) (w : ClassSpace X E), ‖w‖ ≤ η → ‖w * map φ.alg x‖ < δ := by
    obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (C * ‖x‖)
    exact ⟨η, q, fun E _ _ φ w b => ((mul ..).trans (by rw [mul_right_comm]; gcongr; exact norm_map_le ..)).trans_lt l⟩
  obtain ⟨η, p, h⟩ := small (t • (D.κ⁻¹).1) ep
  obtain ⟨η', p', h'⟩ := small ((D.κ⁻¹).1 * long.window.cl D.left D.t) one_pos
  refine ⟨t⁻¹ • (2⁻¹ : ℝ) • long.window.cl D.right D.t, (D.κ⁻¹).1 * long.window.cl D.left D.t, _, lt_min p p', t, tp, fun E _ _ φ w b => ?_⟩
  obtain ⟨T, hT⟩ := trial E _ (h E φ w (b.trans (min_le_left ..))).le
  obtain ⟨μ, v, reg, cl, dim, im⟩ := D.exists_imitable lt φ np hT
  replace dim : ‖v‖ = t * (1 + chi (w * map φ.alg ((D.κ⁻¹).1 * long.window.cl D.left D.t))) := by
    rw [dim, et, map_smul, mul_smul_comm, smul_mul_assoc, map_smul, ClassSpace.map_mul, mul_assoc, smul_eq_mul, mul_one_add]
  have pos : 0 < ‖v‖ := dim ▸ mul_pos tp (by linarith [(abs_lt.1 ((abs_chi_le _).trans_lt (h' E φ w (b.trans (min_le_right ..))))).1])
  refine ⟨μ, v, reg, im pos, pos, ?_, dim⟩
  rw [cl, mul_assoc, ← ClassSpace.map_mul, smul_mul_assoc, Units.inv_mul]
  simp only [map_smul, ClassSpace.map_one, mul_smul_one, smul_add, smul_inv_smul₀ tp.ne']

theorem exists_spins : ∃ (r n : ℕ) (S : X.System (Fin (r + 1))) (long : Long S n), 0 < n ∧
    ∀ (R : Type) [OpField R] [Algebra k R] [IsHard (lin R)] [Saturated R] [Nontrivial (ClassSpace X R)], ∃ (o o' : ClassSpace X R), ∃ η > (0 : ℝ),
      ∀ (E : Type) [OpField E] [Algebra k E] (φ : R →ₒ[k] E) (w : ClassSpace X E), ‖w‖ ≤ η → chi (w * map φ.alg o') = 0 →
        ∀ (m : ℕ) (G : Finset (ClassSpace (X.prod X) R)), ∃ ρ : Fin m → Ray.Alg S n →ₐ[k] R, (∀ i, long.window.Regular (ρ i) 1) ∧
          ∀ i j, i ≠ j → ∃ c : ∀ a b, Commute (ρ i a) (ρ j b), ∀ g ∈ G,
            chi (g * (long.window.prod long.window).cl (Algebra.TensorProduct.lift (ρ i) (ρ j) c) 1) =
              chi (map φ.alg g * box (.sites k E) (map φ.alg o + w) (map φ.alg o + w)) := by
  obtain ⟨r, n, S, long, np, H⟩ := exists_imitable X
  refine ⟨r, n, S, long, np, fun R _ _ _ _ _ => ?_⟩
  obtain ⟨o, o', η, p, t, tp, H⟩ := H R
  refine ⟨o, o', η, p, fun E _ _ φ w b z m G => ?_⟩
  obtain ⟨μ, v, reg, im, pos, cl, dim⟩ := H E φ w b
  choose ι e M using fun x : {x : Fin m × Fin m // x.1 ≠ x.2} => (marginal_slot reg x.1.1).prod (marginal_slot reg x.1.2) (Finset.disjoint_singleton.2 x.2)
  obtain ⟨ρ, r, H⟩ := im.marginals pos M G
  refine ⟨_, r, fun i j n => ⟨fun a b => (commute_slot n a b).map ρ, fun g mem => mul_left_cancel₀ (pow_pos tp 2).ne' ?_⟩⟩
  have := H ⟨(i, j), n⟩ g mem
  rw [dim, z, add_zero, mul_one, Finset.singleton_union, Finset.card_pair n, cl, ContinuousLinearMap.map_smul₂, map_smul, smul_smul, mul_smul_comm, map_smul, ← sq] at this
  refine .trans ?_ this
  congr 4
  exact Algebra.TensorProduct.ext' fun a b => ((congrArg ρ (e ⟨(i, j), n⟩ a b)).trans (map_mul ρ _ _)).symm

end GaussianCohomology

import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.GradedSplitting
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open ArtinAllFields.Ch ArtinAllFields.Zeta

theorem negOnePow_add_div_two (i m : ℤ) : ((i + m) / 2).negOnePow = (i / 2).negOnePow * (m / 2).negOnePow * (m * i).negOnePow := by
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff, Int.even_iff]
  rcases Int.even_or_odd' i with ⟨a, rfl | rfl⟩ <;> rcases Int.even_or_odd' m with ⟨b, rfl | rfl⟩ <;>
  · ring_nf
    generalize a * b = P
    omega

theorem unit_fix {R M L : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L] [DifferentialGrading M] [DifferentialGrading L]
    [IsLocalRing R] [IsArtinianRing R] (hM : IsDifferentialGraded R M) (hL : IsDifferentialGraded R L) {u : M →ₗ[R] M} (hu : IsHom 0 u) {r : R}
    (H : FrameConstruction.Sim R (fun x : M => x) fun x => r • u x) {e : ℤ} {D : M →ₗ[R] L} (hD : IsHom e D) :
    ∃ c : Rˣ, FrameConstruction.Sim R (fun x => r • D x) fun x => c.val • D x := by
  by_cases hr : IsUnit r
  · obtain ⟨c, rfl⟩ := hr
    exact ⟨c, .refl _⟩
  have hp : ∀ k : ℕ, IsHom 0 ⇑(u ^ k) := by
    intro k
    induction k with
    | zero => exact ⟨fun n x hx => by simpa using hx, fun x => rfl⟩
    | succ k ih =>
      refine ⟨fun n x hx => ?_, fun x => ?_⟩
      · rw [pow_succ', Module.End.mul_apply]
        simpa using hu.deg (by simpa using ih.deg hx)
      · rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hu.comm, ih.comm]
  have step : ∀ k : ℕ, FrameConstruction.Sim R (fun x : M => x) fun x => r ^ k • (u ^ k) x := by
    intro k
    induction k with
    | zero => exact FrameConstruction.Sim.of_eq fun x => by simp
    | succ k ih =>
      refine (ih.trans ((H.right (hp k)).smul hM (r ^ k))).congr (fun x => rfl) fun x => ?_
      rw [pow_succ, pow_succ', Module.End.mul_apply, mul_smul]
  have hjac : r ∈ (⊥ : Ideal R).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact (IsLocalRing.mem_maximalIdeal r).2 hr
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  have r0 : r ^ k = 0 := by
    have := Ideal.pow_mem_pow hjac k
    rw [hk] at this
    simpa using this
  have z : FrameConstruction.Sim R (fun x : M => D x) fun _ => (0 : L) :=
    (((step k).left hD).congr (fun x => rfl) fun x => by rw [r0, zero_smul, map_zero])
  have z0r : FrameConstruction.Sim R (fun x : M => r • D x) fun _ => (0 : L) := (z.smul hL r).congr (fun _ => rfl) fun _ => (smul_zero _).symm
  have z01 : FrameConstruction.Sim R (fun x : M => ((1 : Rˣ) : R) • D x) fun _ => (0 : L) :=
    (z.smul hL ((1 : Rˣ) : R)).congr (fun _ => rfl) fun _ => (smul_zero _).symm
  exact ⟨1, z0r.trans z01.symm⟩
end ArtinAllFieldsProofs.StageKoszulMapReduction

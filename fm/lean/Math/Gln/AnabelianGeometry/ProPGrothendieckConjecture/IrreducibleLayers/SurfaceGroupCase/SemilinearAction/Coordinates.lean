import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem tt_rep {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] (u : IsUniversalSurfaceCharacter x χ)
    (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α) (N : Submonoid (Function.End O)) (hN : ∀ k ∈ N, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ y, χ (k y) = χ y)
    {g : MulAut O} (cg : Continuous g) {σ : R →+* R} (cs : Continuous σ) {τ : K →+* K} (e : ∀ a, τ (algebraMap R K a) = algebraMap R K (σ a)) {n : ℕ} {y : O} (sn : ∀ a, σ^[n] a = a)
    (gn : ∀ v, g^[n] v = y * v * y⁻¹) {ev : SurfacePowerSeriesRing p h →+* R} (ce : Continuous ev) {ψ : O →* R} (eψ : ev.toMonoidHom.comp χ = ψ) (f2 : ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w)
    (n0 : ∃ i, ev (X i) ≠ 0) (k : ∀ y, σ (ψ (g y)) = ψ y) : ∃ (ρ : N →* Matrix (Fin (2 * h - 2)) (Fin (2 * h - 2)) K) (A : Matrix _ _ K),
      (∀ (k : N) J t δ, IsSurfaceCohomologyMatrix x χ k.1 J t δ → (ρ k).trace = algebraMap R K (ev t) ∧ (ρ k).det = algebraMap R K (ev δ)) ∧
      (∀ k k' : N, (∀ v, k.1 (g v) = g (k'.1 v)) → (ρ k).map τ * A = A * ρ k') ∧ ∀ v, (ttT τ A)^[n] v = algebraMap R K (ψ y) • v := by
  obtain ⟨π, s, a, t, d⟩ := tt_pi K u f1 ce eψ f2 n0
  have uq : ∀ (τ : K →+* K) M M', (∀ c ∈ ContinuousTwistedCocycles ψ, ttT τ M (π c) = ttT τ M' (π c)) → M = M' := fun τ M M' H => funext fun j => by
    obtain ⟨s, c, m, e⟩ := s (Pi.single j 1)
    have := congrArg (τ s • ·) (H c m)
    simp only [← semilinearMap_smul, ← e] at this
    change M.row j = M'.row j
    simpa [ttT, show τ ∘ Pi.single j 1 = Pi.single j 1 from funext fun j => by simp [Pi.single_apply]] using this
  have fx : ∀ k : N, ∀ y, ψ (k.1 y) = ψ y := fun k y => eψ ▸ congrArg ev ((hN _ k.2).2.2 y)
  have zk : ∀ k : N, ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ k.1 ∈ ContinuousTwistedCocycles ψ := fun k c => tt_ac (σ := .id _) (hN _ k.2).1 (hN _ k.2).2.1 continuous_id (fx k)
  have zg := fun c => tt_ac (c := c) cg (map_mul g) cs k
  choose M hM using fun k : N => a k.1 (.id _) (.id _) (fun _ => rfl) (fx k)
  replace hM : ∀ k : N, ∀ c ∈ ContinuousTwistedCocycles ψ, π (c ∘ k.1) = π c ᵥ* M k := hM
  obtain ⟨A, hA⟩ := a g σ τ e k
  refine ⟨⟨⟨M, uq (.id _) _ _ fun c m => (hM 1 c m).symm.trans (vecMul_one _).symm⟩, fun k k' => uq (.id _) _ _ fun c m => (hM _ c m).symm.trans ?_⟩, A,
    fun k J _ _ j => t _ _ _ _ _ j (fx k) (hM k), fun k k' e => uq τ _ _ fun c m => ?_, fun v => ?_⟩
  · refine (hM k' _ (zk k c m)).trans ?_
    rw [hM k c m, vecMul_vecMul]
    rfl
  · have := hA _ (zk k c m)
    rw [show σ ∘ (c ∘ k.1) ∘ g = (σ ∘ c ∘ g) ∘ k'.1 from funext fun v => congrArg (σ ∘ c) (e v), hM _ _ (zg c m), hA c m, hM _ c m, ttT, ttT, comp_vecMul_eq_vecMul_map, vecMul_vecMul, vecMul_vecMul] at this
    exact this.symm
  · obtain ⟨s, c, m, rfl⟩ := s v
    have i : ∀ j, σ^[j] ∘ c ∘ g^[j] ∈ ContinuousTwistedCocycles ψ ∧ (ttT τ A)^[j] (π c) = π (σ^[j] ∘ c ∘ g^[j]) := fun j => by
      induction j with
      | zero => exact ⟨m, rfl⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih.2, ← hA _ ih.1, Function.iterate_succ' σ, Function.iterate_succ g]
        exact ⟨zg _ ih.1, rfl⟩
    have ts : τ^[n] s = s := by
      obtain ⟨P, S, -, rfl⟩ := IsFractionRing.div_surjective R s
      rw [← RingHom.coe_pow, map_div₀, RingHom.coe_pow, ← (Function.Semiconj.iterate_right (fun a => (e a).symm) n).eq, ← (Function.Semiconj.iterate_right (fun a => (e a).symm) n).eq, sn, sn]
    rw [semilinearMap_iterate_smul, ts, (i n).2, d c _ (ψ y) (-c y) fun v => by simp only [Function.comp_apply, sn, gn, twistedCocycle_conj₂ m], smul_comm]
end ProPGrothendieck.IR

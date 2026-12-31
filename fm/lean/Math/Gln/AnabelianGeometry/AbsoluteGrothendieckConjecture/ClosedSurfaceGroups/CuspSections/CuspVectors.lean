import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.PreimageMarking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rho_eq_unit_mul {R : Type} [CommRing R] {g n : ℕ} (u : Gen g n → Rˣ) (i : Fin g) (s : Gen g n)
    (hs : s = ga i ∨ s = gb i) : ∃ v : Rˣ, rho u s = v * (if s = ga i then 1 - (u (gb i) : R) else (u (ga i) : R) - 1) := by
  have e : rho u s = (List.ofFn (relatorBlocks (heisenbergGenerators u (Pi.single s 1) (0 : Gen g n → R)))).prod.a := by
    rw [← surfaceRelator₄_blk]
    rfl
  obtain ⟨v, hv⟩ := exists_unit_prod_a_eq_mul _ (relatorBlocks (heisenbergGenerators u (Pi.single s 1) (0 : Gen g n → R))) (Fin.castAdd n i) (by
    intro k hk
    induction k using Fin.addCases with
    | left j =>
      have hj : j ≠ i := fun e => hk (by rw [e])
      rw [relatorBlocks, Fin.append_left]
      rcases hs with rfl | rfl <;> simp [heisenbergGenerators, TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def, hj]
    | right c =>
      rw [relatorBlocks, Fin.append_right]
      rcases hs with rfl | rfl <;> simp [heisenbergGenerators])
  refine ⟨v, ?_⟩
  rw [e, hv, relatorBlocks, Fin.append_left]
  rcases hs with rfl | rfl
  · simp [heisenbergGenerators, TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def, sub_eq_add_neg, mul_comm, mul_left_comm]
  · simp [heisenbergGenerators, TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def, sub_eq_add_neg, mul_comm, mul_left_comm]

variable {X : Ctx p} (M : Mod X)

theorem cuspSection_key {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V} (hM : MarkSys p α β y)
    (hy : ∀ f, (y f : X.F) ∈ Rad X.x) {S : Type} [CommRing S] (θ : padicIntMvPowerSeries p M.h →+* S) (a : M.B)
    (ha : θ (th p a) ≠ 1) : ∃ ρ0 : padicIntMvPowerSeries p M.h, θ ρ0 ≠ 0 ∧ ∃ Ψ : Fin n → Fin M.R → padicIntMvPowerSeries p M.h,
      ∀ f f', ∑ r, Ψ f r * M.D (y f') r = if f = f' then ρ0 else 0 := by
  obtain ⟨ψ, hψ, -, -, -, N, e, Φ, hN, hΦ⟩ :=
    Up.W71.Du.exists_foxMatrix_generators_splitting (cuspGroupConditionsImply_holds p) openSubgroupFormulation_holds₃ (coefficientProperties_holds p) M α β y hM
  set s : Gen g n → M.V := Sum.elim α (Sum.elim β y) with hs
  have h1 : ∃ t, θ (th p (M.ab (s t))) ≠ 1 := by
    by_contra h
    push Not at h
    have h2 : ∀ r, θ (Up.W71.Du.basisBoundaryValue M r) = 0 := by
      intro r
      have h3 : Up.W71.Du.basisBoundaryValue M r = ∑ t, N r t * (th p (M.ab (s t)) - 1) := by
        have h0 := fun t => (Up.W71.Du.sum_foxDerivative_mul_basisBoundaryValue M (s t)).symm
        simp only [h0, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, hN, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [h3]
      simp [h]
    obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    have h4 := congrArg θ (Up.W71.Du.sum_foxDerivative_mul_basisBoundaryValue M ⟨v, hv⟩)
    simp only [map_sum, map_mul, h2, mul_zero, Finset.sum_const_zero, map_sub, map_one] at h4
    exact ha (sub_eq_zero.1 h4.symm)
  have h5 : ∃ t0, (∀ f, t0 ≠ gx f) ∧ θ (rho (ψ ∘ s) t0) ≠ 0 := by
    obtain ⟨t, ht⟩ := h1
    rcases t with i | i | f
    · obtain ⟨v, hv⟩ := rho_eq_unit_mul (ψ ∘ s) i (gb i) (Or.inr rfl)
      refine ⟨gb i, fun f => by simp, ?_⟩
      rw [hv, map_mul, Ne, (v.isUnit.map θ).mul_right_eq_zero, if_neg (by simp), map_sub, map_one, sub_eq_zero]
      exact fun h => ht (by rw [← hψ]; exact h)
    · obtain ⟨v, hv⟩ := rho_eq_unit_mul (ψ ∘ s) i (ga i) (Or.inl rfl)
      refine ⟨ga i, fun f => by simp, ?_⟩
      rw [hv, map_mul, Ne, (v.isUnit.map θ).mul_right_eq_zero, if_pos rfl, map_sub, map_one, sub_eq_zero]
      exact fun h => ht (by rw [← hψ]; exact h.symm)
    · exact absurd (by rw [show M.ab (s (Sum.inr (Sum.inr f))) = 0 from M.cap.2 _ (hy f), binomialMonomial_zero, map_one]) ht
  obtain ⟨t0, ht0, hne⟩ := h5
  refine ⟨_, hne, fun f r => rho (ψ ∘ s) t0 * Φ (gx f) r - rho (ψ ∘ s) (gx f) * Φ t0 r, fun f f' => ?_⟩
  have e1 := hΦ (gx f) (gx f')
  have e2 := hΦ t0 (gx f')
  rw [if_neg (ht0 f')] at e2
  have e3 : (if (gx f : Gen g n) = gx f' then (1 : padicIntMvPowerSeries p M.h) else 0) = if f = f' then 1 else 0 := by simp
  rw [e3] at e1
  have e4 : ((s (gx f') : M.V) : X.F) = y f' := rfl
  rw [e4] at e1 e2
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← mul_one (rho (ψ ∘ s) t0), ← mul_zero (rho (ψ ∘ s) t0), ← mul_ite, mul_one, e1]
  linear_combination (rho (ψ ∘ s) (gx f)) * e2

theorem cusp_vectors_linearIndependent {S : Type} [CommRing S] [IsDomain S] {A : Type} [CommRing A] (θ : A →+* S) {n R : ℕ}
    {w : Fin n → Fin R → A} {ρ0 : A} (h0 : θ ρ0 ≠ 0) {Ψ : Fin n → Fin R → A}
    (hΨ : ∀ f f', ∑ r, Ψ f r * w f' r = if f = f' then ρ0 else 0) :
    (∀ (c : Fin n → S) f, ∑ r, θ (Ψ f r) * (∑ f', c f' • fun r => θ (w f' r)) r = θ ρ0 * c f) ∧
    LinearIndependent S fun f r => θ (w f r) := by
  have h1 : ∀ (c : Fin n → S) f, ∑ r, θ (Ψ f r) * (∑ f', c f' • fun r => θ (w f' r)) r = θ ρ0 * c f := by
    intro c f
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ f', ∑ r, θ (Ψ f r) * (c f' * θ (w f' r)) = c f' * θ (if f = f' then ρ0 else 0) := by
      intro f'
      rw [← hΨ, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [map_mul]; ring
    simp [this, apply_ite θ, mul_comm]
  refine ⟨h1, Fintype.linearIndependent_iff.2 fun c hc f => ?_⟩
  have := h1 c f
  rw [hc] at this
  simpa [h0] using this.symm

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections

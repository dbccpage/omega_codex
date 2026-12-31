import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.IwasawaCuspVectorsKey
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.PreimageMarking
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.DerivativeMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (rho_eq_unit_mul finrank_HC_add_one_of_markSys card_cusps_eq_index_mul_atEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X)

theorem eucl_uni_atEveryPrime {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V} (hM : MarkSys p α β y)
    (hy : ∀ f, (y f : X.F) ∈ Rad X.x) (v : M.V) :
    th p (M.ab v) - 1 ∈ eucl_I fun f => M.D (y f) := by
  obtain ⟨ψ, hψ, -, -, -, N, e, Φ, hN, hΦ⟩ :=
    eucl_split_all_atEveryPrime (cuspGroupConditionsImply_holds p) openSubgroupFormulation_holds₃ (coefficientProperties_holds p) M α β y hM
  set s : Gen g n → M.V := Sum.elim α (Sum.elim β y) with hs
  have h5 : ∀ t0, (∀ f, t0 ≠ gx f) → rho (ψ ∘ s) t0 ∈ eucl_I fun f => M.D (y f) := by
    intro t0 ht0
    refine ⟨fun f r => rho (ψ ∘ s) t0 * Φ (gx f) r - rho (ψ ∘ s) (gx f) * Φ t0 r, fun f f' => ?_⟩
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
  have h1 : ∀ t, th p (M.ab (s t)) - 1 ∈ eucl_I fun f => M.D (y f) := by
    rintro (i | i | f)
    · obtain ⟨u, hu⟩ := rho_eq_unit_mul (ψ ∘ s) i (gb i) (Or.inr rfl)
      have h := h5 (gb i) fun f => by simp
      rw [hu, Ideal.unit_mul_mem_iff_mem _ u.isUnit, if_neg (by simp)] at h
      rw [← hψ]
      exact h
    · obtain ⟨u, hu⟩ := rho_eq_unit_mul (ψ ∘ s) i (ga i) (Or.inl rfl)
      have h := h5 (ga i) fun f => by simp
      rw [hu, Ideal.unit_mul_mem_iff_mem _ u.isUnit, if_pos rfl, ← Ideal.neg_mem_iff, neg_sub] at h
      rw [← hψ]
      exact h
    · rw [show M.ab (s (Sum.inr (Sum.inr f))) = 0 from M.cap.2 _ (hy f), binomialMonomial_zero, sub_self]
      exact Ideal.zero_mem _
  have h2 : ∀ r, eucl_φ_atEveryPrime M r ∈ eucl_I fun f => M.D (y f) := by
    intro r
    have h3 : eucl_φ_atEveryPrime M r = ∑ t, N r t * (th p (M.ab (s t)) - 1) := by
      have h0 := fun t => (eucl_fund_atEveryPrime M (s t)).symm
      simp only [h0, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hN, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h3]
    exact Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (h1 t)
  rw [← eucl_fund_atEveryPrime M v]
  exact Ideal.sum_mem _ fun r _ => Ideal.mul_mem_left _ _ (h2 r)

theorem eucl_key_atEveryPrime {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V} (hM : MarkSys p α β y)
    (hy : ∀ f, (y f : X.F) ∈ Rad X.x) {S : Type} [CommRing S] (θ : padicIntMvPowerSeries p M.h →+* S) (a : M.B)
    (ha : θ (th p a) ≠ 1) : ∃ ρ0 : padicIntMvPowerSeries p M.h, θ ρ0 ≠ 0 ∧ ∃ Ψ : Fin n → Fin M.R → padicIntMvPowerSeries p M.h,
      ∀ f f', ∑ r, Ψ f r * M.D (y f') r = if f = f' then ρ0 else 0 := by
  have h := eucl_uni_atEveryPrime M hM hy
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
  obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
  exact ⟨_, by rwa [map_sub, map_one, sub_ne_zero], h ⟨v, hv⟩⟩

theorem eucl_top_rank_atEveryPrime (X : CtxAtEveryPrime p) : Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup X.F)) + 1 = 2 * X.g + X.n := by
  have hm := X.hyp.2.1
  revert hm
  generalize X.x = x
  revert x
  generalize X.n = m
  intro x hm
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hm.1; omega⟩
  rw [RankFormulas.finrank_hc_eq_of_freeSys p ⊤ isOpen_univ _ (WeightOneMultiplicity₂.iso0_free p hm)]
  omega

theorem eucl_num_atEveryPrime {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V} (hM : MarkSys p α β y)
    (hC : CuspsOf X.x M.V y) : 2 * g = M.V.index * (2 * X.g - 2) + 2 ∧ M.R + 1 = 2 * g + n ∧
      n = M.V.index * X.n ∧ 2 ≤ g := by
  have hVo := M.ex.1
  have hP : ProP p X.F := X.hyp.1.2.2.1
  have h1 := card_cusps_eq_index_mul_atEveryPrime X.hyp.1.1 hP X.hyp.2.1 hVo M.cap.1 hM hC
  have h2 := finrank_HC_add_one_of_markSys hVo hM
  have h3 := RankFormulas.finrank_hc_eq_of_freeSys p _ hVo _ M.ex.2.1
  have h4 := riemannHurwitzFree_holds p _ hP X.hyp.1.2.2.2.1 _ hVo
  have h5 := eucl_top_rank_atEveryPrime X
  have h6 : M.V.index ≠ 0 := by
    have : Finite (X.F ⧸ M.V) := M.V.quotient_finite_of_isOpen hVo
    exact Subgroup.index_ne_zero_of_finite
  have h7 : 2 ≤ X.g := X.hyp.1.2.2.2.2.2
  obtain ⟨k, hk⟩ : ∃ k, X.g = k + 2 := ⟨X.g - 2, by omega⟩
  have h8 : 2 * X.g - 2 = 2 * k + 2 := by omega
  have h9 : Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup X.F)) = (2 * k + 2) + 1 + X.n := by omega
  rw [h9, mul_add, mul_add, mul_one, ← h1] at h4
  have h10 : 2 * k + 2 ≤ M.V.index * (2 * k + 2) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h6)
  rw [h8]
  omega

theorem eucl_Mark_atEveryPrime : Mark_Cut_atEveryPrime p := by
  intro X M
  obtain ⟨g, m, α, β, y, h1, h2, -⟩ := Top.open_subgroup_type_with_cusps p _ _ _ _ _ _ X.hyp.1.2.2.1 X.hyp.2.1 _ M.ex.1
    ⟨0, X.hyp.2.1.1⟩
  exact ⟨g, m + 1, α, β, y, h1, h2⟩

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃

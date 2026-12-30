import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.CosetFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.FiniteLevelCrossed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.GroupRingProducts

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem finite_family_equivariant_homs (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (Φ : Type) [Group Φ] [TopologicalSpace Φ]
    [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ]
    (g : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → G) (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (pr : Φ →* G) (N U : Subgroup G) (c n : ℕ)
    (hC : Cvr p s x pr) (hN : N.Normal) (hNc : IsClosed (N : Set G)) (hU : IsOpen (U : Set G)) (hNU : N ≤ U)
    (hB : BB p N c) (ι : Type) [Finite ι] (W : ι → Subgroup Φ)
    (hW : ∀ a : ι, (W a).Normal ∧ IsOpen (W a : Set Φ) ∧ U.comap pr ≤ W a) (F : ι → Φ → ℤ_[p])
    (γ : ∀ a : ι, Φ → lm_M p (W a) n) (hl : ∀ a : ι, IsLocallyConstant fun r : N.comap pr => γ a r)
    (ha : ∀ a : ι, ∀ r ∈ N.comap pr, ∀ r' ∈ N.comap pr, γ a (r * r') = γ a r + γ a r')
    (he : ∀ (a : ι) (y : Φ), ∀ r ∈ N.comap pr, γ a (y * r * y⁻¹) = y • γ a r)
    (hx : ∀ (a : ι) (q : Φ), γ a (ProPSurfaceGroupDuality.surfaceRelator₄ x) (q : Φ ⧸ W a) = PadicInt.toZModPow n (F a q)) :
    ∃ L : Φ → (Φ → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], ∀ a : ι, ∃ T : Φ → lm_M p (W a) n, IsLocallyConstant T ∧
      (∀ y z : Φ, T (y * z) = T y + y • T z) ∧ ∀ r ∈ N.comap pr, ∀ q : Φ,
        (p ^ c • γ a r - T r) (q : Φ ⧸ W a) = PadicInt.toZModPow n (L r fun t : Φ => F a (t⁻¹ * q)) := by
  have : ∀ a : ι, Finite (lm_M p (W a) n) := fun a =>
    have : Finite (Φ ⧸ W a) := Subgroup.quotient_finite_of_isOpen _ (hW a).2.1
    lm_M_fin p _ n
  obtain ⟨T, t1, t2, t3⟩ := finiteLevelCrossed_holds p G Φ g s x pr N U c (∀ a : ι, lm_M p (W a) n) (fun r a => γ a r) hC hN hNc hU
    hNU hB ⟨n, fun m => funext fun a => lm_M_kill p _ n (m a)⟩
    (fun v hv m => funext fun a => have := (hW a).1; lm_M_triv p _ n v ((hW a).2.2 hv) (m a))
    ((IsLocallyConstant.iff_eventually_eq _).2 fun r => by
      filter_upwards [Filter.eventually_all.2 fun a => (IsLocallyConstant.iff_eventually_eq _).1 (hl a) r] with r' h
      exact funext h)
    (fun r hr r' hr' => funext fun a => ha a r hr r' hr') (fun y r hr => funext fun a => he a y r hr)
  have key : ∀ m ∈ AddSubgroup.closure (Set.range fun y : Φ =>
      y • (fun a => γ a (ProPSurfaceGroupDuality.surfaceRelator₄ x) : ∀ a : ι, lm_M p (W a) n)),
      ∃ l : (Φ → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], ∀ (a : ι) (q : Φ),
        m a (q : Φ ⧸ W a) = PadicInt.toZModPow n (l fun t : Φ => F a (t⁻¹ * q)) := by
    intro m hm
    induction hm using AddSubgroup.closure_induction with
    | mem m h =>
      obtain ⟨y, rfl⟩ := h
      exact ⟨LinearMap.proj y, fun a q => hx a (y⁻¹ * q)⟩
    | zero => exact ⟨0, fun a q => by rw [LinearMap.zero_apply, map_zero]; rfl⟩
    | add m m' _ _ h h' =>
      obtain ⟨l, h⟩ := h
      obtain ⟨l', h'⟩ := h'
      exact ⟨l + l', fun a q => by rw [LinearMap.add_apply, map_add, ← h, ← h']; rfl⟩
    | neg m _ h =>
      obtain ⟨l, h⟩ := h
      exact ⟨-l, fun a q => by rw [LinearMap.neg_apply, map_neg, ← h]; rfl⟩
  have : ∀ r : Φ, ∃ l : (Φ → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], r ∈ N.comap pr → ∀ (a : ι) (q : Φ),
      (p ^ c • γ a r - T r a) (q : Φ ⧸ W a) = PadicInt.toZModPow n (l fun t : Φ => F a (t⁻¹ * q)) := fun r => by
    by_cases hr : r ∈ N.comap pr
    · obtain ⟨l, h⟩ := key _ (t3 r hr)
      exact ⟨l, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose L hL using this
  exact ⟨L, fun a => ⟨fun y => T y a, t1.comp fun m => m a, fun y z => congrFun (t2 y z) a,
    fun r hr q => hL r hr a q⟩⟩

section
variable {Φ : Type} [Group Φ]

theorem lm_sum_inv (W : Subgroup Φ) [Fintype (Φ ⧸ W)] (F : Φ → ℤ_[p]) (hF : ∀ q : Φ, ∀ v ∈ W, F (q * v) = F q)
    (s : Φ) : ∑ t : Φ ⧸ W, F (s * t.out) = ∑ t : Φ ⧸ W, F t.out := by
  rw [← Equiv.sum_comp (MulAction.toPerm s) fun t : Φ ⧸ W => F t.out]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, lm_out_mul p F hF, smul_eq_mul]

theorem lm_eps (W : Subgroup Φ) [Fintype (Φ ⧸ W)] (n : ℕ) (T : Φ → lm_M p W n)
    (hT : ∀ y z : Φ, T (y * z) = T y + y • T z) {g : ℕ} (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) :
    ∑ t : Φ ⧸ W, T (ProPSurfaceGroupDuality.surfaceRelator₄ x) t = 0 := by
  have h := d2_z (fun y : Φ => ∑ t : Φ ⧸ W, T y t) (fun _ => 0) (fun _ => 0) (by simp) (by simp) (fun a b => by
    rw [mul_zero, add_zero, ← Equiv.sum_comp (MulAction.toPerm a⁻¹) (T b), hT]
    exact Finset.sum_add_distrib) x
  simpa using h
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

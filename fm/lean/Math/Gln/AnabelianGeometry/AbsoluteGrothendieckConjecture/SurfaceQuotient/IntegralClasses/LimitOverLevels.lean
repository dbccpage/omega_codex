import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.FiniteLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.UltrafilterLimit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.FamilyStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Assembly.GroupStatement

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_limit_functionals_degree_relation (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (Φ : Type) [Group Φ] [TopologicalSpace Φ]
    [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ]
    (g : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → G) (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (pr : Φ →* G) (N : Subgroup G) (U : ℕ → Subgroup G) (c : ℕ)
    (hC : Cvr p s x pr) (hT : IsCofinalOpenNormalTower N U) (hB : BB p N c) (j : ℕ) (β : Φ → ℤ_[p])
    (hβ : Inv (N.comap pr) ((U j).comap pr) β) :
    ∃ L : Φ → (Φ → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], functionalsComeFromCrossedHoms p (N.comap pr) (fun i : ℕ => (U i).comap pr) L ∧
      ((p : ℤ_[p]) ^ c - L (ProPSurfaceGroupDuality.surfaceRelator₄ x) fun _ => 1) * cor ⊤ ((U j).comap pr) β (ProPSurfaceGroupDuality.surfaceRelator₄ x) = 0 := by
  classical
  choose! L h1 h2 using lm_lev p G Φ g s x pr N U c hC hT hB j β hβ
  obtain ⟨hP, ⟨e, hF⟩, hc, -⟩ := hC
  refine ⟨fun r => ultrafilterLimitLinearForm p fun n => L n r, fun i y => ?_, PadicInt.ext_of_toZModPow.1 fun k => ?_⟩
  · have := (hT.2.2.2.1 i).1.comap pr
    choose C c1 c2 c3 using fun (n : ℕ) (h : j ≤ n ∧ i ≤ n) => h1 n h.1 i h.2 y
    have hev : ∀ᶠ n in Filter.hyperfilter ℕ, j ≤ n ∧ i ≤ n := (lm_ge j).and (lm_ge i)
    obtain ⟨Cl, l1, l2, l3⟩ := exists_ultrafilter_limit_crossedHom p hP hF ((U i).comap pr) ((hT.2.2.2.1 i).2.1.preimage hc)
      (fun n => if h : j ≤ n ∧ i ≤ n then C n h else fun _ => 0)
      (hev.mono fun n h => by
        simp only [dif_pos h]
        exact ⟨c1 n h, c2 n h⟩)
    refine ⟨Cl, l1, l2, fun r hr q => PadicInt.ext_of_toZModPow.1 fun k => ?_⟩
    obtain ⟨n, ⟨⟨h, hk⟩, g1⟩, g2⟩ := (((hev.and (lm_ge k)).and (l3 k r q)).and (lm_ev p (fun n => L n r fun t : Φ =>
      cosetIndicator₂ p ((U i).comap pr) y (t⁻¹ * q) - cosetIndicator₂ p ((U i).comap pr) 1 (t⁻¹ * q)) k)).exists
    simp only [dif_pos h] at g1
    exact g1.trans ((congrArg ZMod.cast (c3 n h r hr q)).trans ((PadicInt.cast_toZModPow k n hk _).trans g2))
  · obtain ⟨n, ⟨h, hk⟩, g2⟩ := (((lm_ge j).and (lm_ge k)).and
      (lm_ev p (fun n => L n (ProPSurfaceGroupDuality.surfaceRelator₄ x) fun _ => 1) k)).exists
    have g1 := PadicInt.cast_toZModPow k n hk
      (((p : ℤ_[p]) ^ c - L n (ProPSurfaceGroupDuality.surfaceRelator₄ x) fun _ => 1) * cor ⊤ ((U j).comap pr) β (ProPSurfaceGroupDuality.surfaceRelator₄ x))
    rw [h2 n h, ZMod.cast_zero, map_mul, map_sub, g2, ← map_sub, ← map_mul] at g1
    rw [map_zero]
    exact g1.symm

theorem lm_lam_of (hO : lm_Out p) : Lam_Cut p := by
  intro G _ _ _ _ _ _ Φ _ _ _ _ _ _ g s x pr N U c _ _ hC hT hU hB ⟨j, β, hβ, hne⟩
  obtain ⟨L, h1, h2⟩ := exists_limit_functionals_degree_relation p G Φ g s x pr N U c hC hT hB j β hβ
  obtain ⟨o1, o2⟩ := hO Φ _ _ L hC.1 (tower_comap_of_surjective pr hC.2.2.1 hC.2.2.2.1 hT)
    (fun i h => hU i (Subgroup.comap_injective hC.2.2.2.1 h)) h1
  refine ⟨_, o1, o2, fun h0 => hne ?_⟩
  have e : cosetIndicator₂ p ((U 0).comap pr) 1 = fun _ => 1 := by
    funext q
    unfold cosetIndicator₂
    rw [if_pos]
    rw [QuotientGroup.eq, hT.2.2.1]
    exact Subgroup.mem_top _
  have h3 : L (ProPSurfaceGroupDuality.surfaceRelator₄ x) (fun _ => 1) = 0 := e ▸ h0
  rw [h3, sub_zero] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

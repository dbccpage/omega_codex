import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.UnipotentModFrattini

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace NextLevelPowerTrivial
open B FrattiniFrame MultiplicityOne₂ KernelFrattiniClosed NextLevelUnipotent.FrattiniQuotientAction

variable {l n : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {Qm G : Type} [Group Qm] [Group G]
  [TopologicalSpace G] {V : FramedCuspidalLevel C n Qm G} {X : VirtualCurveGroupData l} {e0 : X.DD}
variable (J : NextLevelData.In V X e0)

theorem base (e : J.E') (a : ℕ)
    (ha : ∀ x : V.π.ker, x⁻¹ * MulAut.conjNormal (J.ι (J.π'' e) ^ l ^ a) x ∈ FrattiniFrame.frattiniSeries₂ V.π.ker l 1)
    (y : J.π₁.ker) : ∃ k : ℤ, ((d₁ J) ^ k)⁻¹ * (y⁻¹ * MulAut.conjNormal (e ^ l ^ a) y) ∈ FrattiniFrame.frattiniSeries₂ J.π₁.ker l 1 := by
  apply mem_zk_frattini_of_map_mem_frattini J
  have hψ : (ψ₀ J) (MulAut.conjNormal (e ^ l ^ a) y) =
      MulAut.conjNormal ((J.ι (J.π'' e)) ^ l ^ a) ((ψ₀ J) y) := by
    apply Subtype.ext
    rw [ψ₀_apply, ψ₀_apply, MulAut.conjNormal_apply, NextLevelData.In.ιF_val, NextLevelData.In.ιF_val]
    have h1 : ((J.iF (J.groupEquivNextLevelKernel.symm (MulAut.conjNormal (e ^ l ^ a) y)) : J.π'.ker) : J.E') =
        e ^ l ^ a * (J.iF (J.groupEquivNextLevelKernel.symm y) : J.E') * (e ^ l ^ a)⁻¹ := by
      rw [← NextLevelData.In.coe_kernel_equiv_apply, ← NextLevelData.In.coe_kernel_equiv_apply, ContinuousMulEquiv.apply_symm_apply,
        ContinuousMulEquiv.apply_symm_apply, MulAut.conjNormal_apply]
    rw [J.h7 _ _ _ h1]
    simp [map_mul, map_inv, map_pow]
  rw [map_mul, map_inv, hψ]
  exact ha _

theorem pl (e : J.E') : ∃ a : ℕ, ∀ x : J.π₁.ker,
    x⁻¹ * MulAut.conjNormal (e ^ l ^ a) x ∈ FrattiniFrame.frattiniSeries₂ J.π₁.ker l 1 := by
  obtain ⟨a, ha⟩ := V.pl (J.ι (J.π'' e))
  refine ⟨a + 1, fun x => ?_⟩
  let Φ := FrattiniFrame.frattiniSeries₂ J.π₁.ker l 1
  let q : J.π₁.ker →* J.π₁.ker ⧸ Φ := QuotientGroup.mk' Φ
  have hq : ∀ u v, q u = q v ↔ u⁻¹ * v ∈ Φ := fun u v => QuotientGroup.eq
  let T := e ^ l ^ a
  obtain ⟨k, hk⟩ := base J e a ha x
  have hfix : q (MulAut.conjNormal T (d₁ J)) = q (d₁ J) := by
    rw [hq]
    have h := fixes_all J T
    change (d₁ J)⁻¹ * MulAut.conjNormal T (d₁ J) ∈ Φ at h
    have := Subgroup.inv_mem _ h
    simpa using this
  have hresp : ∀ u v, q u = q v → q (MulAut.conjNormal T u) = q (MulAut.conjNormal T v) := by
    intro u v huv
    rw [hq] at huv ⊢
    have := conjNormal_mem_frattini J T _ huv
    rwa [map_mul, map_inv] at this
  have hx1 : q (MulAut.conjNormal T x) = q (x * (d₁ J) ^ k) := by
    rw [eq_comm, hq]
    have e1 : (x * (d₁ J) ^ k)⁻¹ * MulAut.conjNormal T x = ((d₁ J) ^ k)⁻¹ * (x⁻¹ * MulAut.conjNormal T x) := by
      group
    rw [e1]; exact hk
  have step : ∀ m : ℕ, q (MulAut.conjNormal (T ^ m) x) = q (x * (d₁ J) ^ (k * (m : ℤ))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e1 : MulAut.conjNormal (T ^ (m + 1)) x = MulAut.conjNormal T (MulAut.conjNormal (T ^ m) x) := by
        rw [pow_succ', map_mul, MulAut.mul_apply]
      rw [e1, hresp _ _ ih, map_mul (MulAut.conjNormal T), map_zpow, map_mul q, map_mul q, map_zpow q,
        map_zpow q, hfix, hx1, map_mul q, map_zpow q, mul_assoc, ← zpow_add]
      congr 2
      push_cast; ring
  have hT : e ^ l ^ (a + 1) = T ^ l := by rw [pow_succ, pow_mul]
  rw [hT, ← hq, step l, hq]
  have e2 : x⁻¹ * (x * (d₁ J) ^ (k * (l : ℤ))) = ((d₁ J) ^ l) ^ k := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]; group
  rw [e2]
  exact Subgroup.zpow_mem _ (pow_mem l _) _

end NextLevelPowerTrivial
end G
end PadicSections

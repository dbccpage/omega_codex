import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.BoundedDenominators

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W : Subgroup F} {L : SurfaceTowerFloor p ρ W} {V : Subgroup F}

theorem ex_proj (hExp : Exp_Cut p) (N : Subgroup F) (A : Act L V) (κ : W.subgroupOf V →* (padicIntMvPowerSeries p L.h)ˣ)
    (r c : ℕ) (hNW : N ≤ W) (hidx : W.relIndex V ≠ 0) (hNn : ∀ v ∈ V, ∀ y ∈ N, v * y * v⁻¹ ∈ N)
    (hNab : ∀ y ∈ N, L.ab y = 0) (hκ : ∀ w : W.subgroupOf V, (κ w : padicIntMvPowerSeries p L.h) = th p (L.ab ((w : V) : F)))
    (hCro : Cro (W.subgroupOf V) A.θ κ) (hDvP : DvP p (W.subgroupOf V) A.θ κ) (hSpl : L.Spl N r)
    (hGram : Gram L N r (c * W.relIndex V)) :
    ∃ E : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L, (∀ t, A.dT (E t) = 0) ∧
      (∀ (v : V) (t : TT L), A.dT t = 0 → E (A.τ v t) = A.τ v (E t)) ∧
      ∀ w : W, (w : F) ∈ N → E (A.D w) = (p : padicIntMvPowerSeries p L.h) ^ c • A.D w := by
  obtain ⟨c0, E, h⟩ := ex_desc A hNab r hSpl
  have hh : 4 ≤ L.h := hSpl.1
  have hp : ∀ (v : V) (e : ℕ) (t : TT L), A.τ v ((p : padicIntMvPowerSeries p L.h) ^ e • t) = (p : padicIntMvPowerSeries p L.h) ^ e • A.τ v t :=
    fun v e t => by rw [A.τ_smul, map_pow, map_natCast]
  rcases le_total c0 c with hc | hc
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hc
    refine ⟨(p : padicIntMvPowerSeries p L.h) ^ e • E, fun t => ?_, fun v t ht => ?_, fun w hw => ?_⟩
    · rw [LinearMap.smul_apply, map_smul, h.d, smul_zero]
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, hp, ex_comm A hNW hNn hNab h v t ht]
    · rw [LinearMap.smul_apply, h.onJ _ (ex_D_mem A w hw), pow_add, mul_smul]
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨E1, hd1, h1⟩ := ex_iter A (by omega) e E h.d fun x hx => by
      obtain ⟨a, z, ha, hz, hb⟩ := ex_den hExp A κ r c hNW hidx hNn hNab hκ hCro hDvP hSpl hGram x hx
      have hx' : A.dT (((p : padicIntMvPowerSeries p L.h) ^ c * a) • x) = 0 := by rw [map_smul, hx, smul_zero]
      have hz0 := ex_J_d A hNab z hz
      have h0 := h.kill (((p : padicIntMvPowerSeries p L.h) ^ c * a) • x - z) (by rw [map_sub, hx', hz0, sub_self])
        fun w hw => by
          rw [quotForm_sub_left A hx' hz0 (ex_J_d A hNab w hw), quotForm_smul_left A _ hx (ex_J_d A hNab w hw), hb w hw,
            sub_self]
      rw [map_sub, map_smul, h.onJ z hz, sub_eq_zero, pow_add, mul_smul, mul_smul] at h0
      exact exists_eq_prime_pow_smul_of_not_dvd A (by omega) a ha e _ z (eq_of_smul_eq_smul_of_ne_zero A (pow_ne_zero c ex_p_ne_zero) h0)
    refine ⟨E1, hd1, fun v t ht => ?_, fun w hw => ?_⟩
    · apply eq_of_smul_eq_smul_of_ne_zero A (pow_ne_zero e ex_p_ne_zero)
      rw [h1 _ (quotBoundary_action_eq_zero A v ht), ← hp, h1 t ht, ex_comm A hNW hNn hNab h v t ht]
    · apply eq_of_smul_eq_smul_of_ne_zero A (pow_ne_zero e ex_p_ne_zero)
      rw [h1 _ (ex_J_d A hNab _ (ex_D_mem A w hw)), h.onJ _ (ex_D_mem A w hw), add_comm, pow_add, mul_smul]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

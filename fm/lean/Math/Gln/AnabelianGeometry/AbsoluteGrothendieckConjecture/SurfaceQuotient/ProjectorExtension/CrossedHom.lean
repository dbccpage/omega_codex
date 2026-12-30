import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorActionStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W : Subgroup F} {L : SurfaceTowerFloor p ρ W} {V : Subgroup F}

theorem chainAction_mul (A : Act L V) (v v' : V) (t : TT L) : A.τ (v * v') t = A.τ v (A.τ v' t) := by
  rw [map_mul]; rfl

theorem ex_tau_inv (A : Act L V) (v : V) (t : TT L) : A.τ v (A.τ v⁻¹ t) = t := by
  rw [← chainAction_mul, mul_inv_cancel, map_one]; rfl

theorem ex_th_inv (A : Act L V) (v : V) (a : padicIntMvPowerSeries p L.h) : A.θ v (A.θ v⁻¹ a) = a := by
  show (A.θ v * A.θ v⁻¹) a = a
  rw [← map_mul, mul_inv_cancel, map_one]; rfl

def ex_G (A : Act L V) (E : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L) (v : V) : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L where
  toFun t := A.τ v (E (A.τ v⁻¹ t)) - E t
  map_add' x y := by
    simp only [map_add]; abel
  map_smul' a x := by
    simp only [RingHom.id_apply, A.τ_smul, map_smul, ex_th_inv, smul_sub]

theorem ex_G_apply (A : Act L V) (E : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L) (v : V) (t : TT L) :
    ex_G A E v t = A.τ v (E (A.τ v⁻¹ t)) - E t := rfl

theorem ex_fin (A : Act L V) (N : Subgroup F) (c : ℕ)
    (hK : ∀ G : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L, (∀ t, A.dT t = 0 → G t = 0) → ∃ m : TT L, ∀ t, G t = A.dT t • m)
    (hne : ∃ t : TT L, A.dT t ≠ 0) (E : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L) (hEd : ∀ t, A.dT (E t) = 0)
    (hcomm : ∀ (v : V) (t : TT L), A.dT t = 0 → E (A.τ v t) = A.τ v (E t))
    (hN : ∀ w : W, (w : F) ∈ N → E (A.D w) = (p : padicIntMvPowerSeries p L.h) ^ c • A.D w) : Crs A N c := by
  obtain ⟨t0, ht0⟩ := hne
  have hG : ∀ v : V, ∃ m : TT L, ∀ t, ex_G A E v t = A.dT t • m := by
    intro v
    apply hK
    intro t ht
    rw [ex_G_apply, hcomm _ _ ht, ex_tau_inv, sub_self]
  choose m hm using hG
  have canc : ∀ x y : TT L, A.dT t0 • x = A.dT t0 • y → x = y := by
    intro x y hxy
    have h := A.tf (A.dT t0) (x - y) (by rw [smul_sub, hxy, sub_self])
    rcases h with h | h
    · exact absurd h ht0
    · exact sub_eq_zero.mp h
  refine ⟨m, E, ?_, ?_, ?_, hN⟩
  · intro v
    have h1 : A.dT (ex_G A E v t0) = 0 := by
      rw [ex_G_apply, map_sub, A.degree_action, hEd, hEd, map_zero, sub_zero]
    rw [hm, map_smul, smul_eq_mul] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h ht0
    · exact h
  · intro v v'
    apply canc
    rw [← hm, smul_add]
    set s := A.τ v⁻¹ t0 with hs
    have hs' : A.dT s = A.θ v⁻¹ (A.dT t0) := by rw [hs, A.degree_action]
    have e1 : A.τ v' (E (A.τ v'⁻¹ s)) = E s + A.dT s • m v' := by
      rw [← hm, ex_G_apply]; abel
    have e2 : A.τ v (E s) = E t0 + A.dT t0 • m v := by
      rw [← hm, ex_G_apply]; abel
    have e3 : A.τ v (A.dT s • m v') = A.dT t0 • A.τ v (m v') := by
      rw [A.τ_smul, hs', ex_th_inv]
    rw [ex_G_apply, mul_inv_rev, chainAction_mul, chainAction_mul, ← hs, e1, map_add, e2, e3]
    abel
  · intro v w hvw
    apply canc
    rw [← hm, ex_G_apply]
    set s := A.τ v⁻¹ t0 with hs
    have ht : t0 = A.τ v s := by rw [hs, ex_tau_inv]
    have hθ : A.θ v = 1 := A.θ_W v (hvw ▸ w.2)
    have hds : A.dT t0 = A.dT s := by rw [ht, A.degree_action, hθ]; rfl
    have e1 : A.τ v (E s) = th p (L.ab w) • E s := by rw [A.τ_W v w hvw, hEd, zero_smul, sub_zero]
    have e2 : E t0 = th p (L.ab w) • E s - A.dT s • E (A.D w) := by
      conv_lhs => rw [ht, A.τ_W v w hvw]
      rw [map_sub, map_smul, map_smul]
    rw [e1, e2, hds]; abel

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

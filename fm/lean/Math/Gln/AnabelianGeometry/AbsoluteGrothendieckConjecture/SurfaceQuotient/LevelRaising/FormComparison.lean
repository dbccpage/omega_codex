import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.ReductionAdditive
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Valuation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.FormOnKernel

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.UniformWeightSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem up_form {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {ρ : H0 →* MulAut F} {W W' N : Subgroup F} (L : SurfaceTowerFloor p ρ W) (L' : SurfaceTowerFloor p ρ W') (A : Act L' W)
    (π : padicIntMvPowerSeries p L'.h →+* padicIntMvPowerSeries p L.h) (hπθ : ∀ (g : W) (s : padicIntMvPowerSeries p L'.h), π (A.θ g s) = π s)
    (hπ : ∀ y ∈ W', π (th p (L'.ab y)) = th p (L.ab y)) (hsub : W' ≤ W) (hNW : N ≤ W')
    (hN : ∀ w ∈ W, ∀ y ∈ N, w * y * w⁻¹ ∈ N) (hN' : ∀ y ∈ N, L'.ab y = 0)
    (g1 g2 g3 : W) (x x' : F) (hx : x ∈ N) (hx' : x' ∈ N)
    (hw : ((g3 : F))⁻¹ * (g2 : F)⁻¹ * g1 ∈ W') (z1 z2 z3 z4 : W')
    (e1 : (z1 : F) = g1 * x * (g1 : F)⁻¹) (e2 : (z2 : F) = g2 * x' * (g2 : F)⁻¹)
    (e3 : (z3 : F) = g3 * x * (g3 : F)⁻¹) (e4 : (z4 : F) = x') (k1 k2 k3 k4 : L'.P)
    (c1 : L'.IsCrossedHomChain z1 k1) (c2 : L'.IsCrossedHomChain z2 k2) (c3 : L'.IsCrossedHomChain z3 k3) (c4 : L'.IsCrossedHomChain z4 k4) :
    π (L'.b k1 k2) = th p (L.ab g1) * th p (-L.ab g2) * th p (-L.ab g3) * π (L'.b k3 k4) := by
  have dN : ∀ z : W', (z : F) ∈ N → A.dT (A.D z) = 0 := fun z hz => by
    rw [A.degree_distinguished_class, hN' _ hz]
    exact sub_eq_zero.2 (DeterminantFactorization.IntegralLogarithm₃.grp_zero_eq_one (p := p))
  have key : ∀ (z z' : W') (k k' : L'.P), (z : F) ∈ N → (z' : F) ∈ N → L'.IsCrossedHomChain z k → L'.IsCrossedHomChain z' k' →
      L'.b k k' = A.bT (A.D z) (A.D z') := by
    intro z z' k k' hz hz' c c'
    have a := (A.Related_iff_class_eq _ _).1 c
    have a' := (A.Related_iff_class_eq _ _).1 c'
    rw [← a, ← a', A.bilinear_class]
    · rw [← A.degree_class, a, dN _ hz]
    · rw [← A.degree_class, a', dN _ hz']
  have n1 : (z1 : F) ∈ N := e1 ▸ hN _ g1.2 _ hx
  have n2 : (z2 : F) ∈ N := e2 ▸ hN _ g2.2 _ hx'
  have n3 : (z3 : F) ∈ N := e3 ▸ hN _ g3.2 _ hx
  have n4 : (z4 : F) ∈ N := e4 ▸ hx'
  let w : W' := ⟨_, hw⟩
  let w0 : W := ⟨w, hsub hw⟩
  let x0 : W' := ⟨x, hNW hx⟩
  have t1 : A.τ g1 (A.D x0) = A.D z1 := A.τ_D g1 x0 z1 e1
  have t2 : A.τ g2 (A.D z4) = A.D z2 := A.τ_D g2 z4 z2 (by rw [e2, e4])
  have t3 : A.τ g3 (A.D x0) = A.D z3 := A.τ_D g3 x0 z3 e3
  have tw : A.τ w0 (A.D x0) = th p (L'.ab w) • A.D x0 := by
    rw [A.τ_W w0 w rfl, dN x0 hx, zero_smul, sub_zero]
  have eg : g1 = g2 * g3 * w0 := Subtype.ext (by
    show (g1 : F) = g2 * g3 * ((g3 : F)⁻¹ * (g2 : F)⁻¹ * g1)
    group)
  have t4 : A.D z1 = A.τ g2 (A.θ g3 (th p (L'.ab w)) • A.D z3) := by
    rw [← t1, ← t3, ← A.τ_smul, ← tw, eg, map_mul, map_mul]
    rfl
  have hab : L.ab w = L.ab g1 + -L.ab g2 + -L.ab g3 := by
    show L.ab ((g3 : F)⁻¹ * (g2 : F)⁻¹ * g1) = _
    rw [up_ab_mul p L.hom (W.mul_mem (W.inv_mem g3.2) (W.inv_mem g2.2)) g1.2,
      up_ab_mul p L.hom (W.inv_mem g3.2) (W.inv_mem g2.2), up_ab_inv p L.hom g3.2, up_ab_inv p L.hom g2.2]
    abel
  rw [key z1 z2 k1 k2 n1 n2 c1 c2, key z3 z4 k3 k4 n3 n4 c3 c4, t4, ← t2,
    A.bilinear_action _ _ _ (by rw [map_smul, dN _ n3, smul_zero]) (dN _ n4), hπθ,
    quotForm_smul_left A _ (dN _ n3) (dN _ n4), map_mul, hπθ, hπ _ w.2, hab, up_th_add, up_th_add]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.ReductionAdditive

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem up_lin {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    {W W' : Subgroup F} {h h' : ℕ} (ab : F → Fin h → ℤ_[p]) (ab' : F → Fin h' → ℤ_[p])
    (hom : ∀ i, IsHom p W fun y => ab y i) (hom' : ∀ i, IsHom p W' fun y => ab' y i)
    (onto' : ∀ a : Fin h' → ℤ_[p], ∃ v ∈ W', ab' v = a) (hc : IsClosed (W' : Set F)) (hsub : W' ≤ W)
    (hdiv : ∀ y ∈ W', ∀ j, (p : ℤ_[p]) ∣ ab y j) (hker : ∀ y ∈ W', ab' y = 0 → ab y = 0) :
    ∃ B : Matrix (Fin h') (Fin h) ℤ_[p], ∀ y ∈ W', ab y = Matrix.vecMul (ab' y) ((p : ℤ_[p]) • B) := by
  classical
  choose sec hsecW hsec using onto'
  have hom0 : ∀ i, IsHom p W' fun y => ab y i := fun i =>
    ⟨(hom i).1.mono hsub, fun x hx y hy => (hom i).2 x (hsub hx) y (hsub hy)⟩
  have hwd : ∀ x ∈ W', ∀ y ∈ W', ab' x = ab' y → ab x = ab y := by
    intro x hx y hy e
    have h1 := hker _ (W'.mul_mem (W'.inv_mem hx) hy) (by
      rw [up_ab_mul p hom' (W'.inv_mem hx) hy, up_ab_inv p hom' hx, e, neg_add_cancel])
    rw [up_ab_mul p hom0 (W'.inv_mem hx) hy, up_ab_inv p hom0 hx] at h1
    exact neg_add_eq_zero.1 h1
  let lam : (Fin h' → ℤ_[p]) →+ (Fin h → ℤ_[p]) := AddMonoidHom.mk' (fun a => ab (sec a)) fun a b => by
    rw [← up_ab_mul p hom0 (hsecW a) (hsecW b)]
    refine hwd _ (hsecW _) _ (W'.mul_mem (hsecW a) (hsecW b)) ?_
    rw [up_ab_mul p hom' (hsecW a) (hsecW b), hsec, hsec, hsec]
  have hlam : ∀ y ∈ W', lam (ab' y) = ab y := fun y hy => hwd _ (hsecW _) _ hy (hsec _)
  haveI : CompactSpace W' := isCompact_iff_compactSpace.1 hc.isCompact
  have c1 : Continuous fun y : W' => ab' y :=
    continuous_pi fun i => continuousOn_iff_continuous_restrict.1 (hom' i).1
  have c2 : Continuous fun y : W' => ab y :=
    continuous_pi fun i => continuousOn_iff_continuous_restrict.1 (hom0 i).1
  have hq : Topology.IsQuotientMap fun y : W' => ab' y :=
    c1.isClosedMap.isQuotientMap c1 fun a => ⟨⟨sec a, hsecW a⟩, hsec a⟩
  have hcont : Continuous lam := by
    rw [hq.continuous_iff]
    exact c2.congr fun y => (hlam y y.2).symm
  have hsm : ∀ (c : ℤ_[p]) (a : Fin h' → ℤ_[p]), lam (c • a) = c • lam a := by
    intro c a
    have d1 : Continuous fun c : ℤ_[p] => lam (c • a) := hcont.comp (continuous_id.smul continuous_const)
    have d2 : Continuous fun c : ℤ_[p] => c • lam a := continuous_id.smul continuous_const
    refine congrFun (PadicInt.denseRange_natCast.equalizer d1 d2 (funext fun n => ?_)) c
    simp only [Function.comp, Nat.cast_smul_eq_nsmul, map_nsmul]
  choose B hB using fun (i : Fin h') (j : Fin h) => hdiv _ (hsecW (Pi.single i 1)) j
  refine ⟨Matrix.of B, fun y hy => ?_⟩
  rw [← hlam y hy]
  conv_lhs => rw [pi_eq_sum_univ' (ab' y), map_sum]
  funext j
  simp only [hsm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Matrix.smul_apply,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hB]
  rfl

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
